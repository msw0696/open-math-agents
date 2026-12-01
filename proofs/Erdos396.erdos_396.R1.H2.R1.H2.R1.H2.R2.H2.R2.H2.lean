import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2
-- Credit: @msw0696
-- H2 := ∀ c N p : ℕ, 0 < c → p.Prime → (N / p).Prime → p ∣ N → (2 * c - 1) * N ≤ 2 * c * p ^ 2 →
--   (2 * c + 1) * p ^ 2 ≤ 2 * c * N → let r := N / p
--   p * r = N ∧ p < r ∧ c * (r - p) < p ∧ p ≤ 2 * (c * (r - p)) ∧ 2 * (c * (r - p)) ≤ r
--
-- Write `N = p * r` and cancel `p`: the window says `(2c - 1) r ≤ 2c p` and `(2c + 1) p ≤ 2c r`.
-- With `r = p + s` these read `(2c - 1) s ≤ p ≤ 2c s`. The strict bound `c s < p` is clear for
-- `c ≥ 2`; for `c = 1` equality would force `r = 2p`, which is not prime.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro c N p hc hp hr hdvd h1 h2
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have hN : p * (N / p) = N := Nat.mul_div_cancel' hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hr2 : 2 ≤ N / p := hr.two_le
  have key : ∀ r : ℕ, r.Prime → p * r = N →
      p * r = N ∧ p < r ∧ (d + 1) * (r - p) < p ∧ p ≤ 2 * ((d + 1) * (r - p)) ∧
        2 * ((d + 1) * (r - p)) ≤ r := by
    intro r hrp hNr
    have hc1 : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
    rw [hc1, ← hNr] at h1
    rw [← hNr] at h2
    have h1' : (2 * d + 1) * r ≤ 2 * (d + 1) * p := by
      have h : p * ((2 * d + 1) * r) ≤ p * (2 * (d + 1) * p) := by nlinarith [h1]
      exact Nat.le_of_mul_le_mul_left h hp.pos
    have h2' : (2 * (d + 1) + 1) * p ≤ 2 * (d + 1) * r := by
      have h : p * ((2 * (d + 1) + 1) * p) ≤ p * (2 * (d + 1) * r) := by nlinarith [h2]
      exact Nat.le_of_mul_le_mul_left h hp.pos
    have hlt : p < r := by
      by_contra hle
      push Not at hle
      nlinarith [Nat.mul_le_mul_left (2 * (d + 1)) hle]
    obtain ⟨s, rfl⟩ : ∃ s, r = p + s := ⟨r - p, by omega⟩
    have hs : 0 < s := by omega
    have hsub : p + s - p = s := by omega
    rw [hsub]
    have e1 : (2 * d + 1) * s ≤ p := by nlinarith [h1']
    have e2 : p ≤ 2 * (d + 1) * s := by nlinarith [h2']
    refine ⟨hNr, hlt, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        have hsp : s ≤ p := by simpa using e1
        rcases Nat.lt_or_ge s p with h | h
        · simpa using h
        · exfalso
          have hsp' : s = p := le_antisymm hsp h
          subst hsp'
          have h2p : (2 : ℕ) ∣ s + s := ⟨s, by ring⟩
          rcases (Nat.dvd_prime hrp).mp h2p with h' | h' <;> omega
      · nlinarith [e1]
    · nlinarith [e2]
    · nlinarith [e1]
  exact key (N / p) hr hN
