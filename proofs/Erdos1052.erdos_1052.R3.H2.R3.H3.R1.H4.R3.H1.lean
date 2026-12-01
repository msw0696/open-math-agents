import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R3

-- Step Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H4.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H4.R3
-- Credit: @msw0696
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1
--
-- For an odd prime `p` with `e` even or `p % 4 = 1` we have `p ^ e % 4 = 1`, so
-- `1 + p ^ e = 2 * m` with `m` odd, and the exponent of `2` is exactly one.

namespace OMA.E1052a

lemma pow_mod_four (p e : ℕ) (hodd : p % 2 = 1) (h : Even e ∨ p % 4 = 1) : p ^ e % 4 = 1 := by
  rcases h with ⟨k, rfl⟩ | h
  · have hsq : p * p % 4 = 1 := by
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h4 | h4 <;> simp [Nat.mul_mod, h4]
    rw [← two_mul, pow_mul, pow_two, Nat.pow_mod, hsq]
    simp
  · rw [Nat.pow_mod, h]
    simp

lemma factorization_two_of_mod_four (n : ℕ) (h : n % 4 = 2) : n.factorization 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hm : m % 2 = 1 := by omega
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.factorization_mul (by norm_num) hm0]
  have h2 : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have hm2 : m.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  simp [h2, hm2]

end OMA.E1052a

open OMA.E1052a in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R3.H1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  have hpow := pow_mod_four p e hodd h
  apply factorization_two_of_mod_four
  omega
