import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerConstantComponentNorm
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

noncomputable section

variable {Cp : Type} [Field Cp] [CharZero Cp] {g : ℕ}

def linearFormPoly (lam : Fin g → Cp) : MvPolynomial (Fin g) Cp :=
  ∑ i, MvPolynomial.C (lam i) * MvPolynomial.X i

theorem sub_single_apply (I : Fin g →₀ ℕ) (i j : Fin g) :
    ((I - Finsupp.single i 1 : Fin g →₀ ℕ) j) = if j = i then I i - 1 else I j := by
  rw [Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, Nat.sub_zero]

theorem prod_eq_mul_prod_erase_multiIndex {M : Type*} [CommMonoid M] (F : Fin g → ℕ → M) (I : Fin g →₀ ℕ)
    (i : Fin g) : (∏ j, F j (I j)) = F i (I i) * ∏ j ∈ Finset.univ.erase i, F j (I j) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem prod_sub_single_eq_mul_prod_erase {M : Type*} [CommMonoid M] (F : Fin g → ℕ → M) (I : Fin g →₀ ℕ)
    (i : Fin g) : (∏ j, F j (((I - Finsupp.single i 1 : Fin g →₀ ℕ) j))) =
      F i (I i - 1) * ∏ j ∈ Finset.univ.erase i, F j (I j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), sub_single_apply, if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [sub_single_apply, if_neg (Finset.ne_of_mem_erase hj)]

theorem degree_sub_single_add_one₂ (I : Fin g →₀ ℕ) (i : Fin g) (hi : 1 ≤ I i) :
    (I - Finsupp.single i 1).degree + 1 = I.degree := by
  have h : I = (I - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    rw [Finsupp.add_apply, sub_single_apply, Finsupp.single_apply]
    by_cases hj : j = i
    · subst hj; rw [if_pos rfl, if_pos rfl]; omega
    · rw [if_neg hj, if_neg (Ne.symm hj), add_zero]
  conv_rhs => rw [h]
  rw [map_add, Finsupp.degree_single]

theorem coeff_linearFormPoly_pow_mul_prod_factorial (lam : Fin g → Cp) (k : ℕ) (I : Fin g →₀ ℕ) :
    (linearFormPoly lam ^ k).coeff I * ∏ i, ((I i).factorial : Cp) =
      if I.degree = k then (k.factorial : Cp) * ∏ i, lam i ^ I i else 0 := by
  classical
  induction k generalizing I with
  | zero =>
    rw [pow_zero, CompatibilityTheory.MvPolynomial.coeff_one]
    by_cases hI : I = 0
    · subst hI; simp
    · have : I.degree ≠ 0 := fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h)
      rw [if_neg (Ne.symm hI), if_neg this, zero_mul]
  | succ k ih =>
    have hsplit : linearFormPoly lam * linearFormPoly lam ^ k =
        ∑ i, MvPolynomial.C (lam i) * MvPolynomial.X i * linearFormPoly lam ^ k := by
      simp only [linearFormPoly, Finset.sum_mul]
    rw [pow_succ', hsplit, CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_mul]
    have hterm : ∀ i, (MvPolynomial.C (lam i) * MvPolynomial.X i * linearFormPoly lam ^ k).coeff I *
        ∏ j, ((I j).factorial : Cp) =
        if I.degree = k + 1 then (I i : Cp) * ((k.factorial : Cp) * ∏ j, lam j ^ I j) else 0 := by
      intro i
      rw [mul_assoc, CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_X_mul']
      by_cases hi : I i = 0
      · rw [if_neg (by simpa [Finsupp.mem_support_iff] using hi)]
        split_ifs <;> simp [hi]
      · have hi1 : 1 ≤ I i := Nat.one_le_iff_ne_zero.2 hi
        rw [if_pos (Finsupp.mem_support_iff.2 hi)]
        have hdeg := degree_sub_single_add_one₂ I i hi1
        have key := ih (I - Finsupp.single i 1)
        rw [prod_sub_single_eq_mul_prod_erase (fun _ n => ((n.factorial : ℕ) : Cp)),
          prod_sub_single_eq_mul_prod_erase (fun j n => lam j ^ n)] at key
        rw [prod_eq_mul_prod_erase_multiIndex (fun _ n => ((n.factorial : ℕ) : Cp)) I i,
          prod_eq_mul_prod_erase_multiIndex (fun j n => lam j ^ n) I i]
        have hf : ((I i).factorial : Cp) = (I i : Cp) * ((I i - 1).factorial : Cp) := by
          rw [← Nat.mul_factorial_pred hi]; push_cast; ring
        have hl : lam i ^ I i = lam i * lam i ^ (I i - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hf, hl]
        by_cases hd : I.degree = k + 1
        · rw [if_pos hd]
          rw [if_pos (by omega)] at key
          linear_combination (lam i * (I i : Cp)) * key
        · rw [if_neg hd]
          rw [if_neg (by omega)] at key
          have hne : ((I i - 1).factorial : Cp) * ∏ j ∈ Finset.univ.erase i,
              ((I j).factorial : Cp) ≠ 0 :=
            mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
              (Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast Nat.factorial_ne_zero _)
          have hc : (linearFormPoly lam ^ k).coeff (I - Finsupp.single i 1) = 0 := by
            rcases mul_eq_zero.1 key with h | h
            · exact h
            · exact absurd h hne
          rw [hc]; ring
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    by_cases hd : I.degree = k + 1
    · simp only [if_pos hd]
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← Finsupp.degree_eq_sum, hd, Nat.factorial_succ]
      push_cast; ring
    · simp [hd]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
