import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.KummerNorms.Basic

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {H : Subgroup (padicInertiaSubgroup p)} {ζ α : PadicAlgebraicClosure p}

theorem kummerNorm_mul {b₁ b₂ : PadicAlgebraicClosure p} (h₁ : Nrm p H ζ α b₁) (h₂ : Nrm p H ζ α b₂) :
    Nrm p H ζ α (b₁ * b₂) := by
  obtain ⟨g₁, hc₁, he₁⟩ := h₁
  obtain ⟨g₂, hc₂, he₂⟩ := h₂
  refine ⟨g₁ * g₂, fun i => ?_, ?_⟩
  · rw [coeff_mul]
    exact (mem_inertiaFixedField_iff p).1 (sum_mem fun x _ =>
      mul_mem ((mem_inertiaFixedField_iff p).2 (hc₁ _)) ((mem_inertiaFixedField_iff p).2 (hc₂ _)))
  · simp only [eval_mul, Finset.prod_mul_distrib, he₁, he₂]

theorem kummerNorm_pow_prime {y : PadicAlgebraicClosure p} (hy : y ∈ InertiaFixedElements₂ p H) : Nrm p H ζ α (y ^ p) := by
  refine ⟨C y, fun i => ?_, ?_⟩
  · rw [coeff_C]
    split_ifs
    · exact hy
    · exact (mem_inertiaFixedField_iff p).1 (zero_mem _)
  · simp only [eval_C, Finset.prod_const, Finset.card_range]

theorem kummerNorm_one : Nrm p H ζ α 1 := by
  simpa using kummerNorm_pow_prime p (H := H) (ζ := ζ) (α := α) ((mem_inertiaFixedField_iff p).1 (one_mem _))

theorem nrm_X : Nrm p H ζ α (∏ j ∈ Finset.range p, (ζ ^ j * α)) := by
  refine ⟨X, fun i => ?_, ?_⟩
  · rw [coeff_X]
    split_ifs
    · exact (mem_inertiaFixedField_iff p).1 (one_mem _)
    · exact (mem_inertiaFixedField_iff p).1 (zero_mem _)
  · simp only [eval_X]

theorem nrm_lin (hζ : IsPrimitiveRoot ζ p) {w : PadicAlgebraicClosure p} (hw : w ∈ InertiaFixedElements₂ p H) {i : ℕ}
    (hi : ¬ p ∣ i) : Nrm p H ζ α (1 - w ^ p * (α ^ p) ^ i) := by
  have hp : p.Prime := Fact.out
  refine ⟨1 - C w * X ^ i, fun n => ?_, ?_⟩
  · rw [coeff_sub, coeff_one, coeff_C_mul_X_pow]
    refine (mem_inertiaFixedField_iff p).1 (sub_mem ?_ ?_)
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact (mem_inertiaFixedField_iff p).2 hw
      · exact zero_mem _
  · have hη : IsPrimitiveRoot (ζ ^ i) p :=
      hζ.pow_of_coprime i (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hi))
    have h := congrArg (eval (1 : PadicAlgebraicClosure p))
      (X_pow_sub_C_eq_prod hη hp.pos (rfl : (w * α ^ i) ^ p = (w * α ^ i) ^ p))
    rw [eval_prod] at h
    simp only [eval_sub, eval_pow, eval_X, eval_C, one_pow] at h
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    have e1 : (w * α ^ i) ^ p = w ^ p * (α ^ p) ^ i := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i p]
    rw [← e1, h]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i j]
    ring

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
