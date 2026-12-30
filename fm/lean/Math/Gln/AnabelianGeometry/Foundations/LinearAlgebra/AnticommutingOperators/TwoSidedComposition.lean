import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.RationalUnits

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingTwoSidedComposition

open Module Polynomial AnticommutingRightComposition AnticommutingRationalToPadic AnticommutingWordEvaluation

variable {l : ℕ} [Fact l.Prime]

theorem lift_inter {X X' : Type} [AddCommGroup X] [AddCommGroup X'] [Module ℚ_[l] X] [Module ℚ_[l] X']
    (G : Fin 5 → Module.End ℚ_[l] X) (G' : Fin 5 → Module.End ℚ_[l] X') (f : X' →+ X)
    (hG : ∀ k j, G k (f j) = f (G' k j)) (P : FreeAlgebra ℤ (Fin 5)) (j : X') :
    FreeAlgebra.lift ℤ G P (f j) = f (FreeAlgebra.lift ℤ G' P j) := by
  induction P using FreeAlgebra.induction generalizing j with
  | grade0 r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_zsmul]
  | grade1 k => simp only [FreeAlgebra.lift_ι_apply, hG]
  | mul x y hx hy => simp only [map_mul, Module.End.mul_apply, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem lift_pres {X : Type} [AddCommGroup X] [Module ℚ_[l] X] (G : Fin 5 → Module.End ℚ_[l] X)
    (S : AddSubgroup X) (hG : ∀ k, ∀ j ∈ S, G k j ∈ S) (P : FreeAlgebra ℤ (Fin 5)) :
    ∀ j ∈ S, FreeAlgebra.lift ℤ G P j ∈ S := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    intro j hj
    simp only [AlgHom.commutes, Module.algebraMap_end_apply]
    exact S.zsmul_mem hj r
  | grade1 k => intro j hj; simp only [FreeAlgebra.lift_ι_apply]; exact hG k j hj
  | mul x y hx hy => intro j hj; simp only [map_mul, Module.End.mul_apply]; exact hx _ (hy j hj)
  | add x y hx hy => intro j hj; simp only [map_add, LinearMap.add_apply]; exact S.add_mem (hx j hj) (hy j hj)

theorem lift_comm {X : Type} [AddCommGroup X] [Module ℚ_[l] X] (G : Fin 5 → Module.End ℚ_[l] X)
    (C : Module.End ℚ_[l] X) (hG : ∀ k, G k * C = C * G k) (P : FreeAlgebra ℤ (Fin 5)) :
    FreeAlgebra.lift ℤ G P * C = C * FreeAlgebra.lift ℤ G P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r C
  | grade1 k => rw [FreeAlgebra.lift_ι_apply]; exact hG k
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]

noncomputable def TwoSidedComp {E W : Type} [AddCommGroup E] [AddCommGroup W] [Module ℚ_[l] E] [Module ℚ_[l] W]
    (g : Module.End ℚ_[l] E) (s' : Module.End ℚ_[l] W) : Module.End ℚ_[l] (W →ₗ[ℚ_[l]] E) where
  toFun j := g ∘ₗ j ∘ₗ s'
  map_add' x y := by simp [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c x := by simp [LinearMap.smul_comp, LinearMap.comp_smul]

theorem Tw_apply {E W : Type} [AddCommGroup E] [AddCommGroup W] [Module ℚ_[l] E] [Module ℚ_[l] W]
    (g : Module.End ℚ_[l] E) (s' : Module.End ℚ_[l] W) (j : W →ₗ[ℚ_[l]] E) :
    TwoSidedComp g s' j = g ∘ₗ j ∘ₗ s' := rfl

theorem pow_indep {K : Type} [Field K] (f : K[X]) (hf : f ≠ 0) (k : ℕ) (hk : k ≤ f.natDegree)
    (z : Fin k → K) (h : ∑ r : Fin k, z r • AdjoinRoot.root f ^ (r : ℕ) = 0) : ∀ r, z r = 0 := by
  set q : K[X] := ∑ r : Fin k, C (z r) * X ^ (r : ℕ) with hq
  have hmk : AdjoinRoot.mk f q = 0 := by
    rw [hq, map_sum, ← h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, Algebra.smul_def]
    rfl
  have hdvd : f ∣ q := AdjoinRoot.mk_eq_zero.mp hmk
  have hdeg : q.degree < f.degree := by
    refine lt_of_lt_of_le (degree_sum_fin_lt z) ?_
    rw [degree_eq_natDegree hf]
    exact_mod_cast hk
  have hq0 : q = 0 := eq_zero_of_dvd_of_degree_lt hdvd hdeg
  intro r
  have := congrArg (fun P : K[X] => P.coeff r) hq0
  simp only [hq, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single r] at this
  · simpa using this
  · intro b _ hb
    simp [Fin.val_ne_of_ne hb.symm]
  · simp

end AnticommutingTwoSidedComposition
end PadicSections.G.LocalCurveModels
