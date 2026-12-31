import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.CosetEigenvectors.LeftEigenvectors

namespace AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
open AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorOnFunctions.CosetEigenvectors
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isDiagonalisableIntEigen_of_span_rows {I : Type} [Fintype I] [DecidableEq I] (Θ : I → I → ℂ_[p])
    (h : ∀ d : I → ℂ_[p], d ∈ Submodule.span ℂ_[p] (integerLeftEigenvectors p Θ)) : isDiagonalisableIntEigen p Θ := by
  classical
  set S := integerLeftEigenvectors p Θ with hSdef
  have hS : Submodule.span ℂ_[p] S = ⊤ := eq_top_iff.2 fun d _ => h d
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] S
  choose κ hκ using hf
  let Φ : (I → ℂ_[p]) →ₗ[ℂ_[p]] (Fin (Module.finrank ℂ_[p] (Submodule.span ℂ_[p] S)) → ℂ_[p]) := (Matrix.of fun a i => f a i).mulVecLin
  have hΦ : ∀ v a, Φ v a = ∑ i, f a i * v i := fun v a => by
    simp [Φ, Matrix.mulVec, dotProduct]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have key : ∀ d ∈ Submodule.span ℂ_[p] (Set.range f), ∑ i, d i * v i = 0 := by
      intro d hd
      induction hd using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [← hΦ, hv]; rfl
      | zero => simp
      | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
      | smul c x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
    funext i
    have := key (Pi.single i 1) (by rw [hs, hS]; trivial)
    simpa [Pi.single_apply] using this
  have hdim : Module.finrank ℂ_[p] (I → ℂ_[p]) =
      Module.finrank ℂ_[p] (Fin (Module.finrank ℂ_[p] (Submodule.span ℂ_[p] S)) → ℂ_[p]) := by
    rw [Module.finrank_fin_fun, hS, finrank_top]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  choose e he using fun b => hsurj (Pi.single b 1)
  refine ⟨_, e, κ, fun b => ?_, fun v => ⟨Φ v, ?_⟩⟩
  · apply hinj
    funext a
    rw [hΦ, LinearMap.map_smul, Pi.smul_apply, he b, smul_eq_mul]
    have e1 : ∑ i, f a i * infiniteMatrixMulVec p Θ (e b) i = ∑ i', (∑ i, f a i * Θ i i') * e b i' := by
      simp only [app_eq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e1]
    have e2 : ∀ i', (∑ i, f a i * Θ i i') = (κ a : ℂ_[p]) * f a i' := fun i' => by
      have := congrFun (hκ a) i'
      simpa using this
    simp only [e2, mul_assoc, ← Finset.mul_sum]
    rw [← hΦ, he b]
    by_cases hab : a = b
    · subst hab; rfl
    · simp [hab]
  · apply hinj
    funext a
    rw [map_sum]
    simp [he, Finset.sum_apply, Pi.single_apply]

end
end AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
