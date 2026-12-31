import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.CoordinateMap
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def kf (s : ℂ) (b c : X.δ) (z : X.H × X.H) : (X.H × X.H) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ :=
  (Psi X s b c (U X z) • (detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)).compContinuousLinearMap
    (fderiv ℝ (U X) z)

theorem kf_apply (s : ℂ) (b c : X.δ) (z : X.H × X.H) (q : Fin (Fintype.card X.ι) → X.H × X.H) :
    kf X s b c z q = Psi X s b c (U X z) * detContinuousAlternating (fun r => fderiv ℝ (U X) z (q r)) := rfl

def gf {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (c : X.δ) (z : X.H × X.H) : (X.H × X.H) [⋀^Fin n]→L[ℝ] ℂ :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ _ _ _ _
    (ContinuousLinearMap.proj c : (X.δ → ℂ) →L[ℝ] ℂ) (Ω a z)

theorem formComponent_apply {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (c : X.δ) (z : X.H × X.H) (q : Fin n → X.H × X.H) :
    gf X Ω a c z q = Ω a z q c := rfl

def hv (r : Fin (Fintype.card X.ι)) : X.H × X.H := (0, X.e ((Fintype.equivFin X.ι).symm r))

def AppendedPairVectors {n : ℕ} (w : Fin n → X.H) : Fin (Fintype.card X.ι + n) → X.H × X.H :=
  Fin.append (hv X) fun i => (w i, 0)

def KernelWedgeComponent (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (b : X.δ) (z : X.H × X.H)
    (W : Fin (Fintype.card X.ι + n) → X.H × X.H) : ℂ :=
  ∑ c, signedPermutationSum (pr (ContinuousLinearMap.mul ℝ ℂ) (kf X s b c z) (gf X Ω a c z)) W

theorem det_re (M : Matrix X.ι X.ι ℂ) :
    (Matrix.of fun r c : Fin (Fintype.card X.ι) =>
      M ((Fintype.equivFin X.ι).symm r) ((Fintype.equivFin X.ι).symm c)).det = M.det := by
  have := Matrix.det_submatrix_equiv_self (Fintype.equivFin X.ι).symm M
  rw [← this]; rfl

theorem kernelIntegrand_eq_kernelWedgeComponent (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) {y x' : X.H} (hy : y ∈ X.cone) (hx' : x' ∈ X.cone)
    (w : Fin n → X.H) (b : X.δ) :
    kernelIntegrand X s (raw X Ω) y a w x' b =
      (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ)⁻¹ * KernelWedgeComponent X s Ω a b (y, x') (AppendedPairVectors X w) := by
  have hz : (y, x') ∈ X.cone ×ˢ X.cone := ⟨hy, hx'⟩
  set eι := Fintype.equivFin X.ι
  set φ : X.ι ⊕ Fin n ≃ Fin (Fintype.card X.ι + n) := (eι.sumCongr (Equiv.refl _)).trans finSumFinEquiv
  have hT : ∀ c, pr (ContinuousLinearMap.mul ℝ ℂ) (kf X s b c (y, x')) (gf X Ω a c (y, x')) =
      fun u => (fun v : X.ι ⊕ Fin n → X.H × X.H => Psi X s b c (U X (y, x')) *
        (Matrix.of fun i j : X.ι => X.du y x' 1 (v (Sum.inl i)) j.1 j.2.1 j.2.2).det *
          Ω a (y, x') (fun i => v (Sum.inr i)) c) (u ∘ φ) := by
    intro c; funext u
    simp only [pr, ContinuousLinearMap.mul_apply', kf_apply, formComponent_apply, detContinuousAlternating_apply, U_fderiv X (z := (y, x')) hy]
    rw [← det_re X]
    congr 2
    congr 1; ext r c'; simp [φ, eι]
  have hW : AppendedPairVectors X w ∘ φ = fun j => Sum.elim (fun i => ((0 : X.H), X.e i)) (fun i => (w i, (0 : X.H))) j := by
    funext j
    cases j with
    | inl i => simp [AppendedPairVectors, hv, φ, eι]
    | inr i => simp [AppendedPairVectors, φ]
  have hA : ∀ c, signedPermutationSum (pr (ContinuousLinearMap.mul ℝ ℂ) (kf X s b c (y, x')) (gf X Ω a c (y, x'))) (AppendedPairVectors X w) =
      signedPermutationSum (fun v : X.ι ⊕ Fin n → X.H × X.H => Psi X s b c (U X (y, x')) *
        (Matrix.of fun i j : X.ι => X.du y x' 1 (v (Sum.inl i)) j.1 j.2.1 j.2.2).det *
          Ω a (y, x') (fun i => v (Sum.inr i)) c) (AppendedPairVectors X w ∘ φ) := fun c => by
    rw [hT c]
    exact alternatingSum_reindex (fun v : X.ι ⊕ Fin n → X.H × X.H => Psi X s b c (U X (y, x')) *
        (Matrix.of fun i j : X.ι => X.du y x' 1 (v (Sum.inl i)) j.1 j.2.1 j.2.2).det *
          Ω a (y, x') (fun i => v (Sum.inr i)) c) φ (AppendedPairVectors X w)
  simp only [KernelWedgeComponent]
  simp only [hA]
  rw [hW]
  simp only [signedPermutationSum]
  simp only [kernelIntegrand, raw, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Psi_U X s b _ hz,
    ArtinGalois.ConeSegmentHomotopy.kc]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [zsmul_eq_mul, Function.comp_apply]
  push_cast
  ring

end ArtinGaloisProofs.FiberIntegralDerivative
