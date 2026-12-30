import Gln.ArtinConjecture.GaloisFields.Analysis.ConeRadialIntegration.Injectivity
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ConeRadialIntegral
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
variable (hq : X.q + X.q' + 1 = Fintype.card X.ι) (σ : Fin (Fintype.card X.ι) → X.Z) (a : FiniteAdelicGeneralLinear₂ K N)

def wv (i : Fin (X.q' + X.q)) : X.H := ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ i.succ - ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ 0

def ConeSimplexLinearMap : (Fin (X.q' + X.q) → ℝ) →L[ℝ] X.H :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (X.q' + X.q) => ℝ) i).smulRight (wv X hq σ i)

theorem Wm_eq_sum_smul_wv (t : Fin (X.q' + X.q) → ℝ) : ConeSimplexLinearMap X hq σ t = ∑ i, t i • wv X hq σ i := by
  simp [ConeSimplexLinearMap]

theorem Wm_pi_single_eq_wv (i : Fin (X.q' + X.q)) : ConeSimplexLinearMap X hq σ (Pi.single i 1) = wv X hq σ i := by
  rw [Wm_eq_sum_smul_wv]; simp [Pi.single_apply]

theorem pt_aff (t : Fin (X.q' + X.q) → ℝ) : X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t = ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ 0 + ConeSimplexLinearMap X hq σ t := by
  rw [Wm_eq_sum_smul_wv]; rfl

def Rr' (z : E X) : E X →L[ℝ] ℝ :=
  ρ0 X hq σ a z.2 • (Real.exp (z.1 / (kk X : ℝ)) • ((kk X : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ _)) +
    Real.exp (z.1 / (kk X : ℝ)) • ((fderiv ℝ (ρ0 X hq σ a) z.2).comp (ContinuousLinearMap.snd ℝ ℝ _))

def Ψ' (z : E X) : E X →L[ℝ] X.H :=
  RadialParameter X hq σ a z • ((ConeSimplexLinearMap X hq σ).comp (ContinuousLinearMap.snd ℝ ℝ _)) +
    (Rr' X hq σ a z).smulRight (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2)

variable (hσ : ∀ i, (σ i).1 ∈ X.cone)
include hσ

theorem ρ0_diff {t : Fin (X.q' + X.q) → ℝ} (ht : t ∈ openStdSimplexCoords _) : DifferentiableAt ℝ (ρ0 X hq σ a) t := by
  have hA := A_pos X hq σ a hσ ht
  have hd : DifferentiableAt ℝ (fun t => X.detProduct₂ (X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) t) * Setup.adet a) t := by
    apply DifferentiableAt.mul_const
    apply (differentiable_dete X).differentiableAt.comp
    rw [show X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) = fun t => ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ 0 + ConeSimplexLinearMap X hq σ t from funext (pt_aff X hq σ)]
    exact ((ConeSimplexLinearMap X hq σ).differentiableAt).const_add _
  exact hd.rpow_const (Or.inl hA.ne')

theorem hasFDeriv_Ψ {z : E X} (hz : z.2 ∈ openStdSimplexCoords _) : HasFDerivAt (Ψ X hq σ a) (Ψ' X hq σ a z) z := by
  have hφ : HasFDerivAt (fun z : E X => z.1 / (kk X : ℝ)) ((kk X : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ _) z := by
    rw [show (fun z : E X => z.1 / (kk X : ℝ)) = ⇑((kk X : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (Fin (X.q' + X.q) → ℝ))
      from by funext z'; simp [div_eq_inv_mul]]
    exact ContinuousLinearMap.hasFDerivAt _
  have hexp := hφ.exp
  have hρ : HasFDerivAt (fun z : E X => ρ0 X hq σ a z.2)
      ((fderiv ℝ (ρ0 X hq σ a) z.2).comp (ContinuousLinearMap.snd ℝ ℝ _)) z :=
    (ρ0_diff X hq σ a hσ hz).hasFDerivAt.comp z (hasFDerivAt_snd)
  have hR : HasFDerivAt (RadialParameter X hq σ a) (Rr' X hq σ a z) z := hρ.mul hexp
  have hp : HasFDerivAt (fun z : E X => X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2) ((ConeSimplexLinearMap X hq σ).comp (ContinuousLinearMap.snd ℝ ℝ _)) z := by
    have h1 := (((ConeSimplexLinearMap X hq σ).hasFDerivAt (x := z.2)).const_add (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ 0)).comp z hasFDerivAt_snd
    rw [show (fun z : E X => X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2) = (fun x => ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ 0 + ConeSimplexLinearMap X hq σ x) ∘ Prod.snd
      from by funext z'; exact pt_aff X hq σ z'.2]
    exact h1
  exact hR.smul hp

omit hσ in
theorem Ψ'_inl (z : E X) : Ψ' X hq σ a z (bE X (.inl ())) = (kk X : ℝ)⁻¹ • Ψ X hq σ a z := by
  rw [radialCoordBasis_inl]
  simp only [Ψ', Rr', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
    map_zero, smul_zero, zero_add, add_zero, smul_eq_mul, mul_one, Ψ, RadialParameter]
  rw [smul_smul]; congr 1; ring

omit hσ in
theorem Ψ'_inr (z : E X) : ∃ c : Fin X.q' ⊕ Fin X.q → ℝ, ∀ k, Ψ' X hq σ a z (bE X (.inr k)) =
    RadialParameter X hq σ a z • wv X hq σ (finSumFinEquiv k) + c k • X.pt (ArtinGalois.CupProductOnCone.reindexedSimplexVertices X hq σ) z.2 := by
  refine ⟨fun k => Rr' X hq σ a z (0, Pi.single (finSumFinEquiv k) 1), fun k => ?_⟩
  rw [Ψ', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.smulRight_apply, radialCoordBasis_inr]
  simp only [ContinuousLinearMap.coe_snd', Wm_pi_single_eq_wv]

end ArtinGaloisProofs.ConeRadialIntegral
