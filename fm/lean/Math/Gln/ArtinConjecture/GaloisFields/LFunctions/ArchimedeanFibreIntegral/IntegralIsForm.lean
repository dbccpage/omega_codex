import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.AnalyticReduction
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.HomotopyCorollary
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralOmega
open ArtinGalois.Z

section om
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def PullbackFormBySnd (η : X.ValuedDifferentialForm X.q) : ArtinGalois.ConeSegmentHomotopy.TwoVariableForm X X.q := fun a z =>
  (η z.2 a).compContinuousLinearMap (ContinuousLinearMap.snd ℝ X.H X.H)

theorem kint_raw_Om_eq_integral_operatorIntegrand (η : X.ValuedDifferentialForm X.q) (s : ℂ) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) :
    ArtinGalois.ConeSegmentHomotopy.coneKernelIntegral X s (ArtinGalois.ConeSegmentHomotopy.raw X (PullbackFormBySnd X η)) x a v = ∫ x' in X.cone, ArtinGaloisProofs.KernelOperatorEquivariance.operatorIntegrand X η s x a v x' := rfl

theorem pullbackFormBySnd_equivariant {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) : ArtinGalois.ConeSegmentHomotopy.IsEqv2 X (PullbackFormBySnd X η) where
  eqv g z hz a W := hη.eqv g z.2 hz.2 a (fun i => (W i).2)
  lev u hu z hz a := by
    simp only [PullbackFormBySnd]
    rw [hη.lev u hu z.2 hz.2 a]
  scale r hr z hz a W := hη.scale r hr z.2 hz.2 a (fun i => (W i).2)
  basic z hz a W i hi := hη.basic z.2 hz.2 a (fun i => (W i).2) i (by rw [hi])

theorem isBoundedLinearMap_comp_snd : IsBoundedLinearMap ℝ (fun f : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ) =>
    f.compContinuousLinearMap (ContinuousLinearMap.snd ℝ X.H X.H)) := by
  refine IsLinearMap.with_bound ⟨fun f g => by ext; simp, fun c f => by ext; simp⟩ 1 fun f => ?_
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le f _).trans ?_
  rw [one_mul]
  calc ‖f‖ * ‖ContinuousLinearMap.snd ℝ X.H X.H‖ ^ Fintype.card (Fin X.q) ≤ ‖f‖ * 1 := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ X.H X.H)
    _ = ‖f‖ := mul_one _

theorem contDiff_compContinuousLinearMap_snd : ContDiff ℝ ∞ (fun f : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ) =>
    f.compContinuousLinearMap (ContinuousLinearMap.snd ℝ X.H X.H)) := (isBoundedLinearMap_comp_snd X).contDiff

theorem pullbackFormBySnd_eq (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N) :
    PullbackFormBySnd X η a = fun z => (η z.2 a).compContinuousLinearMap (ContinuousLinearMap.snd ℝ X.H X.H) := rfl

theorem pullbackFormBySnd_contDiffOn {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (a : FiniteAdelicGeneralLinear₂ K N) :
    ContDiffOn ℝ ∞ (PullbackFormBySnd X η a) (X.cone ×ˢ X.cone) := by
  exact (contDiff_compContinuousLinearMap_snd X).comp_contDiffOn ((hη.smooth a).comp contDiffOn_snd fun z (hz : z ∈ X.cone ×ˢ X.cone) => hz.2)

theorem pullbackFormBySnd_growth {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (M : ℕ)
    (hM : ∀ k a, ∃ C : ℝ, ∀ x ∈ X.cone, ‖iteratedFDeriv ℝ k (η · a) x‖ ≤ C * X.sz x ^ (M + k)) :
    ArtinGalois.ConeSegmentHomotopy.TwoVariableFormGrowth X M (PullbackFormBySnd X η) := by
  intro a x₀ _
  obtain ⟨C0, hC0⟩ := hM 0 a
  obtain ⟨C1, hC1⟩ := hM 1 a
  have h0 : ∀ x' ∈ X.cone, ‖η x' a‖ ≤ C0 * X.sz x' ^ M := fun x' hx' => by
    have := hC0 x' hx'
    rwa [norm_iteratedFDeriv_zero, add_zero] at this
  have hsnd : ‖ContinuousLinearMap.snd ℝ X.H X.H‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ X.H X.H
  refine ⟨fun k => ⟨C0, 0, Filter.Eventually.of_forall fun x x' hx' => ?_⟩, C1, 0,
    Filter.Eventually.of_forall fun x x' hx' => ?_⟩
  · have hb : ‖(η x' a).compContinuousLinearMap (ContinuousLinearMap.snd ℝ X.H X.H)‖ ≤ C0 * X.sz x' ^ M := by
      refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
      calc ‖η x' a‖ * ‖ContinuousLinearMap.snd ℝ X.H X.H‖ ^ Fintype.card (Fin X.q) ≤ ‖η x' a‖ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hsnd
        _ ≤ C0 * X.sz x' ^ M := by rw [mul_one]; exact h0 x' hx'
    rw [pow_zero, mul_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [norm_iteratedFDeriv_zero]; exact hb
    · have hc : (fun y : X.H => PullbackFormBySnd X η a (y, x')) = fun _ => (η x' a).compContinuousLinearMap
          (ContinuousLinearMap.snd ℝ X.H X.H) := rfl
      rw [hc, iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, norm_zero]
      exact (norm_nonneg ((η x' a).compContinuousLinearMap (ContinuousLinearMap.snd ℝ X.H X.H))).trans hb
  · rw [pow_zero, mul_one]
    have hd : DifferentiableAt ℝ (η · a) x' :=
      ((hη.smooth a).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx')).differentiableAt (by simp)
    have hF := HasFDerivAt.comp (f := Prod.snd) (g := fun y => η y a) (x, x') hd.hasFDerivAt
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, x')))
    have hG := hF.continuousAlternatingMapCompContinuousLinearMap
      (hasFDerivAt_const (ContinuousLinearMap.snd ℝ X.H X.H) (x, x'))
    simp only [Function.comp_def] at hG
    have h1 := hC1 x' hx'
    refine ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans h1) fun m => ?_
    have e : iteratedFDeriv ℝ 1 (PullbackFormBySnd X η a) (x, x') m =
        (iteratedFDeriv ℝ 1 (η · a) x' (fun _ => (m 0).2)).compContinuousLinearMap
          (ContinuousLinearMap.snd ℝ X.H X.H) := by
      rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, pullbackFormBySnd_eq, hG.fderiv]
      simp
    rw [e, Fin.prod_univ_one]
    refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ 1 (η · a) x' (fun _ => (m 0).2)‖ * ‖ContinuousLinearMap.snd ℝ X.H X.H‖ ^
          Fintype.card (Fin X.q) ≤ ‖iteratedFDeriv ℝ 1 (η · a) x' (fun _ => (m 0).2)‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hsnd
      _ ≤ ‖iteratedFDeriv ℝ 1 (η · a) x'‖ * ‖m 0‖ := by
          rw [mul_one]
          refine ((iteratedFDeriv ℝ 1 (η · a) x').le_opNorm _).trans ?_
          rw [Fin.prod_univ_one]
          gcongr
          exact norm_snd_le (m 0)
      _ ≤ C1 * X.sz x' ^ (M + 1) * ‖m 0‖ := by gcongr

end om

theorem fibreIntegralIsSmoothForm_of_bounds (hKB : ArtinGalois.ConeSegmentHomotopy.KerBdS) (hFA : ArtinGalois.ConeSegmentHomotopy.FibreIntegralDifferentiation) (hKin : ArtinGalois.ConeSegmentHomotopy.KernelIntegralEquivariant) (hE2 : EtaGr2) : FibreIntegralIsSmoothForm := by
  intro hT _ hG K _ _ N X
  obtain ⟨M, hM⟩ := hE2 K N X X.q
  obtain ⟨r, hr⟩ := hFA hT hG hKB K N X M
  refine ⟨r, fun η hη s hs => ?_⟩
  have hB := fun a => hr s hs X.q (PullbackFormBySnd X η) (pullbackFormBySnd_contDiffOn X hη) (pullbackFormBySnd_growth X hη M fun k a => hM k false η hη a) a
  choose B hBs hBk _ using hB
  have hK := hKin K N X s X.q (PullbackFormBySnd X η) (pullbackFormBySnd_equivariant X hη)
  refine ⟨fun x a => B a x, ⟨fun a => hBs a, fun g x hx a v => ?_, fun u hu x hx a => ?_,
    fun r' hr' x hx a v => ?_, fun x hx a v i hi => ?_⟩, fun x hx a v => ?_⟩
  · show B (iK K N g * a) (X.act g x) (fun i => X.act g (v i)) = X.ρ false g *ᵥ B a x v
    rw [hBk _ _ (ArtinGaloisProofs.z6quo.act_cone X g hx), hBk _ _ hx]
    exact (hK x hx a v).1 g
  · refine ContinuousAlternatingMap.ext fun v => ?_
    show B (a * u) x v = B a x v
    rw [hBk _ _ hx, hBk _ _ hx]
    exact (hK x hx a v).2.1 u hu
  · show B a (r' • x) (r' • v) = B a x v
    rw [hBk _ _ (ArtinGaloisProofs.z6quo.smul_cone X hr' hx), hBk _ _ hx]
    exact (hK x hx a v).2.2.1 r' hr'
  · show B a x v = 0
    rw [hBk _ _ hx]
    exact (hK x hx a v).2.2.2 i hi
  · show B a x v = _
    rw [hBk _ _ hx]
    rfl

end ArtinGaloisProofs.KernelIntegralOmega
