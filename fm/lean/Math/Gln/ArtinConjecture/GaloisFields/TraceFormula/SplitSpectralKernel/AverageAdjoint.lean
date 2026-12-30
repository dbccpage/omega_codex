import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.InversionInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

section glob
variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K)

theorem splitEmbed_mul (a b c d : (g.Qs v h).x.G r) :
    splitPlacePoint g v h e (a * b) (c * d) = splitPlacePoint g v h e a c * splitPlacePoint g v h e b d :=
  (Psi g v h r e).map_mul (a, c) (b, d)

theorem splitEmbed_inv (a c : (g.Qs v h).x.G r) : splitPlacePoint g v h e a⁻¹ c⁻¹ = (splitPlacePoint g v h e a c)⁻¹ :=
  (Psi g v h r e).map_inv (a, c)

theorem splitEmbed_one : splitPlacePoint g v h e (1 : (g.Qs v h).x.G r) 1 = 1 := (Psi g v h r e).map_one

theorem y_eq (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) :
    splitPlacePoint g v h e (y (i1 g v h)) (Matrix.GeneralLinearGroup.map e.toRingHom (y (i2 g v h))) = y :=
  (Psi g v h r e).apply_symm_apply y

theorem update_fst_mul_eq_mul_embS (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) (p : (LocalCorrespondence.lf (i1 g v h).1).G r) :
    Function.update y (i1 g v h) (y (i1 g v h) * p) = y * splitPlacePoint g v h e p 1 := by
  funext t
  rcases cases_T g v h t with rfl | rfl
  · rw [Function.update_self, Pi.mul_apply]; exact congrArg _ (splitEmbed_apply_fst g v h e p 1).symm
  · rw [Function.update_of_ne (i12 g v h).symm, Pi.mul_apply]
    exact ((mul_one _).symm.trans (congrArg _ ((splitEmbed_apply_snd g v h e p 1).trans (map_one _)).symm))

theorem update_snd_mul_map_symm_eq_mul_embS (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) (q : (g.Qs v h).x.G r) :
    Function.update y (i2 g v h) (y (i2 g v h) *
      (show (LocalCorrespondence.lf (i2 g v h).1).G r from Matrix.GeneralLinearGroup.map e.symm.toRingHom q)) = y * splitPlacePoint g v h e 1 q := by
  funext t
  rcases cases_T g v h t with rfl | rfl
  · rw [Function.update_of_ne (i12 g v h), Pi.mul_apply]
    exact ((mul_one _).symm.trans (congrArg _ (splitEmbed_apply_fst g v h e 1 q).symm))
  · rw [Function.update_self, Pi.mul_apply]; exact congrArg _ (splitEmbed_apply_snd g v h e 1 q).symm

theorem continuous_splitEmbed (he : Continuous e) (hes : Continuous e.symm) :
    Continuous (fun p : (g.Qs v h).x.G r × (g.Qs v h).x.G r => splitPlacePoint g v h e p.1 p.2) :=
  Psi_cont g v h r e he hes

def av1 (μ0 : Measure ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ) (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ)
    (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) : ℂ := ∫ p, (ψ0 p)⁻¹ * f (y * splitPlacePoint g v h e p 1) ∂μ0
def av2 (μ0 : Measure ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ) (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ)
    (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) : ℂ := ∫ q, ψ0 q * f (y * splitPlacePoint g v h e 1 q) ∂μ0
def bv1 (μ0 : Measure ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ) (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ)
    (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) : ℂ := ∫ p, ψ0 p * f (y * splitPlacePoint g v h e p 1) ∂μ0
def bv2 (μ0 : Measure ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ) (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ)
    (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) : ℂ := ∫ q, (ψ0 q)⁻¹ * f (y * splitPlacePoint g v h e 1 q) ∂μ0

variable (he : Continuous e) (hes : Continuous e.symm)
  (P0 : Subgroup ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ) (μ0 : Measure ((g.Qs v h).x.G r))
  (hc : IsCompact (P0 : Set ((g.Qs v h).x.G r))) (hψc : Continuous ψ0)
  (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
  (hH : IsHaarProbabilityOnSubgroup P0 μ0)

include he hes hc hψc hmul hn hH in
theorem adj1 (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (f W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) (hW : Continuous W) :
    ∫ y, av1 g v h e μ0 ψ0 f y * W y ∂μ = ∫ y, f y * bv1 g v h e μ0 ψ0 W y ∂μ := by
  obtain ⟨hprob, hnull, -, hinv⟩ := hH
  have hae : ∀ᵐ p ∂μ0, p ∈ P0 := by rw [ae_iff]; exact hnull
  have hfc : Continuous (fun p : (g.Qs v h).x.G r => (splitPlacePoint g v h e p 1)⁻¹) :=
    ((continuous_splitEmbed g v h e he hes).comp (continuous_id.prodMk continuous_const)).inv
  have key := ArtinGaloisProofs.LocalAveragingAdjoint.adj μ μ0 (P0 : Set _) hc hnull (fun p => (splitPlacePoint g v h e p 1)⁻¹) hfc
    (fun p => (starRingEnd ℂ) (ψ0 p)) (Complex.continuous_conj.comp hψc) f W hf hs hW
  unfold ArtinGaloisProofs.LocalAveragingAdjoint.T ArtinGaloisProofs.LocalAveragingAdjoint.AdjointAveragingOperator at key
  have e1 : ∀ y, av1 g v h e μ0 ψ0 f y =
      ∫ z, (starRingEnd ℂ) (ψ0 z) * f (y * ((splitPlacePoint g v h e z 1)⁻¹)⁻¹) ∂μ0 := by
    intro y; unfold av1
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [inv_inv, inv_eq_conj _ (hn p hp)]
  have e2 : ∀ y, bv1 g v h e μ0 ψ0 W y =
      ∫ z, (starRingEnd ℂ) (ψ0 z) * W (y * (splitPlacePoint g v h e z 1)⁻¹) ∂μ0 := by
    intro y; unfold bv1
    rw [int_inv μ0 hinv (fun z => (starRingEnd ℂ) (ψ0 z) * W (y * (splitPlacePoint g v h e z 1)⁻¹))]
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [← splitEmbed_inv, inv_inv, inv_one, psi_inv P0 ψ0 hmul hn p hp, inv_eq_conj _ (hn p hp), Complex.conj_conj]
  simp only [e1, e2]; exact key

include he hes hc hψc hmul hn hH in
theorem adj2 (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (f W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) (hW : Continuous W) :
    ∫ y, av2 g v h e μ0 ψ0 f y * W y ∂μ = ∫ y, f y * bv2 g v h e μ0 ψ0 W y ∂μ := by
  obtain ⟨hprob, hnull, -, hinv⟩ := hH
  have hae : ∀ᵐ p ∂μ0, p ∈ P0 := by rw [ae_iff]; exact hnull
  have hfc : Continuous (fun p : (g.Qs v h).x.G r => (splitPlacePoint g v h e 1 p)⁻¹) :=
    ((continuous_splitEmbed g v h e he hes).comp (continuous_const.prodMk continuous_id)).inv
  have key := ArtinGaloisProofs.LocalAveragingAdjoint.adj μ μ0 (P0 : Set _) hc hnull (fun p => (splitPlacePoint g v h e 1 p)⁻¹) hfc
    ψ0 hψc f W hf hs hW
  unfold ArtinGaloisProofs.LocalAveragingAdjoint.T ArtinGaloisProofs.LocalAveragingAdjoint.AdjointAveragingOperator at key
  have e1 : ∀ y, av2 g v h e μ0 ψ0 f y = ∫ z, ψ0 z * f (y * ((splitPlacePoint g v h e 1 z)⁻¹)⁻¹) ∂μ0 := by
    intro y; unfold av2; simp only [inv_inv]
  have e2 : ∀ y, bv2 g v h e μ0 ψ0 W y = ∫ z, ψ0 z * W (y * (splitPlacePoint g v h e 1 z)⁻¹) ∂μ0 := by
    intro y; unfold bv2
    rw [int_inv μ0 hinv (fun z => ψ0 z * W (y * (splitPlacePoint g v h e 1 z)⁻¹))]
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [← splitEmbed_inv, inv_inv, inv_one, psi_inv P0 ψ0 hmul hn p hp]
  simp only [e1, e2]; exact key
end glob
end ArtinGaloisProofs.SplitPairEmbedding
