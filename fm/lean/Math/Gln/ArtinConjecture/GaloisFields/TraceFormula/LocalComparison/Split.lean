import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocallyConstantSlicePairing
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalComparison.SplitDoubleIntegral
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalComparison.SplitGroup
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitLocalGlobalComparison
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound

section glob
variable {k : Fld} [NumberField k] [IsCMField k]

theorem localKernel_emb (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (r : ℕ)
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (hiso : ∀ y, ‖e y‖ = ‖y‖) {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) (g.Qs v h).x.K → ℂ) (M : ℝ) (j : ℤ) (a c : (g.Qs v h).x.G r) :
    splitLocalSliceFactor g v h e Φ M j (splitPlacePoint g v h e a c) =
      ((((((g.Qs v h).x.q : ℕ) : ℝ) ^ (-j) : ℝ) : ℂ) ^ (M : ℂ)) *
        (if ‖a.val.det‖ * ‖c.val.det‖ = (((g.Qs v h).x.q : ℕ) : ℝ) ^ (-j) then (g.Qs v h).SplitSliceIntegral N r Φ a c else 0) := by
  have e1 : splitPlacePoint g v h e a c ⟨_, split_place_mem_placesAbove g v h⟩ = a := splitEmbed_apply_fst g v h e a c
  have e2 : splitPlacePoint g v h e a c ⟨_, conjOf_split_place_mem_placesAbove g v h⟩ = Matrix.GeneralLinearGroup.map e.symm.toRingHom c :=
    splitEmbed_apply_snd g v h e a c
  unfold splitLocalSliceFactor
  rw [e1, e2, map_map_e, norm_det_symm g v h e hiso, ← q_eq g v h]
  split_ifs with hc
  · rw [hc]; ring
  · simp

theorem slice_eq (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (r : ℕ)
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) (g.Qs v h).x.K → ℂ) (M : ℝ) (j : ℤ)
    (W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) (c₁ c₂ : (g.Qs v h).x.G r) :
    (if ‖c₁.val.det‖ * ‖c₂.val.det‖ = (((g.Qs v h).x.q : ℕ) : ℝ) ^ (-j) then
      (g.Qs v h).SplitSliceIntegral N r Φ c₁ c₂ * W (splitPlacePoint g v h e c₁ c₂) * ((‖c₁.val.det‖ * ‖c₂.val.det‖ : ℝ) : ℂ) ^ (M : ℂ) else 0) =
      ((((((g.Qs v h).x.q : ℕ) : ℝ) ^ (-j) : ℝ) : ℂ) ^ (M : ℂ)) *
        ((if ‖c₁.val.det‖ * ‖c₂.val.det‖ = (((g.Qs v h).x.q : ℕ) : ℝ) ^ (-j) then (g.Qs v h).SplitSliceIntegral N r Φ c₁ c₂ else 0) *
          W (splitPlacePoint g v h e c₁ c₂)) := by
  split_ifs with hc
  · rw [hc]; ring
  · simp
end glob
end ArtinGaloisProofs.SplitLocalGlobalComparison

open ArtinGaloisProofs.SplitLocalGlobalComparison in
theorem ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.linkS2_holds : ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkS2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkS2
  intro k _ _ g v h r' e he hes hiso hconj
  let μ₀ : Measure ((g.Qs v h).x.G (r' + 1)) := Measure.haar
  obtain ⟨κ, hκ⟩ := ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.key (g.Qs v h).D μ₀ inferInstance
  have hκ' : KeyP (g.Qs v h).D μ₀ κ := hκ
  have hk0 : κ ≠ 0 := kappa_ne (g.Qs v h).D μ₀ κ hκ'
  refine ⟨(μ₀.prod μ₀).map (SplitContinuousMulEquiv g v h (r' + 1) e he hes), κ * κ, haar_map g v h (r' + 1) e he hes μ₀,
    right_map g v h (r' + 1) e he hes μ₀, mul_ne_zero hk0 hk0, ?_⟩
  intro N Φ M hS j W hW
  rw [int_map]
  simp only [localKernel_emb g v h (r' + 1) e hiso, mul_assoc]
  rw [integral_const_mul]
  have hF1 := (hS (-j)).1
  have hF2 := (hS (-j)).2
  have hWc : IsLocallyConstant fun p : (g.Qs v h).x.G (r' + 1) × (g.Qs v h).x.G (r' + 1) =>
      W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e p.1 p.2) := hW.comp_continuous (Psi_cont g v h (r' + 1) e he hes)
  have hD := double (g.Qs v h).D μ₀ κ hκ' (fun p : (g.Qs v h).x.G (r' + 1) × (g.Qs v h).x.G (r' + 1) =>
    (if ‖p.1.val.det‖ * ‖p.2.val.det‖ = (((g.Qs v h).x.q : ℕ) : ℝ) ^ (-j) then (g.Qs v h).SplitSliceIntegral N (r' + 1) Φ p.1 p.2
      else 0) * W (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e p.1 p.2)) (hF1.mul hWc) hF2.mul_right
  rw [hD]
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.sliceK
  simp only [unitriangular_eq_unitriangularOfEntries, ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.ev_eq, slice_eq g v h (r' + 1) e Φ M j W, integral_const_mul, unipotentQuotientIntegral_const_mul₃]
  ring
