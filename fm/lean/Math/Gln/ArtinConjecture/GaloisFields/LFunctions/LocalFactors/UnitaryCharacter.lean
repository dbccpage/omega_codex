import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
import Gln.ArtinConjecture.GaloisFields.TraceFormula.TestFunctionBounds.LocalBoundedness
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnitaryDatumExistence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem iter_le {X : Type*} (Φ : X → ℂ) (B : ℝ) (hB : ∀ x, ‖Φ x‖ ≤ B) (A : X → X) (c : ℂ)
    (h : ∀ s, Φ (A s) = c * Φ s) (s0 : X) (h0 : Φ s0 ≠ 0) : ‖c‖ ≤ 1 := by
  have hit : ∀ m : ℕ, Φ (A^[m] s0) = c ^ m * Φ s0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', h, ih, pow_succ]; ring
  by_contra hc0
  have hc : 1 < ‖c‖ := lt_of_not_ge hc0
  have hpos : 0 < ‖Φ s0‖ := norm_pos_iff.2 h0
  have ht := tendsto_pow_atTop_atTop_of_one_lt hc
  obtain ⟨m, hm⟩ := (ht.eventually_gt_atTop (B / ‖Φ s0‖)).exists
  have hb := hB (A^[m] s0)
  rw [hit, norm_mul, norm_pow] at hb
  rw [div_lt_iff₀ hpos] at hm
  linarith

theorem unit_of_le {K : Type} [Field K] (ω : Kˣ →* ℂˣ) (h : ∀ z, ‖((ω z : ℂˣ) : ℂ)‖ ≤ 1) : IsUnitaryCharacter₂ ω := by
  intro z
  have h1 : ‖((ω z : ℂˣ) : ℂ)‖ * ‖((ω z⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
    rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, norm_one]
  have a := h z
  have b := h z⁻¹
  have c1 := norm_nonneg ((ω z : ℂˣ) : ℂ)
  have c2 := norm_nonneg ((ω z⁻¹ : ℂˣ) : ℂ)
  nlinarith

section loc
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem split_unit (Q : QS G) {N : ℕ} (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ)
    (hT : Q.Test ω Φ) (B : ℝ) (hB : ∀ x, ‖Φ x‖ ≤ B) : ∃ ω' : Q.x.Kˣ →* ℂˣ, Q.Test ω' Φ ∧ IsUnitaryCharacter₂ ω' := by
  by_cases hz : ∀ s, Φ s = 0
  · exact ⟨1, ⟨hT.1, hT.2.1, fun z s => by simp [hz]⟩, fun z => by simp⟩
  · obtain ⟨s0, h0⟩ := not_forall.mp hz
    exact ⟨ω, hT, unit_of_le ω fun z =>
      iter_le Φ B hB (fun s => (z : Q.x.K) • s) _ (hT.2.2 z) s0 h0⟩

theorem inert_unit (Q : QL G) {N : ℕ} (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ)
    (hT : Q.Test ω Φ) (B : ℝ) (hB : ∀ x, ‖Φ x‖ ≤ B) : ∃ ω' : Q.x.Kˣ →* ℂˣ, Q.Test ω' Φ ∧ IsUnitaryCharacter₂ ω' := by
  by_cases hz : ∀ s, Φ s = 0
  · exact ⟨1, ⟨hT.1, hT.2.1, hT.2.2.1, fun z s => by simp [hz]⟩, fun z => by simp⟩
  · obtain ⟨s0, h0⟩ := not_forall.mp hz
    exact ⟨ω, hT, unit_of_le ω fun z =>
      iter_le Φ B hB (fun s => Q.act s ((z : Q.x.K) • 1)) _ (hT.2.2.2 z) s0 h0⟩
end loc

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem std_ex {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}
    {S : Sys T Tw n gc g κ O} (hX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ)
    (hoff : IsSupportedOffS T Tw n gc μ) :
    ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) i μ (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) := by
  obtain ⟨-, x, hx⟩ := hX
  have h : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L10.EOk S x := ⟨x, hx⟩
  have hE : ArtinGalois.AutomorphicHeckeAnalysis.L10.EOk S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S, ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 ArtinGalois.AutomorphicHeckeAnalysis.L10.T0
    rw [dif_pos h, dif_pos h]
    exact h.choose_spec
  have hst : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) i μ D := hE.2.2.2.2.2.2 i μ hoff
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW
  rw [dif_pos hst]
  exact hst.choose_spec

theorem unit {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}
    (S : Sys T Tw n gc g κ O) (hX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) : ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.UnitExB T gc g n O κ Tw S := by
  intro i μ hoff v
  obtain ⟨f, -, -, hP, hBd, -⟩ := std_ex hX i μ hoff
  have hOk : (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).IsAdmissibleLocalData₂ := by
    refine ⟨hP.2.1, fun v h => ?_, fun v h => ?_⟩
    · obtain ⟨ω, E, hT, hU, -⟩ := hP.2.2.1 v h
      exact ⟨ω, E, hT, hU⟩
    · obtain ⟨ω, E, hT, hU, -⟩ := hP.2.2.2 v h
      exact ⟨ω, E, hT, hU⟩
  have hb := ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.bddLoc_holds ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g n v _ hOk (hBd v)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ω, E, hT, -⟩ := hP.2.2.1 v h
    obtain ⟨B, hB⟩ := hb.1 h
    exact split_unit _ ω _ hT B hB
  · obtain ⟨ω, E, hT, -⟩ := hP.2.2.2 v h
    obtain ⟨B, hB⟩ := hb.2 h
    exact inert_unit _ ω _ hT B hB
end body
end ArtinGaloisProofs.UnitaryDatumExistence

theorem ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.unitEx9_holds : ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.UnitEx9 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.UnitEx9 ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc _ g R
  exact ⟨0, fun n _ O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw _ S M hX _ _ r _ => ArtinGaloisProofs.UnitaryDatumExistence.unit S hX⟩⟩⟩
