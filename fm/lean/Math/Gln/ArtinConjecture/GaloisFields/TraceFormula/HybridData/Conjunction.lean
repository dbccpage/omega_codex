import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.BoundedLocalFactor
import Gln.ArtinConjecture.GaloisFields.TraceFormula.HybridData.LimitOverPlaces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7j
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGaloisProofs.a12_l7n

section sys
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}

theorem sysX_sysU (S : Sys T Tw n gc g κ O) (h : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) : HasUniformLocalData S := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem at h
  obtain ⟨-, x, hx⟩ := h
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.EOk at hx
  intro i μ hμ
  obtain ⟨D, hD⟩ := hx.2.2.2.2.2.2 i μ hμ
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum at hD
  obtain ⟨f, h1, h2, h3, -, -⟩ := hD
  refine ⟨D.Φs, D.Φi, f, h1, ?_, h3⟩
  rw [Filter.eventually_cofinite]
  refine (Finset.finite_toSet (μ.support.image fun p => pl p)).subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  by_contra hn
  push Not at hn
  exact hv (h2 v (fun p hp => hn p hp))

theorem datum_admissible_and_bounded (S : Sys T Tw n gc g κ O) (hSX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ)
    (h : IsSupportedOffS T Tw n gc μ) :
    (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).IsAdmissibleLocalData₂ ∧ ∀ v, ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem at hSX
  obtain ⟨-, hx⟩ := hSX
  have hc := hx.choose_spec
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.EOk at hc
  obtain ⟨D0, hD0⟩ := hc.2.2.2.2.2.2 i μ h
  have e1 : ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S = hx.choose.1 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.E0; rw [dif_pos hx]
  have e2 : ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S = hx.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.T0; rw [dif_pos hx]
  have hh : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L10.T0 S) i μ D := by
    rw [e1, e2]; exact ⟨D0, hD0⟩
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW
  rw [dif_pos hh]
  have q := hh.choose_spec
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum at q
  obtain ⟨f', -, -, q3, q4, -⟩ := q
  obtain ⟨p1, p2, p3, p4⟩ := q3
  refine ⟨⟨p2, fun v hv => ?_, fun v hv => ?_⟩, fun v => ?_⟩
  · obtain ⟨ω, E, hT, hUn, _⟩ := p3 v hv
    exact ⟨ω, E, hT, hUn⟩
  · obtain ⟨ω, E, hT, hUn, _⟩ := p4 v hv
    exact ⟨ω, E, hT, hUn⟩
  · unfold ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd
    exact q4 v
end sys

theorem bdd_at {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {n : ℕ} (v : (places k).V) (D D' : FiniteLocalData g n)
    (hA : D.AgreeAtPlace₂ D' v) (hD : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D) : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D' := by
  have e1 : D.Φs v = D'.Φs v := funext hA.1
  have e2 : D.Φi v = D'.Φi v := funext hA.2
  unfold ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd at *
  rw [← e1, ← e2]
  exact hD

theorem pre7_pre9 (B : B7) (h : ForLargeUniformSystems B) : ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems B := by
  unfold ForLargeUniformSystems ForallTwistData at h
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hb g R
  obtain ⟨n₀, hn⟩ := h k k' L K hS T gc hb g R
  refine ⟨n₀, fun n hn₀ O => ?_⟩
  obtain ⟨M₁, hM⟩ := hn n hn₀ O
  refine ⟨M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, hκ⟩ := hM M₀ hM₀
  exact ⟨κ₀, fun κ hκ₀ Tw hTw S M hSX h1 h2 r hr => hκ κ hκ₀ Tw hTw S M (sysX_sysU S hSX) h1 h2 r hr⟩

theorem pre9_and (B₁ B₂ : B7) (h1 : ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems B₁) (h2 : ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems B₂) :
    ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems (fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r =>
      B₁ k k' L K hS T gc g R n O κ Tw S M r ∧ B₂ k k' L K hS T gc g R n O κ Tw S M r) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData at *
  intro k _ _ k' L K _ _ hS T gc hb g R
  obtain ⟨n₁, hn₁⟩ := h1 k k' L K hS T gc hb g R
  obtain ⟨n₂, hn₂⟩ := h2 k k' L K hS T gc hb g R
  refine ⟨max n₁ n₂, fun n hn O => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hn₁ n (le_of_max_le_left hn) O
  obtain ⟨M₂, hM₂⟩ := hn₂ n (le_of_max_le_right hn) O
  refine ⟨max M₁ M₂, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₁, hκ₁⟩ := hM₁ M₀ (le_of_max_le_left hM₀)
  obtain ⟨κ₂, hκ₂⟩ := hM₂ M₀ (le_of_max_le_right hM₀)
  refine ⟨max κ₁ κ₂, fun κ hκ Tw hTw S M hSU h1' h2' r hr => ⟨?_, ?_⟩⟩
  · exact hκ₁ κ (le_of_max_le_left hκ) Tw hTw S M hSU h1' h2' r hr
  · exact hκ₂ κ (le_of_max_le_right hκ) Tw hTw S M hSU h1' h2' r hr
end ArtinGaloisProofs.a12_l7j
