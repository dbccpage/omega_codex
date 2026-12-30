import Gln.ArtinConjecture.GaloisFields.Statements.Periods.NonvanishingFiniteVolume
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.FixedPointIsomorphism
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.AutomorphicVectorIntegrability
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

theorem exists_admissible_measureDatum (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) :
    ∃ d : UnfoldingMeasureData g N, d.IsAdmissibleMeasureData := by
  have hFix := ArtinGalois.AutomorphicHeckeAnalysis.Wl.xFix_holds hCS
  obtain ⟨μF, DF, e1, e2, e3, e4, e5⟩ := ArtinGaloisProofs.MeanTestUnfolding.exists_biinvariant_measure_fundamentalDomain hFix g N
  obtain ⟨R, hRGQ, hdec, e, he⟩ := ArtinGaloisProofs.MeanTestUnfolding.exists_orbit_representative k g N
  have hGQc : (RationalGeneralLinear k N : Set (RamanujanSelberg.G k N)).Countable :=
    Set.countable_coe_iff.mp (ArtinGaloisProofs.MeanTestUnfolding.countable_GQ (k := k) (N := N))
  have hRc : Countable R := (Set.Countable.mono hRGQ hGQc).to_subtype
  have := (g.Z N).h
  exact ⟨⟨μF, DF, ⋃ ρ : R, ρ.1 • (g.Z N).D⟩, e1, e2, e3, e4, e5, ArtinGaloisProofs.MeanTestUnfolding.fd_union (g.Z N).μ (RationalGeneralLinear k N) _
      (sup_le inf_le_left (ArtinGaloisProofs.MeanTestUnfolding.rationalCentre_le_rationalPoints (k := k))) R hRGQ hdec _ (g.Z N).fd⟩

theorem continuous_bounded_of_mem_automorphicSpan {k : Fld} [NumberField k] {N : ℕ} {f φ : RamanujanSelberg.G k N → ℂ} (h : φ ∈ ArtinGalois.Aut.SatakeSpan f) :
    Continuous φ ∧ ∃ C, ∀ x, ‖φ x‖ ≤ C := by
  unfold ArtinGalois.Aut.SatakeSpan at h
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨hx.2.1.cont, hx.2.1.bdd⟩
  | zero => exact ⟨continuous_const, 0, fun x => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨cx, Cx, hCx⟩ := hx
    obtain ⟨cy, Cy, hCy⟩ := hy
    exact ⟨cx.add cy, Cx + Cy, fun z => (norm_add_le _ _).trans (add_le_add (hCx z) (hCy z))⟩
  | smul a x _ hx =>
    obtain ⟨cx, Cx, hCx⟩ := hx
    refine ⟨continuous_const.mul cx, ‖a‖ * Cx, fun z => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hCx z) (norm_nonneg _)

theorem integrableOn_of_continuous_bounded {k : Fld} [NumberField k] {N : ℕ} {φ : RamanujanSelberg.G k N → ℂ} (hc : Continuous φ) (hb : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    (μ : Measure (RamanujanSelberg.G k N)) (s : Set (RamanujanSelberg.G k N)) (hs : μ s < ⊤) : IntegrableOn φ s μ := by
  have : BorelSpace (RamanujanSelberg.G k N) := ⟨rfl⟩
  obtain ⟨C, hC⟩ := hb
  exact Measure.integrableOn_of_bounded (M := C) hs.ne hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC x)

end ArtinGaloisProofs.AutomorphicVectorIntegrability
