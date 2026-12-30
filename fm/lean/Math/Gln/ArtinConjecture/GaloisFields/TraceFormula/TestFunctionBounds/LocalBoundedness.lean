import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.AdelicToLocalBounds
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.LocalComponentsAction
import Gln.ArtinConjecture.GaloisFields.TraceFormula.TestFunctionBounds.InertPlace
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalTestBoundedness
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

theorem bar_bar (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (t : RamanujanSelberg.G k N) :
    g.bar (g.bar t) = t := by
  have hc := (hCS k g.c g.hc).1
  refine Units.ext (Matrix.ext fun a b => ?_)
  show g.c (g.c (t.val a b)) = t.val a b
  exact hc _

theorem split_pt (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k)
    (hw : conjOf w ≠ w) (Y : GL (Fin N) (w.adicCompletion k)) :
    ∃ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s ∧ cpt w s = Y := by
  refine ⟨RamanujanSelberg.finitePlaceEmbedding w Y * (g.bar (RamanujanSelberg.finitePlaceEmbedding w Y))⁻¹, ?_, ?_⟩
  · show _ * g.bar _ = 1
    have hm : ∀ a b : RamanujanSelberg.G k N, g.bar (a * b) = g.bar a * g.bar b := fun a b => by unfold GlobalChoices.bar; rw [map_mul]
    have hi : ∀ a : RamanujanSelberg.G k N, g.bar a⁻¹ = (g.bar a)⁻¹ := fun a => by unfold GlobalChoices.bar; rw [map_inv]
    rw [hm, hi, bar_bar hCS g]; group
  · rw [map_mul, map_inv, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self, ArtinGaloisProofs.ThetaSpectralExpansion.bar_jFin_cpt hCS g w w Y hw, inv_one, mul_one]
end ArtinGaloisProofs.LocalTestBoundedness

namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem bddLoc_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.BddLoc := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.BddLoc
  intro hCS k _ _ g n v D hOk hB
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ω, _, hT, -⟩ := hOk.2.1 v h
    obtain ⟨B, hB⟩ := hB
    refine ⟨max B 0, fun x => ?_⟩
    by_cases hx : D.Φs v h x = 0
    · rw [hx, norm_zero]; exact le_max_right _ _
    obtain ⟨-, ⟨C, -, -, hC⟩, -⟩ := hT
    have hu : IsUnit x := (Matrix.isUnit_iff_isUnit_det x).2 (hC x hx).1
    have hw : conjOf (g.Qs v h).w ≠ (g.Qs v h).w := by rw [(g.hs v h).1]; exact h
    obtain ⟨s, hs, hsx⟩ := ArtinGaloisProofs.LocalTestBoundedness.split_pt hCS g (g.Qs v h).w hw hu.unit
    have := hB s hs
    rw [dif_pos h, hsx, IsUnit.unit_spec] at this
    exact this.trans (le_max_left _ _)
  · obtain ⟨ω, _, hT, -⟩ := hOk.2.2 v h
    exact ArtinGaloisProofs.LocalTestBoundedness.test_bdd _ ω _ hT
end ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound
