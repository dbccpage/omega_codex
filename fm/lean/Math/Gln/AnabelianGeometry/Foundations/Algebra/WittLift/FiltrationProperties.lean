import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.FiltrationComplement
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.PolynomialDegree
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.PowerSpan

noncomputable section

namespace PadicSections
namespace G
namespace FreeSummandFiltrationProof

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel PadicSections.G.FiltrationStepsFreeFinite

theorem fn_le {R : Type} [CommRing R] {Y : Finset R} {a b : ℕ} (h : a ≤ b) :
    PoleOrderFiltrationStep R Y a ≤ PoleOrderFiltrationStep R Y b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact PsiOnFractions.fn_mono a j

theorem freeSummandFiltration_holds : PadicSections.G.GeoOfAxPl.FreeSummandFiltration := by
  intro p _ k _ _ _ om q _ Fs Fb hFb κ
  rcases subsingleton_or_nontrivial (WittLevelRing om q κ) with hR | hR
  · have : Subsingleton (LevelAdjoinRootRing om q κ Fs Fb) := Module.subsingleton (WittLevelRing om q κ) _
    refine ⟨fun m x _ => Subsingleton.elim x 0 ▸ zero_mem _,
      fun a => ⟨0, Subsingleton.elim a 0 ▸ zero_mem _⟩, fun m => ⟨?_, ?_, ⊤, ?_⟩⟩
    · exact Module.Free.of_subsingleton' _ _
    · exact Module.Finite.of_finite
    · rw [show LevelAlgebraFiltration om q κ Fs Fb m = ⊥ from Submodule.eq_bot_of_subsingleton]
      exact isCompl_bot_top
  · have : Nontrivial (A0k om q κ Fs) := (PsiOnFractions.loc_inj (TeichmullerLiftedPoints om q κ Fs)).nontrivial
    have hg := LiftedPolynomialMonicDegree.monic_Fk om q κ Fs Fb hFb
    have hfm : ∀ m, LevelAlgebraFiltration om q κ Fs Fb m =
        RootPowerSpan (LevelPolynomialLift om q κ Fs Fb) (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) m) := fun m => by
      rw [LevelAlgebraFiltration, RootPowerSpan, LiftedPolynomialMonicDegree.natDegree_Fk_of_monic om q κ Fs Fb hFb]
      rfl
    refine ⟨fun m => ?_, fun a => ?_, fun m => ?_⟩
    · rw [hfm, hfm]
      exact gm_mono _ (PsiOnFractions.fn_mono m 1)
    · choose mi hmi using fun i => FiltrationComplement.exh (TeichmullerLiftedPoints om q κ Fs) (eb (R := WittLevelRing om q κ) hg a i)
      refine ⟨Finset.univ.sup mi, ?_⟩
      rw [hfm, gm_eq hg]
      simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies,
        LinearEquiv.coe_coe]
      intro i
      exact fn_le (Finset.le_sup (Finset.mem_univ i)) (hmi i)
    · rw [hfm]
      exact ⟨gm_free hg _, gm_finite hg _, RootPowerSpan _ (FiltrationComplement.FiltrationComplementSubmodule (TeichmullerLiftedPoints om q κ Fs) m),
        gm_isCompl hg (FiltrationComplement.isCompl (TeichmullerLiftedPoints om q κ Fs) m)⟩

end FreeSummandFiltrationProof
end G
end PadicSections
