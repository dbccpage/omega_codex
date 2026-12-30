import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.NodalMonodromy
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalConditions
open Polynomial Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.Y
open MoretBaillyTheory MoretBaillyTheory.TwistedCurvePlaneModel MoretBaillyTheory.SimpleRootsOfFibre MoretBaillyTheory.PlaneModelOfCover MoretBaillyTheory.AbsoluteGaloisTransfer ModularityOverCMFields.TorsionCoverOpenness

theorem torsionCoverLocalProperties_of (hpm : EllipticTateModule.T.PointMapAdditive) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) : TorsionCoverLocalProperties := by
  intro F W l r T _ act val hL hc
  have : ∀ i, NeZero (l i) := fun i => ⟨(hL.pr i).1.ne_zero⟩
  have hl := fun i => (hL.pr i).1
  refine ⟨open_action_of_cover hL hc, fun a ha => ⟨fun p h hd => ?_, fun p => ?_⟩⟩
  · obtain ⟨r₀, R, hh⟩ := ex_red W hpm torsionBasisReduction_of hl p ha
    exact unr_of hL hc hh h hd
  · obtain ⟨r₀, R, hh⟩ := ex_red W hpm torsionBasisReduction_of hl p ha
    exact ⟨fun H x₀ _ hS => fix_of hc hh H x₀ fun i => hS i _ ((R (pointToTuple hc x₀)).2 i),
      fun N x haN hx i => last_of dec hc hh haN hx i⟩

theorem torsionCoverExists_of (hpm : EllipticTateModule.T.PointMapAdditive) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) (placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality) : TorsionCoverExists := by
  intro F W l r hL h2 β hβ hdet
  have : ∀ i, NeZero (l i) := fun i => ⟨(hL.pr i).1.ne_zero⟩
  have hl := fun i => (hL.pr i).1
  have hr : ∀ i, IsHom (Gal F) (r i) := fun i => (hL.fz i).1
  obtain ⟨p₂⟩ := (placeExtension_holds Qb).1 2
  have hΔ : (gen Qb W).Δ ≠ 0 := (torsionBasisReduction_of.2 F Qb W 2 p₂ h2).1
  have := charZero_functionField_closure
  obtain ⟨r₀, R, hh⟩ := ex_red W hpm torsionBasisReduction_of hl p₂ h2
  obtain ⟨α₀, hα₀⟩ := hh.bij.2 ⟨β, hβ⟩
  have hc := cov_act W r hpm torsionBasisReduction_of hl hΔ hr
  have hβα : ∀ i m, r₀ (α₀.1 i m) = β i m := fun i m => by rw [← hh.hr, hα₀]
  refine ⟨Tp (gen Qb W) l, finite_torsionBasisTuples torsionBasisReduction_of hl hΔ, twistedAction₂ W r hpm torsionBasisReduction_of hl hΔ hr, Subtype.val, α₀, p₂, hc, ?_,
    fun H _ hS => fix_of hc hh H α₀ fun i => ?_⟩
  · intro g σ hg x hx
    obtain ⟨s, e, hsa, key, hI⟩ := dec_s p₂ g hg
    choose v hv using fun i => ((torsionBasisReduction_of.1 _ (gen Qb W) (l i) (hl i) hΔ).2.2 _ (α₀.2 i)).1 _
      ((twistedAction₂ W r hpm torsionBasisReduction_of hl hΔ hr g α₀).2 i)
    refine st_of hc α₀ g (RestrictScalarsRat₃ s) (restrictScalarsRat_mem_gal s) hI (fun i => (v i).val) (fun i => ?_) hv x hx
    have h := hdet i (RestrictScalarsRat₃ s) (restrictScalarsRat_mem_gal s) ((v i).val * (r i (RestrictScalarsRat₃ s)).val) (fun m => by
      rw [one_mulVec, one_mulVec, ← mulVec_mulVec, ← hβα, ← hv]
      have h1 := hc.tw g (RestrictScalarsRat₃ s) (restrictScalarsRat_mem_gal s) hI α₀ i m
      refine (congrArg r₀ h1).trans ?_
      rw [← hβα]
      exact hh.he _ _ (generic_ok_of_arithmeticAut W g) (ok_spc_of_fixed W s hsa) key (l i) _ (NeZero.ne _) (tors _ _))
    rw [det_mul] at h
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (r i (RestrictScalarsRat₃ s)).isUnit).mul_eq_right.1 h
  · have e : R (pointToTuple hc α₀) = ⟨β, hβ⟩ := hα₀
    rw [e]
    exact hS i

theorem torsionCoverExists_holds : TorsionCoverExists := torsionCoverExists_of EllipticTateModule.pointMap_additivity_holds torsionBasisReduction_holds placeExtension_holds
theorem torsionCoverLocalProperties_holds : TorsionCoverLocalProperties := torsionCoverLocalProperties_of EllipticTateModule.pointMap_additivity_holds torsionBasisReduction_holds (dec placeExtension_holds)
end ModularityOverCMFields.Y
