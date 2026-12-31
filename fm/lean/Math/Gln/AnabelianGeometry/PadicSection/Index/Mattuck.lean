import Gln.AnabelianGeometry.PadicSection.Index.MattuckArcs
import Gln.AnabelianGeometry.PadicSection.Index.MattuckChart
import Gln.AnabelianGeometry.PadicSection.Index.MattuckCompact
import Gln.AnabelianGeometry.PadicSection.Index.MattuckCount
import Gln.AnabelianGeometry.PadicSection.Index.MattuckGrowth

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences AbsoluteGrothendieck.CurvePlaceCharts MattuckArcs
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (IsRiemannGenus gen pt_up)

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)}

theorem GaloisModel.mattuckBound (M : GaloisModel Y) {n : ℕ} (hn : n.Prime) : M.MattuckBound n := by
  obtain ⟨YC, ι, hι⟩ : ∃ (YC : Cv ℂ_[p]) (ι : Y.F →+* YC.F), IsConstExt (PadicAlgCl p) ℂ_[p] ι := by
    obtain ⟨F, _, _, _, _, _, ι, hι⟩ := AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas.constantClassDimensionBound_holds₃ (PadicAlgCl p) Y.F ℂ_[p]
    exact ⟨⟨F⟩, ι, hι⟩
  have hg : IsRiemannGenus ℂ_[p] YC.F (gen (PadicAlgCl p) Y.F) := AbsoluteGrothendieck.KummerClassesFrobenius.KummerConstantExtension.gen_eq hι ▸ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus
  have := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.infinite_places (k := PadicAlgCl p) (F := Y.F)
  obtain ⟨B, hB, hrange, hd⟩ := existsNonspecialDivisor_holds YC _ (Set.range (pt_up hι)) hg
    (Set.infinite_range_of_injective (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.pt_up_inj hι))
  choose Z hZ using hrange
  choose u y huy using fun i => placeIsSimplePointOfPlaneModel_holds Y (Z i)
  choose P h0 comp_eq_chart using fun i => placeChartsExist_holds YC _ _ _ (good_at_place_constantExtension hι _ _ _ (huy i))
  have hP : IsBase P := ⟨hg, fun i => ⟨_, _, comp_eq_chart i⟩, by simpa only [h0, hZ] using hB,
    by simpa only [h0, hZ] using hd⟩
  have hspan : Submodule.span ℂ_[p] (rationalTangents (cs P) M.Γ (M.points.map (pull ι))) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℂ_[p] _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    exact tangent_mem_span M hι hP.isGroupChart hP.exists_tangent (huy i) (comp_eq_chart i)
      (hasTangent_single P i)
  obtain ⟨U, hopen, htorsion, hgrowth⟩ := exists_smallSubgroup hP.isGroupChart M.isOpen hspan hn
  refine mattuckBound_of M (AbsoluteGrothendieck.KummerClassesFrobenius.KummerConstantExtension.pull_inj conormProperties_holds divisorClassRepresentation_holds hι)
    (relIndex_points_ne_zero M hι fun u y pl h => ?_) hn htorsion hgrowth
  obtain ⟨v, hv⟩ := hP.exists_tangent u y pl h
  exact HasChartDeriv.eventually_mem (U := U) hv hopen

end MainClauses.AnabelianReciprocity.PadicSection.Index
