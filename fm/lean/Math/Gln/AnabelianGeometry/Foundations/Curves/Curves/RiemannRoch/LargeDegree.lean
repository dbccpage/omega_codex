import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesOfFiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace K

open B

theorem riemann_roch_large_degree : RiemannRochLargeDegree.{0} := by
  intro k F _ _ _ _ hF g hg D hD
  have hdeg1 : ∀ V : HPlace k F, V.deg = 1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1
  obtain ⟨x, hx, halg⟩ := hF.2.1
  let _ : Algebra (RatFunc k) F := (PadicSections.V.CPBase_lift hx).toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) F :=
    IsScalarTower.of_algebraMap_eq (fun c => ((PadicSections.V.CPBase_lift hx).commutes c).symm)
  have : FiniteDimensional (RatFunc k) F :=
    PadicSections.V.CPBase_findim hF (PadicSections.V.CPBase_lift_X hx) halg
  obtain ⟨g', hg', hRR⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.rrs k F
  have hG : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.IsRiemannGenus k F (g : ℤ) := by
    refine ⟨fun (E : HDiv k F) => ?_, ?_⟩
    · have h1 := (hg.1 E).2
      rw [PadicSections.V.lSp_eq_span_riemannRochSpace, PadicSections.V.CPBase_deg hdeg1] at h1
      exact h1
    · obtain ⟨E, hE⟩ := hg.2
      refine ⟨E, ?_⟩
      rw [PadicSections.V.lSp_eq_span_riemannRochSpace, PadicSections.V.CPBase_deg hdeg1] at hE
      exact hE
  have hgg : (g : ℤ) = g' := AbsoluteGrothendieck.ClassGroupPTorsion.C.isGenus_unique hG hg'
  have hD' : 2 * (g' : ℤ) - 1 ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg D := by
    rw [← PadicSections.V.CPBase_deg hdeg1, ← hgg]
    exact hD
  have h2 := hRR D hD'
  rw [PadicSections.V.lSp_eq_span_riemannRochSpace, PadicSections.V.CPBase_deg hdeg1, hgg]
  exact h2

theorem riemann_roch_one_point_step : RiemannRochDimAddPlaceLe.{0} := by
  intro k F _ _ _ _ hF D P
  obtain ⟨x, hx, halg⟩ := hF.2.1
  let _ : Algebra (RatFunc k) F := (PadicSections.V.CPBase_lift hx).toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) F :=
    IsScalarTower.of_algebraMap_eq (fun c => ((PadicSections.V.CPBase_lift hx).commutes c).symm)
  have : FiniteDimensional (RatFunc k) F :=
    PadicSections.V.CPBase_findim hF (PadicSections.V.CPBase_lift_X hx) halg
  rw [PadicSections.V.lSp_eq_span_riemannRochSpace, PadicSections.V.lSp_eq_span_riemannRochSpace]
  exact AbsoluteGrothendieck.ClassGroupPTorsion.C.riemannRochDim_add_single_le D P

end K
end PadicSections
