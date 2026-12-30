import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PrincipalStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pullback
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pushforward
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.FiniteDegree
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PushforwardPullback
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PullbackExistence
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem isDivOf_pow_nsmul₆ {k E : Type} [Field k] [Field E] [Algebra k E] {f : E} {D : B.HDiv k E}
    (hD : B.IsDivOf k E f D) (n : ℕ) : B.IsDivOf k E (f ^ n) (n • D) := by
  intro V t ht
  rw [map_pow, hD V t ht, Finsupp.smul_apply, ← zpow_natCast, ← zpow_mul, nsmul_eq_mul, mul_comm]

theorem inseparablePushforwardPrincipal_holds : PurelyInseparablePushforwardPrincipal := by
  intro k F E _ _ _ _ _ hk hF hE a hpi D' D hD' hPh
  haveI := hk
  letI : Algebra F E := a.toRingHom.toAlgebra
  haveI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  haveI : FiniteDimensional F E := finiteDimensional_of_funField_algHom hF hE a
  obtain ⟨f, hf0, hfD⟩ := hD'
  have hint : IsIntegral F f := Algebra.IsIntegral.isIntegral f
  obtain ⟨c, hc⟩ := minpoly.degree_dvd hint
  rw [IsPurelyInseparable.minpoly_natDegree_eq] at hc
  set g : F := (IsPurelyInseparable.elemReduct F f) ^ c with hgdef
  have hag : a g = f ^ Module.finrank F E := by
    change algebraMap F E g = _
    rw [hgdef, map_pow, IsPurelyInseparable.algebraMap_elemReduct_eq, ← pow_mul, hc]
  have hg0 : g ≠ 0 := by
    intro h
    apply pow_ne_zero (Module.finrank F E) hf0
    rw [← hag, h, map_zero]
  obtain ⟨-, -, hdivF, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hunifE, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k E hE
  obtain ⟨DG, hDG⟩ := hdivF g hg0
  obtain ⟨D1, hD1⟩ := ZarhinThetaJacobians.exists_divisor_pullback k F E hF hE a DG
  have h1 : B.IsDivOf k E (a g) D1 := divisorPullbackOfPrincipal_holds k F E hk hF hE a g DG D1 hg0 hDG hD1
  have h2 : D1 = Module.finrank F E • D' := by
    refine isDivOf_unique_of_isUnif hunifE h1 ?_
    rw [hag]
    exact isDivOf_pow_nsmul₆ hfD _
  have hPh' : ZarhinThetaJacobians.IsDivisorPushforward a D1 (Module.finrank F E • D) := by
    rw [h2, eq_mapDomain_of_pushforward hF hE a D' D hPh, ← Finsupp.mapDomain_smul]
    exact pushforward_mapDomain hF hE a _
  have h3 := pushforwardPullbackDegree_holds k F E hk hF hE a DG D1 _ hD1 hPh'
  have h4 : D = DG := smul_right_injective (B.HDiv k F) Module.finrank_pos.ne' h3
  exact ⟨g, hg0, h4 ▸ hDG⟩

end PadicSections.G.Mv
