import Gln.AnabelianGeometry.Foundations.LocalFields.WittCoefficients.ModuleTopology
import Gln.AnabelianGeometry.Foundations.LocalFields.WittCoefficients.DiscreteValuationCriterion
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Defs
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

theorem wittRingAlgebraicStatement_of_general (hR : R1) (hRc : R1c) (hB : GroupAlgebraTraceStatement) : WittRingAlgebraicStatement := by
  intro p _ K _ X hX om hom W0 hW0 Mo _ HH _ _ _ _ _ ia r s Rt Ru G _ _ PP _ ch la pi
    hc1 hc2 hc3 hc4 hsl io hio hioc ρ hρ hlev
  have hX' := hX
  obtain ⟨hfin, hchar, -⟩ := hX'
  haveI := hfin
  haveI := hchar
  obtain ⟨⟨hnu, hloc⟩, -⟩ := hR p X.k om
  have hWk : KummerReductionSourceData.WRing X om (TeichmullerWittSubring X.k om (qq X)) :=
    ⟨le_rfl, fun x => Subring.subset_closure (Set.mem_union_left _ ⟨x, Set.mem_univ _, rfl⟩),
      hnu, hloc⟩
  obtain ⟨hCa, hCq, -, f, b, hb⟩ := hRc p K X hX om hom _ hWk
  obtain ⟨-, -, -, f0, b0, hb0⟩ := hRc p K X hX om hom W0 hW0
  letI iA : Algebra ℤ_[p] (TeichmullerWittSubring X.k om (qq X)) :=
    (PadicIntToSubring (TeichmullerWittSubring X.k om (qq X)) hWk.2.1).toAlgebra
  haveI iW : WRing p (TeichmullerWittSubring X.k om (qq X)) := finite_free_of_padicInt_basis _ hWk.2.1 f b hb
  letI iA0 : Algebra ℤ_[p] W0 := (PadicIntToSubring W0 hW0.2.1).toAlgebra
  haveI iW0 : WRing p W0 := finite_free_of_padicInt_basis W0 hW0.2.1 f0 b0 hb0
  haveI : CharZero (TeichmullerWittSubring X.k om (qq X)) := ⟨fun a c h => by
    have h' := congrArg (fun x : TeichmullerWittSubring X.k om (qq X) => (x : PadicAlgCl p)) h
    simpa using h'⟩
  have hp0 : (p : TeichmullerWittSubring X.k om (qq X)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  haveI : IsAdicComplete (Ideal.span {(p : TeichmullerWittSubring X.k om (qq X))}) (TeichmullerWittSubring X.k om (qq X)) := hCa
  have hH := eq_zero_of_forall_pow_dvd_of_isHausdorff (p : TeichmullerWittSubring X.k om (qq X))
  haveI : IsDiscreteValuationRing (TeichmullerWittSubring X.k om (qq X)) := isDiscreteValuationRing_of_unit_or_dvd _ hp0 hnu hloc hH
  have hirr := irreducible_of_isUnit_or_dvd _ hp0 hnu hloc
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hirr
  haveI : Finite (IsLocalRing.ResidueField (TeichmullerWittSubring X.k om (qq X))) := by
    have := (hCq 1 le_rfl).1
    exact Finite.of_equiv (TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring X.k om (qq X)) (p : TeichmullerWittSubring X.k om (qq X)) 1)
      (Ideal.quotEquivOfEq (R := TeichmullerWittSubring X.k om (qq X))
        (I := Ideal.span {(p : TeichmullerWittSubring X.k om (qq X)) ^ 1})
        (J := IsLocalRing.maximalIdeal (TeichmullerWittSubring X.k om (qq X))) (by rw [pow_one, hmax])).toEquiv
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal (TeichmullerWittSubring X.k om (qq X))) (TeichmullerWittSubring X.k om (qq X)) :=
    hmax ▸ hCa
  exact hB p (TeichmullerWittSubring X.k om (qq X)) W0 (p : TeichmullerWittSubring X.k om (qq X)) hirr Mo HH ia r s Rt Ru G PP ch la pi
    hc1 hc2 hc3 hc4 hsl io hio hioc ρ hρ hlev

end Hzk
end G
end PadicSections
