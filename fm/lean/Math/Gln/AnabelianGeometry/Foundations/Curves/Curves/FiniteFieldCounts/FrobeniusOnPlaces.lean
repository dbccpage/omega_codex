import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.FixedPlacesFinite
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.PlacesFixedByPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosFinite
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B

theorem frobenius_exists_pow_prime_pow_eq_self_of_algebraic (p : ℕ) (k : Type) [Field k] [CharP k p] (hp : p.Prime)
    (hk : PadicSections.V.IsAlgebraicOverFiniteField k) : ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (p ^ n) = x := by
  intro x
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have hx : IsIntegral (ZMod p) x := IsIntegral.tower_top (A := ZMod p) (hk x)
  let L := IntermediateField.adjoin (ZMod p) {x}
  have : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hx
  have : Finite L := Module.finite_of_finite (ZMod p)
  let _ : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = p ^ Module.finrank (ZMod p) L := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card]
  have hpos : 0 < Module.finrank (ZMod p) L := Module.finrank_pos
  refine ⟨Module.finrank (ZMod p) L, hpos, ?_⟩
  have h1 : (⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩ : L) ^ Fintype.card L =
      ⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩ := FiniteField.pow_card _
  rw [hcard] at h1
  exact congrArg Subtype.val h1

theorem coe_placePermOfAut {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) :
    ⇑(PlacePermOfAut s) = HPlace.push s := rfl

theorem placePermOfAut_pow_apply₂ {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (n : ℕ)
    (V : HPlace k F) : (PlacePermOfAut s ^ n) V = HPlace.push (PadicSections.O.ConstantPreservingAutPowers.pow s n) V := by
  rw [Equiv.Perm.coe_pow, coe_placePermOfAut, PadicSections.O.place_push_pow_eq_iterate₅]

theorem equivMapDomain_placePermOfAut {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (E : HDiv k F) : Finsupp.equivMapDomain (PlacePermOfAut s) E = HDiv.push s E := by
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  rfl

theorem divisor_push_inv_push₃ {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (E : HDiv k F) : HDiv.push s.inv (HDiv.push s E) = E := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  have : (HPlace.push s.inv ∘ HPlace.push s) = id := funext fun V => HPlace.inv_push s V
  rw [this, Finsupp.mapDomain_id]

theorem modelPlacePermProperties_holds : PadicSections.K.ModelPlacePermProperties := by
  intro p k F _ _ _ _ hp hc hk hF m
  have hfr := frobenius_exists_pow_prime_pow_eq_self_of_algebraic p k hp hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E hE
    have h0 := PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed k F hF E hE
    have h1 := PadicSections.V.CPDeg1_main k F hF
    unfold HDiv.deg at h0
    simp only [h1, Nat.cast_one, mul_one] at h0
    exact h0
  · intro E
    rw [equivMapDomain_placePermOfAut]
    refine ⟨fun h => push_mem_Prin m.pi h, fun h => ?_⟩
    have := push_mem_Prin m.pi.inv h
    rwa [divisor_push_inv_push₃] at this
  · intro n hn
    have := PadicSections.O.frobeniusFixedPlacesFinite_of_curveFacts p PadicSections.V.CBaseT_base k F hp hfr hF m n hn
    simpa only [placePermOfAut_pow_apply₂] using this
  · intro V
    obtain ⟨n, hn, hV⟩ := PadicSections.O.placeFixedByFrobeniusPow_of_zerosFinite p PadicSections.O.nonzeroFunctionZerosFinite_holds k F hp hfr hF m.s m.pi
      m.s_pos m.const m.gen V
    exact ⟨n, hn, by rw [placePermOfAut_pow_apply₂]; exact hV⟩

end K
end PadicSections
