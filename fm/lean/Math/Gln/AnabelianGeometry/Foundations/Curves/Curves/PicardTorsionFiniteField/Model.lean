import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.FiniteFieldClosure
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelsAssembly
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.DescentToFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.PlaceExistence
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.PlacesFixedByPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosFinite

namespace PadicSections
namespace K

theorem exists_pow_prime_pow_eq_self_of_isIntegral₂ (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (hk : ∀ x : k, IsIntegral ℤ x) : ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (p ^ n) = x := by
  intro x
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have hx : IsIntegral (ZMod p) x := IsIntegral.tower_top (A := ZMod p) (hk x)
  let L := IntermediateField.adjoin (ZMod p) {x}
  have : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hx
  have : Finite L := Module.finite_of_finite (ZMod p)
  let _ : Fintype L := Fintype.ofFinite L
  have hc : Fintype.card L = p ^ Module.finrank (ZMod p) L := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card]
  have hpos : 0 < Module.finrank (ZMod p) L := Module.finrank_pos
  refine ⟨Module.finrank (ZMod p) L, hpos, ?_⟩
  have hmem : x ∈ L := IntermediateField.mem_adjoin_simple_self (ZMod p) x
  have h := FiniteField.pow_card (⟨x, hmem⟩ : L)
  rw [hc] at h
  exact congrArg Subtype.val h

theorem existsFiniteFieldModel_holds : PadicSections.K.ExistsFiniteFieldModel := by
  intro k F _ _ _ _ hk hF
  obtain ⟨p, hp, hc⟩ := PadicSections.K.ClTorB_char k hk
  have : Fact p.Prime := ⟨hp⟩
  have hfin := exists_pow_prime_pow_eq_self_of_isIntegral₂ p k hk
  have hMo : PadicSections.O.FiniteFieldModelExists.{0} p := PadicSections.O.exists_finiteFieldModel_of_descent p (PadicSections.O.frobeniusDescent_holds p)
    PadicSections.O.functionFieldHasPlace_holds (PadicSections.O.placeFixedByFrobeniusPow_of_zerosFinite p PadicSections.O.nonzeroFunctionZerosFinite_holds)
  exact ⟨p, hp, hc, hMo k F hp hfin hF⟩

end K
end PadicSections
