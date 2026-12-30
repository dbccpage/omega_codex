import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerCharacterReduction

noncomputable section

namespace PadicSections
namespace G

theorem pow_pow_sub_one_eq_self_of_pow_prime_eq_one (p r : ℕ) [Fact p.Prime] (hr : r.Prime) (hrp : r ≠ p) {Y : Type} [Field Y]
    (z : Y) (hz : z ^ r = 1) : z ^ (p ^ (r - 1)) = z := by
  have : Fact r.Prime := ⟨hr⟩
  have hp0 : (p : ZMod r) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff p r).mp h
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr (Fact.out : p.Prime)).mp this)
  have hpr : (p : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp0
  have hm : p ^ (r - 1) % r = 1 := by
    have h1 : ((p ^ (r - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
      rw [Nat.cast_pow, hpr, Nat.cast_one]
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp h1, Nat.mod_eq_of_lt hr.one_lt]
  conv_lhs => rw [← Nat.div_add_mod (p ^ (r - 1)) r, hm, pow_add, pow_mul, hz, one_pow, one_mul, pow_one]

theorem kummerCharacterIsCharacter_holds : KummerCharacterIsCharacter := by
  intro p l _ hl hpl F K' _ _ _ _ _ hK th a hin r hr hrp u hu hfix
  have hmu : ∀ g, IsTrivialOnConstants p g → ∀ z : HE.Cl (RatFunc (ZMod p)), z ^ r = 1 → th g z = z := by
    intro g hg z hz
    refine (hin.ker g).mpr hg z ⟨r - 1, by have := hr.two_le; omega, ?_⟩
    exact pow_pow_sub_one_eq_self_of_pow_prime_eq_one p r hr hrp z hz
  have hchi : ∀ h, IsTrivialOnConstants p h → (th h u / u) ^ r = 1 := by
    intro h hh
    rw [div_pow, ← map_pow, hfix h hh, div_self (pow_ne_zero _ hu)]
  refine ⟨?_, ?_, fun g hg => hchi g hg⟩
  · intro g h hg hh
    show th (g * h) u / u = th g u / u * (th h u / u)
    have e : th (g * h) u = th g (th h u) := by rw [map_mul]; rfl
    have hth : th h u = (th h u / u) * u := by field_simp
    have e2 : th g (th h u) = (th h u / u) * th g u := by
      conv_lhs => rw [hth]
      rw [map_mul, hmu g hg _ (hchi h hh)]
    rw [e, e2]
    field_simp
  · let E := IntermediateField.adjoin (RatFunc (ZMod p)) ({u} : Set (HE.Cl (RatFunc (ZMod p))))
    have hfd : FiniteDimensional (RatFunc (ZMod p)) E :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral u)
    refine ⟨E.fixingSubgroup.comap th, ?_, ?_⟩
    · exact hin.cont.isOpen_preimage _ (IntermediateField.fixingSubgroup_isOpen E)
    · intro g hg
      have h1 : th g u = u :=
        (IntermediateField.mem_fixingSubgroup_iff E (th g)).mp hg u
          (IntermediateField.mem_adjoin_simple_self _ u)
      show th g u / u = 1
      rw [h1, div_self hu]

end G
end PadicSections
