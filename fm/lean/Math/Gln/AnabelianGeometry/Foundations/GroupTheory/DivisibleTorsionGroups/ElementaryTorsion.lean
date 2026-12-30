import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.TorsionSystem

noncomputable section

namespace PadicSections
namespace G

theorem exists_addEquiv_pi_zmod_of_prime_nsmul_eq_zero (l : ℕ) [hp : Fact l.Prime] (T : Type) [AddCommGroup T]
    (hT : ∀ x : T, l • x = 0) [Finite T] :
    ∃ r : ℕ, Nat.card T = l ^ r ∧ Nonempty (T ≃+ (Fin r → ZMod l)) := by
  have : NeZero l := ⟨hp.out.ne_zero⟩
  have : Fact (1 < l) := ⟨hp.out.one_lt⟩
  letI inst : Module (ZMod l) T := AddCommMonoid.zmodModule hT
  have hfi : Module.Finite (ZMod l) T := Module.Finite.of_finite
  have hfr : Module.Free (ZMod l) T := Module.Free.of_divisionRing (ZMod l) T
  have hsr : StrongRankCondition (ZMod l) := inferInstance
  letI : Fintype T := Fintype.ofFinite _
  let b := @Module.finBasis (ZMod l) T _ _ inst hfr hsr hfi
  refine ⟨Module.finrank (ZMod l) T, ?_, ⟨b.equivFun.toAddEquiv⟩⟩
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod l), ZMod.card]

theorem torsion_card_eq_pow_and_equiv_zmod_pi (l : ℕ) [Fact l.Prime] (J : Type) [AddCommGroup J]
    (hfin : {x : J | l • x = 0}.Finite) :
    ∃ r : ℕ, Nat.card (NsmulTorsion J l) = l ^ r ∧ Nonempty (NsmulTorsion J l ≃+ (Fin r → ZMod l)) := by
  have hT : ∀ x : NsmulTorsion J l, l • x = 0 := fun x =>
    Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact x.2)
  have : Finite (NsmulTorsion J l) := hfin.to_subtype
  exact exists_addEquiv_pi_zmod_of_prime_nsmul_eq_zero l (NsmulTorsion J l) hT

end G
end PadicSections
