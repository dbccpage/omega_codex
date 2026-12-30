import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerCharacters.Inertia

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_isPrimitiveRoot_of_dvd_card_sub_one {ka : Type} [Field ka] [Finite ka] {n : ℕ} (hn : 0 < n)
    (hdvd : n ∣ Nat.card ka - 1) : ∃ z : ka, IsPrimitiveRoot z n := by
  haveI := Fintype.ofFinite ka
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kaˣ)
  have hord : orderOf g = Nat.card ka - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hprim : IsPrimitiveRoot (g : ka) (Nat.card ka - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hord]
    exact IsPrimitiveRoot.orderOf g
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : 1 < Nat.card ka := Finite.one_lt_card
    omega
  have := hprim.pow_of_dvd hm0 (Dvd.intro_left n hm.symm)
  rw [hm, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)] at this
  exact ⟨_, this⟩

theorem exists_injective_rootsOfUnity_hom {R Q : Type} [CommRing R] [IsDomain R] [CommRing Q] [IsDomain Q] {n : ℕ}
    [NeZero n] {z : R} (hz : IsPrimitiveRoot z n) {z' : Q} (hz' : IsPrimitiveRoot z' n) :
    ∃ ι : rootsOfUnity n R →* Qˣ, Function.Injective ι := by
  have hc : Nat.card (rootsOfUnity n R) = Nat.card (rootsOfUnity n Q) := by
    rw [hz.card_rootsOfUnity, hz'.card_rootsOfUnity]
  let e := mulEquivOfCyclicCardEq hc
  refine ⟨(rootsOfUnity n Q).subtype.comp e.toMonoidHom, ?_⟩
  exact (Subgroup.subtype_injective _).comp e.injective

end FunctionFieldLFunctionRoots
end G
end PadicSections
