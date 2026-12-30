import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.FreeTorsionModule.FreeByCardinality

namespace PadicSections
namespace G

theorem subgroup_nonempty_addEquiv_pi_zmod {G : Type} [AddCommGroup G] (H H1 : AddSubgroup G) (l c d : ℕ)
    (hl : l.Prime) (hc : 1 ≤ c) (hH : ∀ x, x ∈ H ↔ (l ^ c) • x = 0) (hH1 : ∀ x, x ∈ H1 ↔ l • x = 0)
    (hfin : Finite H) (hcard : Nat.card H = (l ^ c) ^ d) (hcard1 : Nat.card H1 = l ^ d) :
    Nonempty (H ≃+ (Fin d → ZMod (l ^ c))) := by
  have hk : ∀ x : H, (l ^ c) • x = 0 := fun x =>
    Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact (hH _).mp x.2)
  have hup : ∀ y : G, l • y = 0 → (l ^ c) • y = 0 := by
    intro y hy
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    rw [pow_succ, mul_nsmul', hy, nsmul_zero]
  let eq1 : {x : H // l • x = 0} ≃ H1 :=
    { toFun := fun x => ⟨x.1.1, (hH1 _).mpr (by
        have := congrArg Subtype.val x.2
        rwa [AddSubgroup.coe_nsmul] at this)⟩
      invFun := fun y => ⟨⟨y.1, (hH _).mpr (hup y.1 ((hH1 _).mp y.2))⟩,
        Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact (hH1 _).mp y.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine nonempty_addEquiv_pi_zmod_of_card H l c d hl hk ?_ ?_
  · rw [hcard, ← pow_mul]
  · rw [Nat.card_congr eq1, hcard1]

end G
end PadicSections
