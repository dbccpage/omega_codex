import Mathlib

namespace PadicSections
namespace G

theorem cgA2OffCyc_char {Q : Type} [Group Q] (l : ℕ) (hl : l.Prime) (q : Q)
    (hq : ∀ x : Q, x ∈ Subgroup.zpowers q) (hdvd : l ∣ Nat.card Q) :
    ∃ ψ : Q →* Multiplicative (ZMod l), ψ q ≠ 1 := by
  have : Fact l.Prime := ⟨hl⟩
  have hc : IsCyclic Q := ⟨⟨q, hq⟩⟩
  let e := zmodCyclicMulEquiv hc
  let c : ZMod (Nat.card Q) →+* ZMod l := ZMod.castHom hdvd (ZMod l)
  let ψ : Q →* Multiplicative (ZMod l) :=
    (AddMonoidHom.toMultiplicative c.toAddMonoidHom).comp e.symm.toMonoidHom
  refine ⟨ψ, fun h1 => ?_⟩
  have hall : ∀ x : Q, ψ x = 1 := by
    intro x
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hq x)
    rw [map_zpow, h1, one_zpow]
  obtain ⟨y, hy⟩ := ZMod.ringHom_surjective c (1 : ZMod l)
  have := hall (e (Multiplicative.ofAdd y))
  simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  change Multiplicative.ofAdd (c y) = 1 at this
  rw [hy] at this
  exact one_ne_zero (Multiplicative.ofAdd.injective this)

end G
end PadicSections
