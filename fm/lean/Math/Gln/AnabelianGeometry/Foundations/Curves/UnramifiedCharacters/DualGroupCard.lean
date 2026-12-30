import Mathlib

namespace PadicSections
namespace G

private theorem grdOne2A0Dual_lin (l : ℕ) [Fact l.Prime] (E : Type) [AddCommGroup E]
    [Module (ZMod l) E] [Module.Finite (ZMod l) E] :
    Nat.card E = Nat.card (Module.Dual (ZMod l) E) := by
  classical
  exact Nat.card_congr (Module.Basis.ofVectorSpace (ZMod l) E).toDualEquiv.toEquiv

private theorem grdOne2A0Dual_add (l : ℕ) (hl : l.Prime) (E : Type) [AddCommGroup E] [Finite E]
    (he : ∀ x : E, l • x = 0) : Nat.card (E →+ ZMod l) = Nat.card E := by
  obtain ⟨q, rfl⟩ : ∃ q, l = q + 1 := ⟨l - 1, by have := hl.two_le; omega⟩
  haveI : Fact (q + 1).Prime := ⟨hl⟩
  haveI : NeZero (q + 1) := ⟨hl.ne_zero⟩
  letI : Module (ZMod (q + 1)) E := AddCommGroup.zmodModule he
  haveI : Module.Finite (ZMod (q + 1)) E := Module.Finite.of_finite
  have hd : Nat.card (E →ₗ[ZMod (q + 1)] ZMod (q + 1)) = Nat.card E := (grdOne2A0Dual_lin (q + 1) E).symm
  rw [← hd]
  exact Nat.card_congr
    { toFun := fun f => f.toZModLinearMap (q + 1), invFun := fun g => g.toAddMonoidHom,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

theorem GrdOne2A0Dual_card {Q : Type} [Group Q] [Finite Q] (l : ℕ) (hl : l.Prime)
    (hc : ∀ a b : Q, a * b = b * a) (he : ∀ a : Q, a ^ l = 1) :
    Nat.card (Q →* Multiplicative (ZMod l)) = Nat.card Q := by
  letI : CommGroup Q := { ‹Group Q› with mul_comm := hc }
  haveI : Finite (Additive Q) := inferInstanceAs (Finite Q)
  rw [Nat.card_congr (MonoidHom.toAdditiveLeft (α := Q) (β := ZMod l))]
  rw [grdOne2A0Dual_add l hl (Additive Q) (fun x => by
    change Additive.ofMul ((Additive.toMul x) ^ l) = 0
    rw [he]; rfl)]
  rfl

end G
end PadicSections
