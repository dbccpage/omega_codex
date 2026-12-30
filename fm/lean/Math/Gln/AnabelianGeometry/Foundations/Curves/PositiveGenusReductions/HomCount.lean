import Mathlib

namespace PadicSections
namespace G

theorem grdOne2R4HeartHom_lin {l : ℕ} [Fact l.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod l) V]
    [Finite V] : Nat.card (V →ₗ[ZMod l] ZMod l) = Nat.card V := by
  haveI : Module.Finite (ZMod l) V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod l) (V := V →ₗ[ZMod l] ZMod l),
    Module.natCard_eq_pow_finrank (K := ZMod l) (V := V), Module.finrank_linearMap,
    Module.finrank_self, mul_one]

theorem grdOne2R4HeartHom_card {l m : ℕ} (hl : l.Prime) (G : Type*) [CommGroup G] [Finite G]
    (hexp : ∀ g : G, g ^ l = 1) (hcard : Nat.card G = l ^ m) :
    Nat.card (G →* Multiplicative (ZMod l)) = l ^ m := by
  haveI : Fact l.Prime := ⟨hl⟩
  letI : Module (ZMod l) (Additive G) :=
    AddCommGroup.zmodModule (fun x : Additive G => by
      show Additive.ofMul ((Additive.toMul x) ^ l) = 0
      rw [hexp]; rfl)
  haveI : Finite (Additive G) := inferInstanceAs (Finite G)
  have e1 : (G →* Multiplicative (ZMod l)) ≃ (Additive G →+ ZMod l) :=
    AddMonoidHom.toMultiplicativeRight.symm
  have e2 : (Additive G →+ ZMod l) ≃ (Additive G →ₗ[ZMod l] ZMod l) :=
    ⟨fun f => f.toZModLinearMap l, fun f => f.toAddMonoidHom, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr (e1.trans e2), grdOne2R4HeartHom_lin]
  exact hcard

end G
end PadicSections
