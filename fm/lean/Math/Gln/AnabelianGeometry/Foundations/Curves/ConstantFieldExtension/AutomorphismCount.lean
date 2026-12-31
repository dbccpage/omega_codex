import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SubfieldCardinality

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem card_le_of_ringHom_fixing_subfield {F : Type*} [Field F] [Finite F] (p j k : ℕ) [ExpChar F p]
    (hk : 1 ≤ k) (hQ : 2 ≤ p ^ j) (hc : Nat.card F = (p ^ j) ^ k) (S : Type*) [Finite S]
    (r : S → (F →+* F)) (hr : Function.Injective r)
    (hfix : ∀ s a, a ^ (p ^ j) = a → r s a = a) : Nat.card S ≤ k := by
  haveI := Fintype.ofFinite F
  let E : Subfield F := (iterateFrobenius F p j).eqLocusField (RingHom.id F)
  have hmem : ∀ a : F, a ∈ E ↔ a ^ (p ^ j) = a := fun a => by
    change iterateFrobenius F p j a = a ↔ _
    rw [iterateFrobenius_def]
  have hE : p ^ j ≤ Nat.card E := by
    have h := le_card_pow_eq_self_of_card_eq_pow (F := F) (p ^ j) k hQ hk hc
    have he : {a : F // a ^ (p ^ j) = a} ≃ E :=
      (Equiv.subtypeEquivRight fun a => (hmem a).symm)
    rwa [Nat.card_congr he] at h
  haveI : Fintype E := Fintype.ofFinite E
  have hpow := Module.card_eq_pow_finrank (K := E) (V := F)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc] at hpow
  have hr0 : Module.finrank E F ≤ k := by
    have h2 : (p ^ j) ^ Module.finrank E F ≤ (p ^ j) ^ k := by
      rw [hpow]; exact Nat.pow_le_pow_left hE _
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h2
  let φ : S → (F →ₐ[E] F) := fun s =>
    { r s with commutes' := fun e => hfix s e ((hmem e).1 e.2) }
  have hφ : Function.Injective φ := by
    intro s t h
    apply hr
    ext a
    exact congrArg (fun f : F →ₐ[E] F => f a) h
  haveI : FiniteDimensional E F := Module.Finite.of_finite
  calc Nat.card S ≤ Nat.card (F →ₐ[E] F) := Nat.card_le_card_of_injective φ hφ
    _ = Fintype.card (F →ₐ[E] F) := Nat.card_eq_fintype_card
    _ ≤ Module.finrank E F := AlgHom.card_le
    _ ≤ k := hr0

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
