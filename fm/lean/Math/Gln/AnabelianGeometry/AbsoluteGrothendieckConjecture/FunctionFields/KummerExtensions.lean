import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.Main

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem card_unramified_characters_le_pow₃ (n : ℕ) (d : Fin (n + 1) → Option (Qb p)) (hd : Function.Injective d)
    (S : Finset (RatFuncAbsGaloisGroup p →* Multiplicative (ZMod p)))
    (hS : ∀ χ ∈ S, IsOpen (χ.ker : Set (RatFuncAbsGaloisGroup p)) ∧
      ∀ a ∉ Set.range d, ∀ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O a → ∀ δ : RatFuncAbsGaloisGroup p, Ine p O δ → χ δ = 1) :
    S.card ≤ p ^ n :=
  card_unramified_characters_le_pow₂ p n d hd S hS
end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
