import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.IteratedDerivatives

noncomputable section
namespace MumfordTateTateForms.LG

structure ScaledAbsoluteValue (F : Type) [Field F] : Type 1 where
  Γ : Type
  [ord : LinearOrderedCommGroupWithZero Γ]
  w : F →*₀ Γ
  W : Γ
  one_le : 1 ≤ W
  add : ∀ a b, w (a + b) ≤ W * max (w a) (w b)
attribute [instance] ScaledAbsoluteValue.ord
def ScaledAbsoluteValue.Bd {F : Type} [Field F] (γ : ScaledAbsoluteValue F) (s : ℕ) (x : F) : Prop := γ.w x ≤ γ.W ^ s
def Resp {S F : Type} [CommRing S] [Field F] (Z : ℕ → S → Prop) (φ : S →+* F) (γ : ScaledAbsoluteValue F) : Prop := ∀ s f, Z s f → γ.Bd s (φ f)
def ScaledAbsoluteValue.Val {F ι : Type} [Field F] {n g : ℕ} (γ : ScaledAbsoluteValue F) (s : ℕ) (Z : Tab n ι g F) : Prop :=
  ∀ m, (∀ i, γ.Bd s (Z m i 0)) ∧ ∃ i, Z m i 0 ≠ 0 ∧ γ.Bd s (Z m i 0)⁻¹

end MumfordTateTateForms.LG
