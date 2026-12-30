import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.Flatness

namespace MumfordTateTateForms.LG.Sd
open K
theorem kedlaya_frobenius_of_rational_of_isogeny (H : ∀ (p : ℕ) [Fact p.Prime] (y x : ℂ_[p]), p ≠ 2 → Gd y → ‖x - y‖ < 1 → ShiftMatrix₂ y x = TransportMatrix₃ y x) (r : Rat CubicTransportElement) (i : Isog CubicTransportElement) : KedlayaProposition :=
  ⟨CubicTransportElement, frobenius_flat₂ H, r, i⟩
end MumfordTateTateForms.LG.Sd
