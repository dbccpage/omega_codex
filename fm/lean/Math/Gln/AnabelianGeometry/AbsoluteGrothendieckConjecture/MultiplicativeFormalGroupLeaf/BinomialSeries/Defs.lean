import Mathlib

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [CommRing Cp]

def padicBinomialSeries₂ (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) : MvPowerSeries (Fin 1) Cp :=
  fun I => ι (Ring.choose a (I 0))

theorem coeff_padicBinomialSeries (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) (I : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff I (padicBinomialSeries₂ ι a) = ι (Ring.choose a (I 0)) := rfl

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄
