import Gln.AnabelianGeometry.TameKummerData.MarkedActions.ScalarCocycle

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {Ω W0 : Type} [Field Ω] [Field W0] [Algebra W0 Ω]

variable {D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])}

def eqModSecondDerivedSubgroup (D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])) (g g' : NoncommPadicPowerSeries p (Fin 2)) : Prop :=
  ∃ m : D.Pr, isMagnusMetabelianImage D g m ∧ isMagnusMetabelianImage D g' m

end

end TameKummerData
