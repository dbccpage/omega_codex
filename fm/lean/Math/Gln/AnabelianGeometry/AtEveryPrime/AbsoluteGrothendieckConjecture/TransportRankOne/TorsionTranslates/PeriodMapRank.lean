import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank.RankOneForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank.RankAtLeastTwo

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem periodMapRank_reduction_atEveryPrime : R1_Of_atEveryPrime p := by
  intro hEx hH hC hE _ hEta hD hZ X M z hf hl x hx
  obtain ⟨ρ, y, hρ, hy, h⟩ := blockMatrix_eq_rank_one_form_atEveryPrime hEx hH hC hE hEta hD hZ z hf hl x hx
  exact ⟨exists_eta_eq_rankOne_form_atEveryPrime hEx hC z x hx ρ y hρ hy h, exists_linearIndependent_periods₃_atEveryPrime hH hC z hl x hx⟩

end AbsoluteGrothendieck.TransportRankOne.Res
