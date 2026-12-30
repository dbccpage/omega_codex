import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

theorem exists_pos_le_norm_sub_lattice_image {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (z : Cp)
    (hz : ∀ b ∈ S.lat 0, z ≠ S.be b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ S.lat 0, δ ≤ ‖z - S.be b‖ := by
  obtain ⟨b0, hb0, hmin⟩ := (AbsoluteGrothendieck.PadicPeriodAnalysis.R.isCompact_lat₂ S 0).exists_isMinOn
    ⟨0, (S.lat 0).zero_mem⟩
    ((continuous_const.sub (AbsoluteGrothendieck.PadicPeriodAnalysis.R.continuous_be S)).norm.continuousOn (s := (S.lat 0 : Set _)))
  exact ⟨‖z - S.be b0‖, norm_pos_iff.2 (sub_ne_zero.2 (hz b0 hb0)), fun b hb => hmin hb⟩

end AbsoluteGrothendieck.UniformSenBounds.Core
