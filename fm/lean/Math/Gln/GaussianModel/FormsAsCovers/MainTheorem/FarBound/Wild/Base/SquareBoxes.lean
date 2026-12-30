import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.SubquotientCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SimpleWordCriterion

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter

variable {K Φ P : Type} [OpField K] [OpField Φ] [Consts K Φ] {S : Surface K Φ P} {r : ℕ} {D₀ : S.Excess}

theorem Reference.tendsto_squared (ρ : Reference S r D₀) : Tendsto ρ.lat atTop (ρ.cross.squared _ r D₀ ρ.rows.u) :=
  Cross.tendsto_squared fun n => (eventually_ge_atTop n).mono fun a l => ⟨(ρ.scaled a).rows, 0, a + 1, a + 1, l.step, (ρ.area_eq a).le,
    zero_mem _, le_rfl, Gauge.eq_zero _ (Cross.Thin.hi_lat _).le, Gauge.eq_zero _ le_rfl⟩

end FormsAsCovers.Summit.Far.Boxes
