import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces

noncomputable section

namespace PadicSections
namespace K

theorem dlogDiscDivision_norm_le_iff {q : ℕ} [Fact q.Prime] (x y : ℂ_[q]) :
    ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y := by
  rw [PadicComplex.norm_eq_norm, PadicComplex.norm_eq_norm, Valuation.norm_def,
    Valuation.norm_def, NNReal.coe_le_coe, (Valuation.RankOne.strictMono _).le_iff_le,
    Valuation.restrict_le_iff]

theorem dlogDiscDivision_mem_iff {q : ℕ} [Fact q.Prime] (x : ℂ_[q]) :
    x ∈ PadicComplexInt q ↔ ‖x‖ ≤ 1 := by
  rw [← norm_one (α := ℂ_[q]), dlogDiscDivision_norm_le_iff, map_one]
  rfl

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]}

theorem dlogDiscDivision_norm_le_one (a : (PadicComplexInt q).comap io) : ‖io (a : E)‖ ≤ 1 :=
  (dlogDiscDivision_mem_iff _).1 a.2

theorem dlogDiscDivision_q_ne : (q : ℂ_[q]) ≠ 0 := by
  exact_mod_cast (Fact.out : q.Prime).ne_zero

theorem dlogDiscDivision_div (a : (PadicComplexInt q).comap io) (ha : ‖io (a : E)‖ ≤ ‖(q : ℂ_[q])‖) :
    ∃ a' : (PadicComplexInt q).comap io, a = (q : (PadicComplexInt q).comap io) * a' := by
  have hq : (q : E) ≠ 0 := by
    intro h
    apply (dlogDiscDivision_q_ne (q := q))
    have := congrArg io h
    simpa using this
  have hmem : (a : E) / (q : E) ∈ (PadicComplexInt q).comap io := by
    show io ((a : E) / (q : E)) ∈ PadicComplexInt q
    rw [dlogDiscDivision_mem_iff, map_div₀, map_natCast, norm_div]
    rw [div_le_one (norm_pos_iff.2 dlogDiscDivision_q_ne)]
    exact ha
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have hc : (((q : (PadicComplexInt q).comap io)) : E) = (q : E) :=
    map_natCast ((PadicComplexInt q).comap io).subtype q
  show (a : E) = (((q : (PadicComplexInt q).comap io)) : E) * ((a : E) / (q : E))
  rw [hc]
  field_simp

end K
end PadicSections
