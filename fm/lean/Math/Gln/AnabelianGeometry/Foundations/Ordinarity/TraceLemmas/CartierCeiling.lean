import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem cartier_maps_to_divisorCeil (q : ℕ) : CartierMapsCeilDiv.{u} q := by
  intro k F _ _ _ _ _ hq _ hF g _ _ _ _ hC C hCa E ω hω
  apply hC.1 k F hq hF C hCa (DivisorCeilDiv q E)
  refine Submodule.span_mono ?_ hω
  intro η hη V t ht
  obtain ⟨h, rfl, hh⟩ := hη V t ht
  refine ⟨h, rfl, hh.trans ?_⟩
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  apply zpow_le_zpow_right_of_le_one₀ h0 ht.1.le
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h1 := Int.ediv_mul_le (-(E V)) hq0
  have e : ((q : ℤ) • DivisorCeilDiv q E) V = (q : ℤ) * -((-(E V)) / (q : ℤ)) := by
    simp [DivisorCeilDiv, Finsupp.smul_apply]
  rw [e]
  linarith

end O
end PadicSections
