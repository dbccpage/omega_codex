import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.ArtinRingStatements
import Gln.AnabelianGeometry.Foundations.Algebra.ReducedMonomials.Nilpotent

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem hFin_holds : ArtinRingConclusion := by
  intro hN k _ p g hp P I hI σ hσ cc hcc hfr hmc
  set mk := Ideal.Quotient.mk I with hmk
  have hbot : (VariablesIdeal₂ k g ^ (p ^ g + 1)).map mk = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact hI
  have hnil : ∀ i, IsNilpotent (cc i) := by
    intro i
    refine ⟨p ^ g + 1, ?_⟩
    have h1 : cc i ^ (p ^ g + 1) ∈ ((VariablesIdeal₂ k g).map mk) ^ (p ^ g + 1) :=
      Ideal.pow_mem_pow (hcc i) _
    rw [← Ideal.map_pow, hbot] at h1
    simpa using h1
  have hspan : Ideal.span (Set.range cc) ^ (p ^ g) = ⊥ :=
    hN k _ p g cc hp hnil hfr
  have hle : (VariablesIdeal₂ k g).map mk ≤ Ideal.span (Set.range cc) := by
    unfold VariablesIdeal₂
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have h0 := hσ (j, ⟨0, by omega⟩)
    have hE : (CoordinateSeriesVector (j, (⟨0, by omega⟩ : Fin p)) : MvPowerSeries (Fin g) k) = MvPowerSeries.X j := by
      simp [CoordinateSeriesVector]
    rw [hE, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at h0
    show mk (MvPowerSeries.X j) ∈ Ideal.span (Set.range cc)
    rw [h0, map_sum]
    refine Ideal.sum_mem _ fun r _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (hmc r)
  have h2 : (VariablesIdeal₂ k g ^ (p ^ g)).map mk = ⊥ := by
    rw [Ideal.map_pow, eq_bot_iff, ← hspan]
    exact Ideal.pow_right_mono hle _
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h2
  exact h2

end G
end PadicSections

end
