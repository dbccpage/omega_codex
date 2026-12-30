import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement

namespace AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {h : ℕ}

def expConvergenceSubgroup (b : (Fin h → ℤ_[p]) → CC) (hb : ∀ x y, b (x + y) = b x + b y) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    AddSubgroup (Fin h → ℤ_[p]) where
  carrier := {a | ρ * ‖b a‖ < expConvergenceRadius p}
  zero_mem' := by
    have h0 : b 0 = 0 := by have := hb 0 0; simp at this; exact this
    show ρ * ‖b 0‖ < expConvergenceRadius p
    rw [h0, norm_zero, mul_zero]; exact padicExpRadius_pos
  add_mem' := by
    intro x y hx hy
    show ρ * ‖b (x + y)‖ < expConvergenceRadius p
    rw [hb]
    calc ρ * ‖b x + b y‖ ≤ ρ * max ‖b x‖ ‖b y‖ :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hρ
      _ = max (ρ * ‖b x‖) (ρ * ‖b y‖) := mul_max_of_nonneg _ _ hρ
      _ < expConvergenceRadius p := max_lt hx hy
  neg_mem' := by
    intro x hx
    have h0 : b 0 = 0 := by have := hb 0 0; simp at this; exact this
    have hn : b (-x) = -b x := by
      have := hb x (-x); rw [add_neg_cancel, h0] at this; linear_combination -this
    show ρ * ‖b (-x)‖ < expConvergenceRadius p
    rw [hn, norm_neg]; exact hx

theorem mem_expConvergenceSubgroup (b : (Fin h → ℤ_[p]) → CC) (hb : ∀ x y, b (x + y) = b x + b y) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (a : Fin h → ℤ_[p]) : a ∈ expConvergenceSubgroup b hb ρ hρ ↔ ρ * ‖b a‖ < expConvergenceRadius p := Iff.rfl

theorem additive_form_map_sub (b : (Fin h → ℤ_[p]) → CC) (hb : ∀ x y, b (x + y) = b x + b y) (x y : Fin h → ℤ_[p]) :
    b (x - y) = b x - b y := by
  have := hb (x - y) y; rw [sub_add_cancel] at this; linear_combination -this

theorem finite_quotient_of_finset_representatives (T : AddSubgroup (Fin h → ℤ_[p])) (Ξ : Finset (Fin h → ℤ_[p]))
    (hΞ : ∀ a, ∃ ξ ∈ Ξ, a - ξ ∈ T) : Finite ((Fin h → ℤ_[p]) ⧸ T) := by
  have : Finite Ξ := inferInstance
  refine Finite.of_surjective (fun ξ : Ξ => (QuotientAddGroup.mk (ξ : Fin h → ℤ_[p]) : (Fin h → ℤ_[p]) ⧸ T)) ?_
  intro c
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨ξ, hξ, hT⟩ := hΞ a
  exact ⟨⟨ξ, hξ⟩, (QuotientAddGroup.eq_iff_sub_mem.mpr hT).symm⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
