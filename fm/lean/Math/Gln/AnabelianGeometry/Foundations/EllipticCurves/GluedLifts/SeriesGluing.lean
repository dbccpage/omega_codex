import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
namespace CoefficientGluing₂
section S
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

def gluedSeries (g : Fin (r + 1) → K) : K := L.of fun j n => L.co (g j) j n

theorem norm_coeff_le_norm (x : K) (j : Fin (r + 1)) (i : ℤ) : ‖L.co x j i‖ ≤ ‖x‖ :=
  (L.nr x ‖x‖ (norm_nonneg _)).1 le_rfl j i

theorem eq_of_laurent_coeff_eq₂ {x y : K} (h : L.co x = L.co y) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 fun j i => by
    rw [map_sub, h, sub_self]; simp
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

theorem coeff_gluedSeries (g : Fin (r + 1) → K) (j : Fin (r + 1)) : L.co (gluedSeries L g) j = L.co (g j) j := by
  have hex : ∃ x, L.co x = fun j n => L.co (g j) j n := by
    refine (L.rg _).2 ⟨⟨∑ j, ‖g j‖, fun j i => (norm_coeff_le_norm L (g j) j i).trans
      (Finset.single_le_sum (f := fun j => ‖g j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))⟩, fun j => ?_⟩
    exact ((L.rg _).1 ⟨g j, rfl⟩).2 j
  have := epsilon_spec hex
  unfold gluedSeries Lr.of
  rw [this]

theorem gluedSeries_const (x : K) : gluedSeries L (fun _ => x) = x :=
  eq_of_laurent_coeff_eq₂ L (funext fun j => by rw [coeff_gluedSeries])

theorem gluedSeries_add (g h : Fin (r + 1) → K) : gluedSeries L (g + h) = gluedSeries L g + gluedSeries L h :=
  eq_of_laurent_coeff_eq₂ L (funext fun j => by simp only [map_add, Pi.add_apply, coeff_gluedSeries])

theorem gluedSeries_sub (g h : Fin (r + 1) → K) : gluedSeries L (g - h) = gluedSeries L g - gluedSeries L h :=
  eq_of_laurent_coeff_eq₂ L (funext fun j => by simp only [map_sub, Pi.sub_apply, coeff_gluedSeries])

theorem gluedSeries_mul (g h : Fin (r + 1) → K) : gluedSeries L (g * h) = gluedSeries L g * gluedSeries L h := by
  haveI : T2Space S := inferInstance
  refine eq_of_laurent_coeff_eq₂ L (funext fun j => funext fun n => ?_)
  rw [coeff_gluedSeries]
  have h1 := L.mu (gluedSeries L g) (gluedSeries L h) j n
  have h2 := L.mu (g j) (h j) j n
  simp only [coeff_gluedSeries] at h1
  exact h2.unique h1

theorem norm_gluedSeries_le (g : Fin (r + 1) → K) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ j i, ‖L.co (g j) j i‖ ≤ ρ) : ‖gluedSeries L g‖ ≤ ρ :=
  (L.nr _ ρ hρ).2 fun j i => by rw [coeff_gluedSeries]; exact h j i
end S
end CoefficientGluing₂
end PadicSections.G.LocalCurveModels
