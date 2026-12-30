import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.NormalisedTrace

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G]

theorem trace_div_conj_eq (M : G →* Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) (s : G →* (EllAdicAlgClosure l)ˣ) (g h : G) :
    Matrix.trace (M (h * g * h⁻¹)) / (s (h * g * h⁻¹) : EllAdicAlgClosure l) =
      Matrix.trace (M g) / (s g : EllAdicAlgClosure l) := by
  have hs : s (h * g * h⁻¹) = s g := by
    rw [map_mul, map_mul, map_inv, mul_comm (s h), mul_assoc, mul_inv_cancel, mul_one]
  have hM : Matrix.trace (M (h * g * h⁻¹)) = Matrix.trace (M g) := by
    rw [map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
      one_mul]
  rw [hs, hM]

theorem norm_traceRatio_mul_sub_le_pow (M : G →* Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) (s : G →* (EllAdicAlgClosure l)ˣ)
    (hB : ∀ g, entriesNormLe 1 (M g)) (hs : ∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2)
    (hdet : ∀ g, (s g : EllAdicAlgClosure l) ^ 2 = Matrix.det (M g)) (k : ℕ) (g n : G)
    (hn : entriesNormLt (‖(l : EllAdicAlgClosure l)‖ ^ (k + 2)) (M n - 1)) :
    ‖Matrix.trace (M (g * n)) / (s (g * n) : EllAdicAlgClosure l) - Matrix.trace (M g) / (s g : EllAdicAlgClosure l)‖ ≤
      ‖(l : EllAdicAlgClosure l)‖ ^ k := by
  set c := ‖(l : EllAdicAlgClosure l)‖ with hcdef
  have hc0 : 0 < c := ellAdicAlgClosure_norm_ell_pos
  have hc1 : c < 1 := ellAdicAlgClosure_norm_ell_lt_one
  have hc2 : c ^ 2 < c := by nlinarith
  have hsn1 : ∀ x, ‖(s x : EllAdicAlgClosure l)‖ = 1 := fun x =>
    ellAdicAlgClosure_norm_eq_one_of_norm_sub_one_lt ((hs x).trans_lt (lt_trans hc2 hc1))
  have hr1 : c ^ (k + 2) ≤ 1 := pow_le_one₀ hc0.le hc1.le
  have hdn : ‖(s n : EllAdicAlgClosure l) ^ 2 - 1‖ < c ^ (k + 2) := by
    rw [hdet n]
    have := norm_det_add_one_sub_one_lt_of_entriesNormLt hr1 hn
    rwa [sub_add_cancel] at this
  have hplus : c ≤ ‖(s n : EllAdicAlgClosure l) + 1‖ := by
    by_contra hlt
    push Not at hlt
    have e : (2 : EllAdicAlgClosure l) = ((s n : EllAdicAlgClosure l) + 1) + -((s n : EllAdicAlgClosure l) - 1) := by ring
    have h2 := ellAdicAlgClosure_norm_ell_le_norm_two (l := l)
    rw [e] at h2
    have := IsUltrametricDist.norm_add_le_max ((s n : EllAdicAlgClosure l) + 1) (-((s n : EllAdicAlgClosure l) - 1))
    rw [norm_neg] at this
    have := h2.trans this
    have := max_lt hlt (lt_of_le_of_lt (hs n) hc2)
    linarith
  have hsm : ‖(s n : EllAdicAlgClosure l) - 1‖ < c ^ (k + 1) := by
    by_contra hge
    push Not at hge
    have e : (s n : EllAdicAlgClosure l) ^ 2 - 1 = ((s n : EllAdicAlgClosure l) - 1) * ((s n : EllAdicAlgClosure l) + 1) := by ring
    rw [e, norm_mul] at hdn
    have := mul_le_mul hge hplus hc0.le (norm_nonneg _)
    rw [← pow_succ] at this
    linarith
  have htn : ‖Matrix.trace (M (g * n)) - Matrix.trace (M g)‖ < c ^ (k + 2) := by
    have e : Matrix.trace (M (g * n)) - Matrix.trace (M g) = Matrix.trace (M g * (M n - 1)) := by
      rw [map_mul, mul_sub, mul_one, Matrix.trace_sub]
    rw [e]
    exact norm_trace_lt_of_entriesNormLt (entriesNormLt_mul_left (hB g) hn)
  have hb : ‖Matrix.trace (M g)‖ ≤ 1 := norm_trace_le_one_of_entriesNormLe (hB g)
  have hu : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  have hv : (s n : EllAdicAlgClosure l) ≠ 0 := (s n).ne_zero
  have e : Matrix.trace (M (g * n)) / (s (g * n) : EllAdicAlgClosure l) - Matrix.trace (M g) / (s g : EllAdicAlgClosure l) =
      ((Matrix.trace (M (g * n)) - Matrix.trace (M g)) +
        Matrix.trace (M g) * -((s n : EllAdicAlgClosure l) - 1)) / ((s g : EllAdicAlgClosure l) * (s n : EllAdicAlgClosure l)) := by
    rw [show (s (g * n) : EllAdicAlgClosure l) = s g * s n by rw [map_mul, Units.val_mul]]
    field_simp
    ring
  rw [e, norm_div, norm_mul, hsn1, hsn1, mul_one, div_one]
  have h3 : ‖Matrix.trace (M g) * -((s n : EllAdicAlgClosure l) - 1)‖ < c ^ (k + 1) := by
    rw [norm_mul, norm_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hb) hsm
  have h4 : c ^ (k + 2) ≤ c ^ k := pow_le_pow_of_le_one hc0.le hc1.le (by omega)
  have h5 : c ^ (k + 1) ≤ c ^ k := pow_le_pow_of_le_one hc0.le hc1.le (by omega)
  exact (ellAdicAlgClosure_norm_add_lt (lt_of_lt_of_le htn h4) (lt_of_lt_of_le h3 h5)).le

end FunctionFieldLFunctionRoots
end G
end PadicSections
