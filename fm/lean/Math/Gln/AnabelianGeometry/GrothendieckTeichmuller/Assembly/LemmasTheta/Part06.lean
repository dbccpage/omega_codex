import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Complex.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part12
open Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
open PadicSections.GrothendieckTeichmullerTheory.X

noncomputable def formShiftedPolyPart {K : Type} [Field K] (ι : K →+* ℂ) (d : ℕ) (x : K) (h : SurfaceForm₂ K) : ℂ[X] :=
  (C (ι h.1) * (X + C (ι x)) + C (ι h.2.1)) * ((X + C (ι x)) ^ d - X ^ d) +
    (h.2.2.map ι).comp (X + C (ι x))

theorem fv_shift_eq_formShiftedPolyPart_add {K : Type} [Field K] (ι : K →+* ℂ) (d : ℕ) (x : K) (h : SurfaceForm₂ K) (w k : ℂ) :
    fv ι h (ι x + w, (rr d x).eval₂ ι (ι x + w) + k * w ^ d) =
      (formShiftedPolyPart ι d x h).eval w + k * w ^ d * (ι h.1 * w + (ι h.1 * ι x + ι h.2.1)) := by
  simp only [fv, formShiftedPolyPart, rr, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_comp,
    eval_map, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  rw [add_comm w (ι x)]
  ring

theorem natDegree_X_add_C_pow_sub_X_pow_le (c : ℂ) (d : ℕ) : ((X + C c) ^ d - X ^ d : ℂ[X]).natDegree ≤ d - 1 := by
  by_cases h0 : ((X + C c) ^ d - X ^ d : ℂ[X]) = 0
  · rw [h0]; simp
  have hm : ((X + C c) ^ d : ℂ[X]).Monic := (monic_X_add_C c).pow d
  have hdeg : ((X + C c) ^ d : ℂ[X]).degree = (X ^ d : ℂ[X]).degree := by
    rw [degree_pow, degree_X_add_C, degree_X_pow]; simp
  have hlt := degree_sub_lt_left hdeg hm.ne_zero (by rw [hm.leadingCoeff, leadingCoeff_X_pow])
  rw [hdeg, degree_X_pow] at hlt
  have := (natDegree_lt_iff_degree_lt h0).mpr hlt
  omega

theorem natDegree_formShiftedPolyPart_le {K : Type} [Field K] (ι : K →+* ℂ) (d : ℕ) (x : K) (h : SurfaceForm₂ K) (hd : 0 < d)
    (hh : h.2.2.natDegree ≤ d) : (formShiftedPolyPart ι d x h).natDegree ≤ d := by
  unfold formShiftedPolyPart
  apply natDegree_add_le_of_degree_le
  · have h1 : (C (ι h.1) * (X + C (ι x)) + C (ι h.2.1)).natDegree ≤ 1 := by compute_degree
    have h2 := natDegree_X_add_C_pow_sub_X_pow_le (ι x) d
    calc _ ≤ _ := natDegree_mul_le
      _ ≤ 1 + (d - 1) := add_le_add h1 h2
      _ = d := by omega
  · calc _ ≤ (h.2.2.map ι).natDegree * (X + C (ι x)).natDegree := natDegree_comp_le
      _ ≤ h.2.2.natDegree * 1 := by rw [natDegree_X_add_C]; exact Nat.mul_le_mul_right _ natDegree_map_le
      _ ≤ d := by omega

theorem formShiftedPolyPart_ne_zero {K : Type} [Field K] (ι : K →+* ℂ) (d : ℕ) (x : K) (h : SurfaceForm₂ K)
    (hh : h.1 = 0 → h.2.1 = 0 → h.2.2 ≠ 0) :
    ι h.1 = 0 → ι h.1 * ι x + ι h.2.1 = 0 → formShiftedPolyPart ι d x h ≠ 0 := by
  intro h1 h2 hQ
  have e1 : h.1 = 0 := (map_eq_zero ι).mp h1
  rw [h1, zero_mul, zero_add] at h2
  have e2 : h.2.1 = 0 := (map_eq_zero ι).mp h2
  apply hh e1 e2
  unfold formShiftedPolyPart at hQ
  rw [h1, h2, C_0, zero_mul, zero_add, zero_mul, zero_add] at hQ
  have hc := congrArg (fun p : ℂ[X] => p.comp (X - C (ι x))) hQ
  simp only [zero_comp, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X] at hc
  exact (Polynomial.map_eq_zero ι).mp hc
end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
