import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.FiniteSums

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem prime_pow_sub_dvd_of_not_pow_dvd_div {d M a N : ℕ} (hl : l.Prime) (hd : d ∣ M) (hM0 : M ≠ 0)
    (hNM : l ^ N ∣ M) (hc : ¬ l ^ a ∣ M / d) : l ^ (N - a) ∣ d := by
  obtain ⟨c, hcM⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hcM; exact hM0 hcM
  have hc0 : c ≠ 0 := by rintro rfl; simp at hcM; exact hM0 hcM
  have hMd : M / d = c := by rw [hcM, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
  rw [hMd] at hc
  rw [hl.pow_dvd_iff_le_factorization hd0]
  rw [hl.pow_dvd_iff_le_factorization hc0] at hc
  rw [hl.pow_dvd_iff_le_factorization hM0, hcM, Nat.factorization_mul hd0 hc0] at hNM
  simp only [Finsupp.add_apply] at hNM
  omega

theorem prime_pow_dvd_of_dvd_mul_pow_of_not_dvd {d E N k : ℕ} (hl : l.Prime) (hE : E ≠ 0) (h1 : d ∣ E * l ^ N * l ^ k)
    (h2 : ¬ d ∣ E * l ^ N) : l ^ N ∣ d := by
  have hd0 : d ≠ 0 := by
    rintro rfl; rw [zero_dvd_iff] at h1
    exact (mul_ne_zero (mul_ne_zero hE (pow_ne_zero _ hl.ne_zero)) (pow_ne_zero _ hl.ne_zero)) h1
  set v := d.factorization l
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self d l
  have hcop : Nat.Coprime l (d / l ^ v) := Nat.coprime_ordCompl hl hd0
  by_contra h
  have hv : v < N := by
    by_contra hv
    exact h ((pow_dvd_pow l (not_lt.1 hv)).trans (Nat.ordProj_dvd d l))
  have hd' : d / l ^ v ∣ E := by
    have : d / l ^ v ∣ E * l ^ (N + k) := by
      rw [pow_add, ← mul_assoc]; exact (Nat.ordCompl_dvd d l).trans h1
    exact (Nat.Coprime.pow_right _ hcop.symm).dvd_of_dvd_mul_right this
  apply h2
  rw [← hsplit, mul_comm E]
  exact mul_dvd_mul (pow_dvd_pow l hv.le) hd'

theorem padicAlgCl_norm_natCast_le_pow_of_dvd {d j : ℕ} (h : l ^ j ∣ d) :
    ‖(d : PadicAlgCl l)‖ ≤ ‖(l : PadicAlgCl l)‖ ^ j := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ t)

end FunctionFieldLFunctionRoots
end G
end PadicSections
