import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G
namespace PthPowerPolynomialEval

variable {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (τ : F)

def ev : F[X] →+* F := eval₂RingHom (frobenius F p) τ

theorem ev_M : ev p τ (X ^ p - C τ) = 0 := by
  simp [ev, frobenius_def]

theorem ev_fin (a : Fin p → F) :
    ev p τ (∑ i : Fin p, C (a i) * X ^ (i : ℕ)) = ∑ i, a i ^ p * τ ^ (i : ℕ) := by
  simp [ev, frobenius_def]

theorem ev_small (R : F[X]) (hR : R.natDegree < p) :
    ev p τ R = ∑ i : Fin p, R.coeff i ^ p * τ ^ (i : ℕ) := by
  show R.eval₂ (frobenius F p) τ = _
  rw [eval₂_eq_sum_range' (frobenius F p) hR, ← Fin.sum_univ_eq_sum_range]
  simp [frobenius_def]

variable {p τ}

theorem dvd_of_ev (hPb : ∀ f : F, ∃! a : Fin p → F, f = ∑ i, a i ^ p * τ ^ (i : ℕ))
    (P : F[X]) (hP : ev p τ P = 0) : (X ^ p - C τ) ∣ P := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hM : (X ^ p - C τ : F[X]).Monic := monic_X_pow_sub_C τ hp0
  have hdeg : (X ^ p - C τ : F[X]).natDegree = p := natDegree_X_pow_sub_C
  rw [← modByMonic_eq_zero_iff_dvd hM]
  set R := P %ₘ (X ^ p - C τ) with hR
  have hRe : ev p τ R = 0 := by
    have h := modByMonic_add_div P (X ^ p - C τ)
    have h2 : ev p τ P = ev p τ R + ev p τ (X ^ p - C τ) * ev p τ (P /ₘ (X ^ p - C τ)) := by
      rw [← map_mul, ← map_add, h]
    rw [ev_M, zero_mul, add_zero, hP] at h2
    exact h2.symm
  by_contra hR0
  have hRdeg : R.natDegree < p := by
    have h1 := degree_modByMonic_lt P hM
    rw [degree_eq_natDegree hM.ne_zero, hdeg] at h1
    exact (natDegree_lt_iff_degree_lt hR0).2 h1
  have hs := ev_small p τ R hRdeg
  rw [hRe] at hs
  have hz : (0 : F) = ∑ i : Fin p, (0 : Fin p → F) i ^ p * τ ^ (i : ℕ) := by
    simp [zero_pow hp0]
  have hu := (hPb 0).unique hs hz
  apply hR0
  ext n
  by_cases hn : n < p
  · have := congrFun hu ⟨n, hn⟩
    simpa using this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]

end PthPowerPolynomialEval
end PadicSections.G
