import Mathlib

noncomputable section

namespace PadicSections
namespace G

variable {K σ : Type} [Field K]

theorem degreeOf_eq_zero_of_isUnit (j : σ) {u : MvPolynomial σ K} (hu : IsUnit u) :
    MvPolynomial.degreeOf j u = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have := MvPolynomial.degreeOf_mul_eq (n := j) hu0 hv0
  rw [hv, MvPolynomial.degreeOf_one] at this
  omega

theorem exists_irreducible_dvd_degreeOf_pos (j : σ) (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hj : 0 < MvPolynomial.degreeOf j p) :
    ∃ q, Irreducible q ∧ q ∣ p ∧ 0 < MvPolynomial.degreeOf j q := by
  classical
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hp
  | unit u hu => rw [degreeOf_eq_zero_of_isUnit j hu] at hj; exact absurd hj (lt_irrefl 0)
  | mul a i ha hi ih =>
    rw [MvPolynomial.degreeOf_mul_eq hi.ne_zero ha] at hj
    by_cases hi0 : 0 < MvPolynomial.degreeOf j i
    · exact ⟨i, hi, dvd_mul_right i a, hi0⟩
    · obtain ⟨q, hq, hqa, hq0⟩ := ih ha (by omega)
      exact ⟨q, hq, dvd_mul_of_dvd_right hqa i, hq0⟩

theorem degreeOf_eq_zero_of_dvd (j : σ) {q r : MvPolynomial σ K} (hqr : q ∣ r) (hr : r ≠ 0)
    (hr0 : MvPolynomial.degreeOf j r = 0) : MvPolynomial.degreeOf j q = 0 := by
  obtain ⟨s, rfl⟩ := hqr
  have hq : q ≠ 0 := left_ne_zero_of_mul hr
  have hs : s ≠ 0 := right_ne_zero_of_mul hr
  rw [MvPolynomial.degreeOf_mul_eq hq hs] at hr0
  omega

theorem degreeOf_eq_zero_iff_forall_support (j : σ) (r : MvPolynomial σ K) :
    MvPolynomial.degreeOf j r = 0 ↔ ∀ d ∈ r.support, d j = 0 := by
  have := MvPolynomial.degreeOf_lt_iff (n := j) (f := r) (d := 1) one_pos
  constructor
  · intro h d hd
    have := this.1 (by omega) d hd
    omega
  · intro h
    have := this.2 fun d hd => by rw [h d hd]; exact one_pos
    omega

theorem degreeOf_pos_of_mem_support (j : σ) {r : MvPolynomial σ K} {d : σ →₀ ℕ} (hd : d ∈ r.support)
    (hj : 0 < d j) : 0 < MvPolynomial.degreeOf j r :=
  lt_of_lt_of_le hj (MvPolynomial.monomial_le_degreeOf j hd)

end G
end PadicSections

end
