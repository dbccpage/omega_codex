import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.DivisibilityBounds
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.step178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
def sol (z : Fl p) (γ : Γ p) (x : Fl p) : Fl p := if h : ∃ y, MemFractionalPowerSpan z y ∧ σF γ y - y = x then h.choose else 0

open Classical in
def quo (z : Fl p) (r : ℕ) (y : Fl p) : Fl p := if h : varpi z ^ r ∣ y then h.choose else 0

variable {z : Fl p} {γ : Γ p} {m : ℕ}

theorem sol_inV' (x : Fl p) : MemFractionalPowerSpan z (sol z γ x) := by
  unfold sol; split_ifs with h
  · exact h.choose_spec.1
  · exact ArtinGaloisProofs.CyclotomicTiltValuation.inV'_zero z

theorem sol_eq (h2 : ∀ y, MemFractionalPowerSpan z y → σF γ y = y → y = 0) {x y : Fl p} (hy : MemFractionalPowerSpan z y) (he : σF γ y - y = x) :
    sol z γ x = y := by
  have hex : ∃ y, MemFractionalPowerSpan z y ∧ σF γ y - y = x := ⟨y, hy, he⟩
  unfold sol; rw [dif_pos hex]
  exact uniq h2 hex.choose_spec.1 hy (hex.choose_spec.2.trans he.symm)

theorem quo_mul {r : ℕ} {y : Fl p} (h : varpi z ^ r ∣ y) : quo z r y * varpi z ^ r = y := by
  unfold quo; rw [dif_pos h, mul_comm]; exact h.choose_spec.symm

theorem quo_inV' {r : ℕ} {y : Fl p} (hy : MemFractionalPowerSpan z y) : MemFractionalPowerSpan z (quo z r y * varpi z ^ r) := by
  by_cases h : varpi z ^ r ∣ y
  · rw [quo_mul h]; exact hy
  · unfold quo; rw [dif_neg h, zero_mul]; exact ArtinGaloisProofs.CyclotomicTiltValuation.inV'_zero z

theorem quotient_mem_OE (hz : IsZeta z) {r : ℕ} {y : Fl p} (hy : MemFractionalPowerSpan z y) : quo z r y ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  by_cases h : varpi z ^ r ∣ y
  · exact mem_tiltIntegers_of_mul hz (r := r) fun g hg => by rw [quo_mul h]; exact inV'_fix hz hy hg
  · unfold quo; rw [dif_neg h]; exact zero_mem _

theorem part2_n (hz : IsZeta z) (hp : 7 ≤ p) (hm : 2 ≤ m)
    (h1 : ∀ (x : Fl p) (k : ℕ), InV z x → piT z ^ k ∣ x → piT z ^ (k + p ^ m - 1) ∣ σF γ x - x)
    (h2 : ∀ y, MemFractionalPowerSpan z y → σF γ y = y → y = 0)
    (h3 : ∀ (x : Fl p) (k : ℕ), MemFractionalPowerSpan z x → piT z ^ (k + p ^ (m - 1)) ∣ x →
      ∃ y, MemFractionalPowerSpan z y ∧ σF γ y - y = x ∧ piT z ^ k ∣ y)
    {h : Fl p} {n : ℤ} {k : ℕ} (hXV : MemFractionalPowerSpan z (h * varpi z ^ rX p n))
    (hH : varpi z ^ (k + 2 * p ^ (m - 1) + 2) ∣ h) :
    varpi z ^ k ∣ quo z (rX p n) (sol z γ (h * varpi z ^ rX p n)) ∧
    varpi z ^ (k + 2 * p ^ (m - 1) + p ^ m - 1) ∣
      σF γ (quo z (rX p n) (sol z γ (h * varpi z ^ rX p n))) * (((ratio z γ) ^ n : (Fl p)ˣ) : Fl p) -
        quo z (rX p n) (sol z γ (h * varpi z ^ rX p n)) - h := by
  obtain ⟨hP7, hP1, hPe⟩ := seven_mul_le_pow_and_pow_pred hp hm
  obtain ⟨B, hB1, hB2⟩ := exB (p := p) (k + 2 * p ^ (m - 1) + 2 + rX p n)
  have hx : piT z ^ B ∣ h * varpi z ^ rX p n := pi_of_varpi' hB1 (shift_dvd' hH)
  obtain ⟨hBP, hA2⟩ := arith2 p k (rX p n) B (p ^ (m - 1)) hp hP1 hB2
  obtain ⟨y, hyV, hye, hyd⟩ := h3 _ (B - p ^ (m - 1)) hXV (by rwa [Nat.sub_add_cancel hBP])
  have hs : sol z γ (h * varpi z ^ rX p n) = y := sol_eq h2 hyV hye
  have hy1 : varpi z ^ (k + rX p n) ∣ y := varpi_of_pi' hA2 hyd
  have hq : quo z (rX p n) y * varpi z ^ rX p n = y := quo_mul ((pow_dvd_pow _ (by omega)).trans hy1)
  rw [hs]
  constructor
  · refine cancel_varpi hz (r := rX p n) ?_
    rw [mul_comm, hq]; exact hy1
  · refine cancel_varpi hz (r := rX p n) ?_
    have e : varpi z ^ rX p n * (σF γ (quo z (rX p n) y) * (((ratio z γ) ^ n : (Fl p)ˣ) : Fl p) -
        quo z (rX p n) y - h) = varpi z ^ rX p n * (σF γ (quo z (rX p n) y) *
        (((ratio z γ) ^ n : (Fl p)ˣ) : Fl p) - quo z (rX p n) y) - h * varpi z ^ rX p n := by ring
    rw [e, key_id, hq]
    have e2 : σF γ y * (((ratio z γ) ^ (n + ((rX p n : ℕ) : ℤ)) : (Fl p)ˣ) : Fl p) - y - h * varpi z ^ rX p n =
        σF γ y * ((((ratio z γ) ^ (n + ((rX p n : ℕ) : ℤ)) : (Fl p)ˣ) : Fl p) - 1) := by
      rw [← hye]; ring
    rw [e2, hPe]
    have hW := W_dvd hz h1 n
    rw [hPe] at hW
    refine varpi_of_pi' (arith3 p k (rX p n) B (p ^ (m - 1)) hp hP1 hBP hB2) ?_
    rw [pow_add]
    exact mul_dvd_mul ((dvd_σF_iff' _ _ _).2 hyd) hW

end
end ArtinGaloisProofs.step178
