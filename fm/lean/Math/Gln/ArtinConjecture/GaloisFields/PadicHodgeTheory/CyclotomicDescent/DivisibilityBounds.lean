import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.Inequalities
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.step178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem seven_mul_le_pow_and_pow_pred (hp : 7 ≤ p) {m : ℕ} (hm : 2 ≤ m) : 7 * p ≤ p ^ m ∧ 1 ≤ p ^ (m - 1) ∧ p ^ m = p * p ^ (m - 1) := by
  have hpos : 0 < p := by omega
  refine ⟨?_, Nat.one_le_pow _ _ hpos, ?_⟩
  · calc 7 * p ≤ p * p := Nat.mul_le_mul_right _ hp
      _ = p ^ 2 := by ring
      _ ≤ p ^ m := Nat.pow_le_pow_right hpos hm
  · rw [← pow_succ']; congr 1; omega

theorem shift_dvd {z : Fl p} {K r : ℕ} {X : Fl p} (h : varpi z ^ K ∣ X) : varpi z ^ (K + r) ∣ varpi z ^ r * X := by
  rw [Nat.add_comm, pow_add]; exact mul_dvd_mul_left _ h

theorem shift_dvd' {z : Fl p} {K r : ℕ} {f : Fl p} (h : varpi z ^ K ∣ f) : varpi z ^ (K + r) ∣ f * varpi z ^ r := by
  rw [pow_add]; exact mul_dvd_mul_right h _

variable {z : Fl p} {γ : Γ p} {m : ℕ}

theorem part1_n (hz : IsZeta z) (hp : 7 ≤ p) (hm : 2 ≤ m)
    (h1 : ∀ (x : Fl p) (k : ℕ), InV z x → piT z ^ k ∣ x → piT z ^ (k + p ^ m - 1) ∣ σF γ x - x)
    {f : Fl p} {n : ℤ} {k : ℕ} (hV : InV z (f * varpi z ^ rX p n)) (hk : varpi z ^ k ∣ f) :
    varpi z ^ (k + p ^ m + 3) ∣ σF γ f * (((ratio z γ) ^ n : (Fl p)ˣ) : Fl p) - f := by
  obtain ⟨hP7, -, -⟩ := seven_mul_le_pow_and_pow_pred hp hm
  apply cancel_varpi hz (r := rX p n)
  rw [key_id]
  obtain ⟨B, hB1, hB2⟩ := exB (p := p) (k + rX p n)
  have hx : piT z ^ B ∣ f * varpi z ^ rX p n := pi_of_varpi' hB1 (shift_dvd' hk)
  have hA := h1 _ B hV hx
  have hW := W_dvd hz h1 n
  have hσx : piT z ^ B ∣ σF γ (f * varpi z ^ rX p n) := (dvd_σF_iff' _ _ _).2 hx
  have hP : 1 ≤ p ^ m := by omega
  have hdiv : piT z ^ (B + p ^ m - 1) ∣ σF γ (f * varpi z ^ rX p n) *
      (((ratio z γ) ^ (n + ((rX p n : ℕ) : ℤ)) : (Fl p)ˣ) : Fl p) - f * varpi z ^ rX p n := by
    have e : σF γ (f * varpi z ^ rX p n) * (((ratio z γ) ^ (n + ((rX p n : ℕ) : ℤ)) : (Fl p)ˣ) : Fl p) -
        f * varpi z ^ rX p n = (σF γ (f * varpi z ^ rX p n) - f * varpi z ^ rX p n) *
        (((ratio z γ) ^ (n + ((rX p n : ℕ) : ℤ)) : (Fl p)ˣ) : Fl p) + (f * varpi z ^ rX p n) *
        ((((ratio z γ) ^ (n + ((rX p n : ℕ) : ℤ)) : (Fl p)ˣ) : Fl p) - 1) := by ring
    rw [e]
    refine dvd_add (hA.mul_right _) ?_
    rw [show B + p ^ m - 1 = B + (p ^ m - 1) by omega, pow_add]
    exact mul_dvd_mul hx hW
  exact varpi_of_pi' (arith1 p k (rX p n) B (p ^ m) hp hP7 hB2) hdiv

theorem part3_n (hz : IsZeta z) (hp : 7 ≤ p) (hm : 2 ≤ m)
    (h1 : ∀ (x : Fl p) (k : ℕ), InV z x → piT z ^ k ∣ x → piT z ^ (k + p ^ m - 1) ∣ σF γ x - x)
    (h2 : ∀ y, MemFractionalPowerSpan z y → σF γ y = y → y = 0)
    (h3 : ∀ (x : Fl p) (k : ℕ), MemFractionalPowerSpan z x → piT z ^ (k + p ^ (m - 1)) ∣ x →
      ∃ y, MemFractionalPowerSpan z y ∧ σF γ y - y = x ∧ piT z ^ k ∣ y)
    (hS : ∀ x, MemFractionalPowerSpan z x → MemFractionalPowerSpan z (σF γ x))
    {f : Fl p} {n : ℤ} {k : ℕ} (hV : MemFractionalPowerSpan z (f * varpi z ^ rX p n))
    (hk : varpi z ^ (k + 2 * p ^ (m - 1) + 2) ∣ σF γ f * (((ratio z γ) ^ n : (Fl p)ˣ) : Fl p) - f) :
    varpi z ^ k ∣ f := by
  obtain ⟨hP7, hP1, hPe⟩ := seven_mul_le_pow_and_pow_pred hp hm
  have hPP : p ^ (m - 1) + 2 ≤ p ^ m := by rw [hPe]; nlinarith
  set y := f * varpi z ^ rX p n with hy
  set W := (((ratio z γ) ^ (n + ((rX p n : ℕ) : ℤ)) : (Fl p)ˣ) : Fl p) with hWd
  have he : varpi z ^ (k + 2 * p ^ (m - 1) + 2 + rX p n) ∣ σF γ y * W - y := by
    rw [hy, hWd, ← key_id]; exact shift_dvd hk
  obtain ⟨B, hB1, hB2⟩ := exB (p := p) (k + 2 * p ^ (m - 1) + 2 + rX p n)
  have hBe : piT z ^ B ∣ σF γ y * W - y := pi_of_varpi' hB1 he
  have hW : piT z ^ (p ^ m - 1) ∣ W - 1 := W_dvd hz h1 n
  have claim : ∀ j : ℕ, j + p ^ (m - 1) ≤ B → piT z ^ j ∣ y := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hyj := ih (by omega)
      have hxV : MemFractionalPowerSpan z (σF γ y - y) := ArtinGaloisProofs.CyclotomicTiltValuation.inV'_sub (hS y hV) hV
      have hdiv : piT z ^ (j + 1 + p ^ (m - 1)) ∣ σF γ y - y := by
        have e : σF γ y - y = (σF γ y * W - y) - σF γ y * (W - 1) := by ring
        rw [e]
        refine dvd_sub ((pow_dvd_pow _ hj).trans hBe) ?_
        have h5 : piT z ^ (j + (p ^ m - 1)) ∣ σF γ y * (W - 1) := by
          rw [pow_add]; exact mul_dvd_mul ((dvd_σF_iff' _ _ _).2 hyj) hW
        refine (pow_dvd_pow _ ?_).trans h5
        omega
      obtain ⟨y', hy'V, hy'e, hy'd⟩ := h3 _ (j + 1) hxV hdiv
      rw [← uniq h2 hy'V hV hy'e]; exact hy'd
  obtain ⟨hBP, hA2⟩ := arith2 p k (rX p n) B (p ^ (m - 1)) hp hP1 hB2
  have hyd : piT z ^ (B - p ^ (m - 1)) ∣ y := claim _ (by omega)
  have h6 : varpi z ^ (k + rX p n) ∣ y := varpi_of_pi' hA2 hyd
  refine cancel_varpi hz (r := rX p n) ?_
  rw [mul_comm]; exact h6

theorem part4_n (hz : IsZeta z) (hp : 7 ≤ p) (hm : 2 ≤ m)
    (h1 : ∀ (x : Fl p) (k : ℕ), InV z x → piT z ^ k ∣ x → piT z ^ (k + p ^ m - 1) ∣ σF γ x - x)
    (h2 : ∀ y, MemFractionalPowerSpan z y → σF γ y = y → y = 0)
    (h3 : ∀ (x : Fl p) (k : ℕ), MemFractionalPowerSpan z x → piT z ^ (k + p ^ (m - 1)) ∣ x →
      ∃ y, MemFractionalPowerSpan z y ∧ σF γ y - y = x ∧ piT z ^ k ∣ y)
    (hS : ∀ x, MemFractionalPowerSpan z x → MemFractionalPowerSpan z (σF γ x))
    (hb : AxSenTateSplitDivisibility (p := p))
    {a0 b0 : Fl p} {n : ℤ} {k : ℕ} (ha : InV z (a0 * varpi z ^ rX p n)) (hb' : MemFractionalPowerSpan z (b0 * varpi z ^ rX p n))
    (ha0 : a0 ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) (hb0 : b0 ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) (hk : varpi z ^ (k + 2) ∣ a0 + b0) :
    varpi z ^ k ∣ a0 ∧ varpi z ^ k ∣ b0 := by
  obtain ⟨hP7, hP1, hPe⟩ := seven_mul_le_pow_and_pow_pred hp hm
  have hPP : p ^ (m - 1) + 2 ≤ p ^ m := by rw [hPe]; nlinarith
  set a := a0 * varpi z ^ rX p n with hadef
  set b := b0 * varpi z ^ rX p n with hbdef
  have hab : varpi z ^ (k + 2 + rX p n) ∣ a + b := by
    rw [hadef, hbdef, ← add_mul]; exact shift_dvd' hk
  obtain ⟨B, hB1, hB2⟩ := exB (p := p) (k + 2 + rX p n)
  have hmem : a + b ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
    have hv := ArtinGaloisProofs.gap178k.varpi_mem_fixedFieldIntegers hz
    exact add_mem (mul_mem ha0 (pow_mem hv _)) (mul_mem hb0 (pow_mem hv _))
  obtain ⟨v, v', hv, hv', heq, hvd, hv'd⟩ := hb z hz (a + b) hmem B (pi_of_varpi' hB1 hab)
  have hcV : InV z (a - v) := inV_sub ha hv
  have hce : a - v = v' - b := by linear_combination heq
  have hcV' : MemFractionalPowerSpan z (a - v) := by rw [hce]; exact ArtinGaloisProofs.CyclotomicTiltValuation.inV'_sub hv' hb'
  have hc0 : a - v = 0 := by
    refine ArtinGaloisProofs.CyclotomicTiltValuation.eq_zero_of_pi hz fun j => ?_
    induction j with
    | zero => simp
    | succ j ih =>
      have hxV : MemFractionalPowerSpan z (σF γ (a - v) - (a - v)) := ArtinGaloisProofs.CyclotomicTiltValuation.inV'_sub (hS _ hcV') hcV'
      have hd := h1 _ j hcV ih
      have hdiv : piT z ^ (j + 1 + p ^ (m - 1)) ∣ σF γ (a - v) - (a - v) := by
        refine (pow_dvd_pow _ ?_).trans hd
        omega
      obtain ⟨y', hy'V, hy'e, hy'd⟩ := h3 _ (j + 1) hxV hdiv
      rw [← uniq h2 hy'V hcV' hy'e]; exact hy'd
  have hav : a = v := sub_eq_zero.1 hc0
  have hbv : b = v' := by linear_combination heq - hav
  have hA4 := arith4 p k (rX p n) B hp hB2
  refine ⟨cancel_varpi hz (r := rX p n) ?_, cancel_varpi hz (r := rX p n) ?_⟩
  · rw [mul_comm]; exact varpi_of_pi' hA4 (show piT z ^ B ∣ a by rw [hav]; exact hvd)
  · rw [mul_comm]; exact varpi_of_pi' hA4 (show piT z ^ B ∣ b by rw [hbv]; exact hv'd)

end
end ArtinGaloisProofs.step178
