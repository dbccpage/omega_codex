import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.TwistedActionIdentity
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.step178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ratio_p {z : Fl p} (hz : IsZeta z) {γ : Γ p} {m : ℕ}
    (h1 : ∀ (x : Fl p) (k : ℕ), InV z x → piT z ^ k ∣ x → piT z ^ (k + p ^ m - 1) ∣ σF γ x - x) :
    piT z ^ (p ^ m - 1) ∣ (((ratio z γ) ^ p : (Fl p)ˣ) : Fl p) - 1 := by
  have hP : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hpi : InV z (piT z) := by simpa using ArtinGaloisProofs.AxSenTateTilt.InV_pi_pow_mul 1 (ArtinGaloisProofs.AxSenTateTilt.InV_natCast₂ z 1)
  obtain ⟨s, hs⟩ := h1 (piT z) 1 hpi (by simp)
  set d := piT z ^ (p ^ m - 1) * s with hd
  have hσ : σF γ (piT z) = piT z * (1 + d) := by
    have e : 1 + p ^ m - 1 = 1 + (p ^ m - 1) := by omega
    rw [e, pow_add, pow_one] at hs
    rw [hd]; linear_combination hs
  have hvp : varpi z ^ p = piT z ^ (p - 1) := by
    rw [ArtinGaloisProofs.gap178k.piT_eq_zr_sub_one_pow, ArtinGaloisProofs.gap178k.varpi_eq', ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hr := ArtinGaloisProofs.CircleCohomologyDescent.ratio_spec z γ
  have h2 : piT z ^ (p - 1) * 1 =
      piT z ^ (p - 1) * ((1 + d) ^ (p - 1) * (((ratio z γ) ^ p : (Fl p)ˣ) : Fl p)) := by
    have h5 : varpi z ^ p = (σF γ (varpi z)) ^ p * ((ratio z γ : Fl p)) ^ p := by rw [← mul_pow, ← hr]
    rw [← map_pow, hvp, map_pow, hσ] at h5
    rw [Units.val_pow_eq_pow_val, mul_one]; conv_lhs => rw [h5, mul_pow]
    ring
  have h3 := mul_left_cancel₀ (pow_ne_zero _ (ArtinGaloisProofs.AxSenTateTilt.pi_ne hz)) h2
  have h4 : (((ratio z γ) ^ p : (Fl p)ˣ) : Fl p) - 1 =
      -(((ratio z γ) ^ p : (Fl p)ˣ) : Fl p) * ((1 + d) ^ (p - 1) - 1 ^ (p - 1)) := by
    linear_combination (-1 : Fl p) * h3
  rw [h4]
  refine Dvd.dvd.mul_left ?_ _
  have h6 : d ∣ (1 + d) ^ (p - 1) - 1 ^ (p - 1) := by simpa using sub_dvd_pow_sub_pow (1 + d) 1 (p - 1)
  exact (Dvd.intro s rfl).trans h6

theorem W_dvd {z : Fl p} (hz : IsZeta z) {γ : Γ p} {m : ℕ}
    (h1 : ∀ (x : Fl p) (k : ℕ), InV z x → piT z ^ k ∣ x → piT z ^ (k + p ^ m - 1) ∣ σF γ x - x) (n : ℤ) :
    piT z ^ (p ^ m - 1) ∣ (((ratio z γ) ^ (n + ((rX p n : ℕ) : ℤ)) : (Fl p)ˣ) : Fl p) - 1 := by
  obtain ⟨q, hq⟩ := exists_q (p := p) n
  rw [hq, zpow_mul, zpow_natCast]
  exact zpow_sub_one_dvd _ (ratio_p hz h1) q

theorem uniq {z : Fl p} {γ : Γ p} (h2 : ∀ y, MemFractionalPowerSpan z y → σF γ y = y → y = 0) {y1 y2 : Fl p}
    (hy1 : MemFractionalPowerSpan z y1) (hy2 : MemFractionalPowerSpan z y2) (h : σF γ y1 - y1 = σF γ y2 - y2) : y1 = y2 :=
  sub_eq_zero.1 (h2 _ (ArtinGaloisProofs.CyclotomicTiltValuation.inV'_sub hy1 hy2) (by rw [map_sub]; linear_combination h))

theorem inV_fix {z : Fl p} (hz : IsZeta z) {v : Fl p} (hv : InV z v) {g : Γ p} (hg : g ∈ kerEps (p := p)) :
    σF g v = v := by
  obtain ⟨c, hc⟩ := hv
  refine sub_eq_zero.1 (ArtinGaloisProofs.CyclotomicTiltValuation.eq_zero_of_pi hz fun N => ?_)
  have hfix : σF g (∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n) =
      ∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_natCast, map_pow, ArtinGaloisProofs.AxSenTateTilt.pi_fix hz (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hg)]
  have h1 := (dvd_σF_iff' g _ _).2 (hc N)
  rw [map_sub, hfix] at h1
  have e : σF g v - v = (σF g v - ∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n) -
      (v - ∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n) := by ring
  rw [e]; exact dvd_sub h1 (hc N)

theorem inV'_fix {z : Fl p} (hz : IsZeta z) {y : Fl p} (hy : MemFractionalPowerSpan z y) {g : Γ p} (hg : g ∈ kerEps (p := p)) :
    σF g y = y := by
  refine sub_eq_zero.1 (ArtinGaloisProofs.CyclotomicTiltValuation.eq_zero_of_pi hz fun N => ?_)
  obtain ⟨S, v, hv, hN⟩ := hy N
  have hfix : σF g (∑ je ∈ S, zr z je.1 ^ je.2 * v je) = ∑ je ∈ S, zr z je.1 ^ je.2 * v je := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun je hje => ?_
    rw [map_mul, map_pow, ArtinGaloisProofs.CyclotomicDescentTrace.sigmaF_zr_eq_of_chi_eq_one hz _ g (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hg), inV_fix hz (hv je hje).2 hg]
  have h1 := (dvd_σF_iff' g _ _).2 hN
  rw [map_sub, hfix] at h1
  have e : σF g y - y = (σF g y - ∑ je ∈ S, zr z je.1 ^ je.2 * v je) - (y - ∑ je ∈ S, zr z je.1 ^ je.2 * v je) := by
    ring
  rw [e]; exact dvd_sub h1 hN

theorem mem_tiltIntegers_of_mul {z : Fl p} (hz : IsZeta z) {f : Fl p} {r : ℕ} (h : ∀ g ∈ kerEps (p := p), σF g (f * varpi z ^ r) = f * varpi z ^ r) :
    f ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  refine (ArtinGaloisProofs.gap178k.mem_fixedFieldIntegers_iff f).2 fun g hg => ?_
  have h1 := h g hg
  rw [map_mul, map_pow, ArtinGaloisProofs.CyclotomicDescentTrace.varpi_fix hz g (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hg)] at h1
  exact mul_right_cancel₀ (pow_ne_zero _ (ArtinGaloisProofs.gap178k.varpi_ne hz)) h1

theorem natCast_pred_mul (c : ℕ) : (((p - 1) * c : ℕ) : Fl p) = -((c : ℕ) : Fl p) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h : (p - 1) * c + c = p * c := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hq, Nat.add_sub_cancel]; ring
  have h2 : (((p - 1) * c : ℕ) : Fl p) + ((c : ℕ) : Fl p) = 0 := by
    rw [← Nat.cast_add, h, Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
  exact eq_neg_of_add_eq_zero_left h2

theorem inV_neg {z x : Fl p} (hx : InV z x) : InV z (-x) := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨fun n => (p - 1) * c n, fun N => ?_⟩
  have e : ∑ n ∈ Finset.range N, ((((p - 1) * c n : ℕ)) : Fl p) * piT z ^ n =
      -∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [natCast_pred_mul]; ring
  simp only [] at e ⊢
  rw [e]
  have e2 : -x - -∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n =
      -(x - ∑ n ∈ Finset.range N, ((c n : ℕ) : Fl p) * piT z ^ n) := by ring
  rw [e2]; exact (dvd_neg).2 (hc N)

theorem inV_sub {z x y : Fl p} (hx : InV z x) (hy : InV z y) : InV z (x - y) := by
  rw [sub_eq_add_neg]; exact ArtinGaloisProofs.AxSenTateTilt.InV_add hx (inV_neg hy)

end
end ArtinGaloisProofs.step178
