import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.ComponentSolution
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
namespace ArtinGaloisProofs.CyclotomicTiltValuation
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem zr_pow_prime_pow_sub {z : Fl p} {ω : ℤ_[p]} (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) {j J : ℕ} (h : j ≤ J) :
    zr z J ^ p ^ (J - j) = zr z j := by
  rw [zr_eq_Z_inv_pow hω, zr_eq_Z_inv_pow hω, ← Z_natCast_mul]
  congr 1
  have hp0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  obtain ⟨t, rfl⟩ : ∃ t, J = j + t := ⟨J - j, by omega⟩
  rw [show j + t - j = t by omega, pow_add]
  push_cast
  field_simp

theorem injF {S : Finset (ℕ × ℕ)} {J : ℕ} (hS : ∀ je ∈ S, IsExp (p := p) je ∧ je.1 ≤ J) :
    Set.InjOn (fun je : ℕ × ℕ => je.2 * p ^ (J - je.1)) S := by
  have key : ∀ a b : ℕ × ℕ, IsExp (p := p) a → ¬ (J - a.1 < J - b.1 ∧ a.2 * p ^ (J - a.1) = b.2 * p ^ (J - b.1)) := by
    rintro a b ⟨-, -, -, ha⟩ ⟨hlt, heq⟩
    obtain ⟨t, ht⟩ : ∃ t, J - b.1 = (J - a.1) + (t + 1) := ⟨J - b.1 - (J - a.1) - 1, by omega⟩
    rw [ht, pow_add] at heq
    have h' : p ^ (J - a.1) * a.2 = p ^ (J - a.1) * (b.2 * p ^ (t + 1)) := by rw [mul_comm, heq]; ring
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h'
    exact ha ⟨b.2 * p ^ t, by rw [this, pow_succ]; ring⟩
  intro a ha b hb hab
  simp only at hab
  rcases lt_trichotomy (J - a.1) (J - b.1) with h | h | h
  · exact absurd ⟨h, hab⟩ (key a b (hS a ha).1)
  · have h1 : a.1 = b.1 := by have := (hS a ha).2; have := (hS b hb).2; omega
    rw [h] at hab
    have h2 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) hab
    exact Prod.ext h1 h2
  · exact absurd ⟨h, hab.symm⟩ (key b a (hS b hb).1)

theorem exists_approx_coboundary_step {z : Fl p} (hz : IsZeta z) {ω : ℤ_[p]} (hω1 : ‖ω‖ = 1)
    (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) {γ : Γ p} {m : ℕ} (hm : 2 ≤ m) (h1 : EpsNear m γ)
    (h2 : ¬ EpsNear (m + 1) γ) {w : Fl p} (hw : IsFiniteZetaPolynomialSum z w) (K : ℕ) (hK : p ^ (m - 1) ≤ K)
    (hdiv : piT z ^ K ∣ w) :
    ∃ y, MemFractionalPowerSpan z y ∧ piT z ^ (K - p ^ (m - 1)) ∣ y ∧ piT z ^ (K + 1) ∣ w - (σF γ y - y) := by
  obtain ⟨S, v, hv, rfl⟩ := hw
  set J := S.sup Prod.fst
  have hSJ : ∀ je ∈ S, IsExp (p := p) je ∧ je.1 ≤ J := fun je hje =>
    ⟨hv je hje, Finset.le_sup (f := Prod.fst) hje⟩
  have hzr : ∀ je ∈ S, zr z je.1 ^ je.2 = zr z J ^ (je.2 * p ^ (J - je.1)) := fun je hje => by
    rw [mul_comm, pow_mul, zr_pow_prime_pow_sub hω (hSJ je hje).2]
  have hFlt : ∀ je ∈ S, je.2 * p ^ (J - je.1) < p ^ J := fun je hje => by
    obtain ⟨⟨_, _, hlt, _⟩, hle⟩ := hSJ je hje
    calc je.2 * p ^ (J - je.1) < p ^ je.1 * p ^ (J - je.1) :=
          Nat.mul_lt_mul_of_pos_right hlt (pow_pos hp.out.pos _)
      _ = p ^ J := by rw [← pow_add]; congr 1; omega
  have hdiv' : piT z ^ K ∣ ∑ je ∈ S, zr z J ^ (je.2 * p ^ (J - je.1)) * ev z (v je) := by
    have e0 : ∑ je ∈ S, zr z je.1 ^ je.2 * ev z (v je) = ∑ je ∈ S, zr z J ^ (je.2 * p ^ (J - je.1)) * ev z (v je) :=
      Finset.sum_congr rfl fun je hje => by rw [hzr je hje]
    rwa [e0] at hdiv
  have hX := orth hz J S (fun je => je.2 * p ^ (J - je.1)) (injF hSJ) hFlt v K hdiv'
  have key : ∀ je ∈ S, ∃ y, MemFractionalPowerSpan z y ∧ piT z ^ (K - p ^ (m - 1)) ∣ y ∧
      piT z ^ (K + 1) ∣ zr z je.1 ^ je.2 * ev z (v je) - (σF γ y - y) := by
    intro je hje
    obtain ⟨B, hB⟩ := hX je hje
    obtain ⟨y, hy1, hy2, hy3⟩ := comp hz hω1 hω hm h1 h2 (j := je.1) (e := je.2) (hv je hje) K
      ((B.coeff 0).val) hK
    refine ⟨y, hy1, hy2, ?_⟩
    have hb : piT z ∣ ev z B - io (B.coeff 0) := by
      have := map_dvd (ev z) (X_dvd_sub_C (p := B))
      rwa [ev_X, map_sub, ev_C] at this
    have e1 : zr z je.1 ^ je.2 * ev z (v je) - (σF γ y - y) =
        zr z je.1 ^ je.2 * piT z ^ K * (ev z B - io (B.coeff 0)) +
          (((B.coeff 0).val : Fl p) * zr z je.1 ^ je.2 * piT z ^ K - (σF γ y - y)) := by
      rw [hB, map_mul, map_pow, ev_X, zmodToTilt_eq_val]; ring
    rw [e1]
    refine dvd_add ?_ hy3
    rw [pow_succ]
    exact mul_dvd_mul (dvd_mul_left _ _) hb
  choose! Y hY1 hY2 hY3 using key
  refine ⟨∑ je ∈ S, Y je, inV'_sum _ _ hY1, Finset.dvd_sum hY2, ?_⟩
  have e2 : ∑ je ∈ S, zr z je.1 ^ je.2 * ev z (v je) - (σF γ (∑ je ∈ S, Y je) - ∑ je ∈ S, Y je) =
      ∑ je ∈ S, (zr z je.1 ^ je.2 * ev z (v je) - (σF γ (Y je) - Y je)) := by
    rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [e2]
  exact Finset.dvd_sum hY3

theorem step {z : Fl p} (hz : IsZeta z) {ω : ℤ_[p]} (hω1 : ‖ω‖ = 1)
    (hω : z = zetaFlat ArtinGaloisProofs.CyclotomicTiltDivisibility.z0 (ω : ℚ_[p])) {γ : Γ p} {m : ℕ} (hm : 2 ≤ m) (h1 : EpsNear m γ)
    (h2 : ¬ EpsNear (m + 1) γ) {x : Fl p} (hx : MemFractionalPowerSpan z x) (K : ℕ) (hK : p ^ (m - 1) ≤ K)
    (hdiv : piT z ^ K ∣ x) :
    ∃ y, MemFractionalPowerSpan z y ∧ piT z ^ (K - p ^ (m - 1)) ∣ y ∧ MemFractionalPowerSpan z (x - (σF γ y - y)) ∧
      piT z ^ (K + 1) ∣ x - (σF γ y - y) := by
  obtain ⟨w, hw, hxw⟩ := inV'_iff.1 hx (K + 1)
  have hwK : piT z ^ K ∣ w := by
    have := dvd_sub hdiv ((pow_dvd_pow _ (Nat.le_succ K)).trans hxw)
    rwa [sub_sub_cancel] at this
  obtain ⟨y, hy1, hy2, hy3⟩ := exists_approx_coboundary_step hz hω1 hω hm h1 h2 hw K hK hwK
  refine ⟨y, hy1, hy2, inV'_sub hx (inV'_sub (inV'_σF hz hω1 hω γ hy1) hy1), ?_⟩
  rw [show x - (σF γ y - y) = (x - w) + (w - (σF γ y - y)) by ring]
  exact dvd_add hxw hy3

theorem main {z : Fl p} (hz : IsZeta z) {γ : Γ p} {m : ℕ} (hm : 2 ≤ m) (h1 : EpsNear m γ)
    (h2 : ¬ EpsNear (m + 1) γ) (x : Fl p) (k : ℕ) (hx : MemFractionalPowerSpan z x) (hdiv : piT z ^ (k + p ^ (m - 1)) ∣ x) :
    ∃ y, MemFractionalPowerSpan z y ∧ σF γ y - y = x ∧ piT z ^ k ∣ y := by
  obtain ⟨ω, hω1, hω⟩ := ArtinGaloisProofs.CyclotomicTiltDivisibility.exists_Z hz
  have hstep : ∀ (n : ℕ) (x : Fl p), MemFractionalPowerSpan z x ∧ piT z ^ (k + p ^ (m - 1) + n) ∣ x →
      ∃ y, MemFractionalPowerSpan z y ∧ piT z ^ (k + n) ∣ y ∧ MemFractionalPowerSpan z (x - (σF γ y - y)) ∧
        piT z ^ (k + p ^ (m - 1) + (n + 1)) ∣ x - (σF γ y - y) := by
    intro n x ⟨hx, hd⟩
    obtain ⟨y, a, b, c, d⟩ := step hz hω1 hω hm h1 h2 hx (k + p ^ (m - 1) + n) (by omega) hd
    exact ⟨y, a, by rwa [show k + p ^ (m - 1) + n - p ^ (m - 1) = k + n by omega] at b, c,
      by rwa [← add_assoc]⟩
  choose! g hg1 hg2 hg3 hg4 using hstep
  let xs : ℕ → Fl p := fun n => Nat.rec x (fun n xn => xn - (σF γ (g n xn) - g n xn)) n
  have hxs0 : xs 0 = x := rfl
  have hxsS : ∀ n, xs (n + 1) = xs n - (σF γ (g n (xs n)) - g n (xs n)) := fun n => rfl
  have hP : ∀ n, MemFractionalPowerSpan z (xs n) ∧ piT z ^ (k + p ^ (m - 1) + n) ∣ xs n := by
    intro n
    induction n with
    | zero => rw [hxs0, add_zero]; exact ⟨hx, hdiv⟩
    | succ n ih => rw [hxsS]; exact ⟨hg3 n _ ih, hg4 n _ ih⟩
  let Y : ℕ → Fl p := fun n => ∑ i ∈ Finset.range n, g i (xs i)
  have hYS : ∀ n, Y (n + 1) = Y n + g n (xs n) := fun n => Finset.sum_range_succ _ _
  have htel : ∀ n, x - (σF γ (Y n) - Y n) = xs n := by
    intro n
    induction n with
    | zero => simp [Y, hxs0]
    | succ n ih => rw [hYS, hxsS, ← ih, map_add]; ring
  have hgd : ∀ n, piT z ^ (k + n) ∣ g n (xs n) := fun n => hg2 n _ (hP n)
  obtain ⟨Yl, hYl⟩ := pi_lim hz Y fun n => by
    rw [hYS, add_sub_cancel_left]; exact (pow_dvd_pow _ (by omega)).trans (hgd n)
  refine ⟨Yl, ?_, ?_, ?_⟩
  · refine inV'_of_approx fun N => ⟨Y N, inV'_sum _ _ fun i _ => hg1 i _ (hP i), hYl N⟩
  · have h0 : σF γ Yl - Yl - x = 0 := by
      refine eq_zero_of_pi hz fun n => ?_
      have e : σF γ Yl - Yl - x = (σF γ (Yl - Y n) - (Yl - Y n)) - (x - (σF γ (Y n) - Y n)) := by
        rw [map_sub]; ring
      rw [e, htel]
      exact dvd_sub (dvd_sub (ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF (hYl n)) (hYl n))
        ((pow_dvd_pow _ (by omega)).trans (hP n).2)
    exact sub_eq_zero.1 h0
  · rw [show Yl = (Yl - Y k) + Y k by ring]
    exact dvd_add (hYl k) (Finset.dvd_sum fun i _ => (pow_dvd_pow _ (by omega)).trans (hgd i))

end
end ArtinGaloisProofs.CyclotomicTiltValuation
