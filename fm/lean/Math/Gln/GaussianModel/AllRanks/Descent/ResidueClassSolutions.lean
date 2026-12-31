import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.SolutionCount
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Main
import Gln.GaussianModel.Foundations.Theta.Rational
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Mertens
import Mathlib.NumberTheory.Chebyshev

namespace Grand.Descent
open GaussianFoundations Maass Maass.Legs Maass.Legs.Box Finset Filter Real
open GaussianFoundations.Ideles (Place pnorm IsRadius)
open scoped Nat

theorem isRadius_int {A : Finset ℤ} {ρ : ℚˣ} {r : ℝ} (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ k : ℤ, ρ.1 = (a - b) * k ∧ |(k : ℝ)| ≤ exp r / 2) :
    IsRadius (A.image (↑)) ρ r := by
  simp only [IsRadius, forall_mem_image]
  intro a i b j n
  obtain ⟨k, e, l⟩ := h a i b j (by simpa using n)
  rw [e, mul_div_cancel_left₀ _ (sub_ne_zero.2 n)]
  exact ⟨isIntegral_intCast k, fun w => by simpa [Rat.infinitePlace_apply, Int.norm_eq_abs] using l⟩

variable (v : Place ℚ)

theorem prime_pnorm : (pnorm v).Prime := GaussianFoundations.Theta.pnorm_rat v ▸ (Rat.HeightOneSpectrum.primesEquiv v).2

theorem valuation_int (a : ℤ) : v.valuation ℚ a ≤ 1 ∧ (v.valuation ℚ a < 1 ↔ ↑(pnorm v) ∣ a) := by
  have := Fact.mk (Rat.HeightOneSpectrum.primesEquiv v).2
  have e := Rat.HeightOneSpectrum.valuation_equiv_padicValuation v
  rw [e.le_one_iff_le_one, e.lt_one_iff_lt_one, GaussianFoundations.Theta.pnorm_rat]
  exact ⟨Int.padicValuation_le_one _ a, Int.padicValuation_lt_one_iff⟩

theorem valuation_mul_nat {u : ℕ} (h : ¬pnorm v ∣ u) : v.valuation ℚ (pnorm v * u) = v.valuation ℚ (pnorm v) := by
  obtain ⟨a, b⟩ := valuation_int v u
  rw [Int.cast_natCast, Int.natCast_dvd_natCast] at b
  rw [map_mul, le_antisymm (by simpa using a) (not_lt.1 (b.not.2 h)), mul_one]

noncomputable def classDepth : ℤ := WithZero.log (v.valuation ℚ (pnorm v))

theorem valuation_le_iff (a : ℤ) : v.valuation ℚ a ≤ .exp (classDepth v) ↔ ↑(pnorm v) ∣ a := by
  rw [classDepth, WithZero.exp_log (by simpa using (prime_pnorm v).ne_zero)]
  refine ⟨fun h => (valuation_int v a).2.1 (h.trans_lt (by simpa using (valuation_int v (pnorm v)).2.2 dvd_rfl)), ?_⟩
  rintro ⟨k, rfl⟩
  push_cast; rw [map_mul]; exact mul_le_of_le_one_right' (valuation_int v k).1

open Classical in
theorem filter_close_int (A : Finset ℤ) (a : ℤ) : (A.image (↑) : Finset ℚ).filter (Close v (classDepth v) a) = {b ∈ A | ↑(pnorm v) ∣ b - a}.image (↑) := by
  rw [filter_image]; congr 2 with b
  rw [← valuation_le_iff, Close, Int.cast_sub]

def lcmUnit (D : ℕ) : ℚˣ := .mk0 D.lcmUpto (by simpa using D.lcmUpto_ne_zero)

theorem dvd_lcmUpto {a : ℤ} {D : ℕ} (n : a ≠ 0) (l : |a| ≤ D) : a ∣ D.lcmUpto :=
  Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_lcm (f := id) (b := a.natAbs) (mem_Icc.2 ⟨by omega, by zify; exact l⟩)))

theorem isRadius_lcm {A : Finset ℤ} {D : ℕ} (h : ∀ a ∈ A, ∀ b ∈ A, |a - b| ≤ D) : IsRadius (A.image (↑)) (lcmUnit D) (8 * D) := isRadius_int fun a i b j n => by
  obtain ⟨k, e⟩ := dvd_lcmUpto (sub_ne_zero.2 n) (h a i b j)
  have l : |k| ≤ D.lcmUpto := Int.le_of_dvd (by simpa using D.lcmUpto_pos) ((abs_dvd ..).2 (Dvd.intro_left _ e.symm))
  have one : (1 : ℝ) ≤ D := by exact_mod_cast (Int.one_le_abs (sub_ne_zero.2 n)).trans (h a i b j)
  refine ⟨k, by simp only [lcmUnit, Units.val_mk0]; exact_mod_cast e, (show _ ≤ (D.lcmUpto : ℝ) by exact_mod_cast l).trans ?_⟩
  have := Chebyshev.psi_le_const_mul_self D.cast_nonneg
  rw [Chebyshev.psi_eq_log_lcmUpto] at this
  rw [← log_le_log_iff (by simpa using D.lcmUpto_pos) (by positivity), log_div (by positivity) two_ne_zero, log_exp]
  nlinarith [log_le_sub_one_of_pos two_pos, log_le_sub_one_of_pos four_pos]

theorem bubbling_int {A : Finset ℤ} {D M q : ℕ} {h : ℝ} (sub : Ico (0 : ℤ) q ⊆ A) (diam : ∀ a ∈ A, ∀ b ∈ A, |a - b| ≤ D) (lo : pnorm v ≤ D)
    (hi : D ≤ M * pnorm v) (large : M < pnorm v) (pos : 0 < h) (one : 1 ≤ h * (q / pnorm v : ℕ)) (huge : M ! ≤ exp (h * log (pnorm v)) / 2) :
    Bubbling (A.image (↑)) (lcmUnit D) v (classDepth v) (q / pnorm v : ℕ) h := by
  have P := prime_pnorm v
  have p : (0 : ℤ) < pnorm v := by simpa using P.pos
  refine ⟨pos_of_mul_pos_right (one_pos.trans_le one) pos.le, pos, one, ?_, forall_mem_image.2 fun a _ => ?_, forall_mem_image.2 fun a _ => ?_⟩
  · simpa [lcmUnit] using (valuation_le_iff v _).2 (dvd_lcmUpto (D := D) p.ne' (by simpa))
  · rw [filter_close_int, card_image_of_injective _ Int.cast_injective, Nat.cast_le]
    refine le_card_of_inj_on_range (fun k => a % pnorm v + pnorm v * k) (fun k l => mem_filter.2 ⟨sub (mem_Ico.2 ⟨?_, ?_⟩), ?_⟩) (by simp [P.ne_zero])
    · exact add_nonneg (Int.emod_nonneg _ p.ne') (by positivity)
    · have := (Nat.le_div_iff_mul_le P.pos).1 l
      zify at this; linarith [Int.emod_lt_of_pos a p]
    · exact ⟨k - a / pnorm v, by rw [Int.emod_def]; ring⟩
  refine ⟨.mk0 (pnorm v * M !) (by simp [P.ne_zero, M.factorial_ne_zero]), ?_, ?_⟩
  · have e := Nat.ordProj_mul_ordCompl_eq_self D.lcmUpto (pnorm v)
    have n := Nat.not_dvd_ordCompl P D.lcmUpto_ne_zero
    rw [D.factorization_lcmUpto P, Nat.log_eq_one_iff'.2 ⟨lo, hi.trans_lt (Nat.mul_lt_mul_of_pos_right large P.pos)⟩, pow_one] at e n
    simp only [lcmUnit, Units.val_mk0]
    rw [← e, Nat.cast_mul, valuation_mul_nat v n, valuation_mul_nat v (by simpa [P.dvd_factorial])]
  rw [filter_close_int]
  refine isRadius_int fun b i c j n => ?_
  rw [mem_filter] at i j
  obtain ⟨d, e⟩ : ↑(pnorm v) ∣ b - c := by simpa using dvd_sub i.2 j.2
  obtain ⟨k, m⟩ := (dvd_lcmUpto (a := d) (D := M) (by rintro rfl; omega) (by
    have := diam b i.1 c j.1
    rw [e, abs_mul, Nat.abs_cast] at this; zify at hi; nlinarith)).trans (Int.natCast_dvd_natCast.2 M.lcmUpto_dvd_factorial)
  have l : |k| ≤ M ! := Int.le_of_dvd (by positivity) ((abs_dvd ..).2 (Dvd.intro_left _ m.symm))
  refine ⟨k, by rw [Units.val_mk0]; exact_mod_cast (by rw [e, m, mul_assoc] : (pnorm v * M ! : ℤ) = (b - c) * k),
    (show _ ≤ (M ! : ℝ) by exact_mod_cast l).trans (huge.trans ?_)⟩
  gcongr; nlinarith

theorem exists_primes (K : ℕ) (W : ℝ) : ∃ M : ℕ, ∀ᶠ q : ℕ in atTop, ∃ S : Finset (Place ℚ), W * q ≤ ∑ v ∈ S, (q / pnorm v : ℕ) * log (pnorm v) ∧
    ∀ v ∈ S, (K + 1) * pnorm v ≤ q ∧ q ≤ M * pnorm v := by
  obtain ⟨C, mertens⟩ := GaussianFoundations.Zeros.mertens_primes
  obtain ⟨M, big, l⟩ := (((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * W + 2 * C + log (K + 1))).and
    (eventually_ge_atTop (K + 1))).exists
  have l : (K + 1 : ℝ) ≤ M := by exact_mod_cast l
  have m : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) l
  refine ⟨M, (eventually_ge_atTop M).mono fun q ge => ?_⟩
  have ge : (M : ℝ) ≤ q := by simpa
  have le : (q / M : ℝ) ≤ q / (K + 1) := by gcongr
  have one := (one_le_div m).2 ge
  let T := {p ∈ Ioc 0 ⌊(q / (K + 1) : ℝ)⌋₊ | p.Prime} \ {p ∈ Ioc 0 ⌊(q / M : ℝ)⌋₊ | p.Prime}
  have mem {p} (i : p ∈ T) : p.Prime ∧ (K + 1) * p ≤ q ∧ q ≤ M * p := by
    simp only [T, Finset.mem_sdiff, mem_filter, mem_Ioc, Nat.le_floor_iff (zero_le_one.trans one), Nat.le_floor_iff (zero_le_one.trans (one.trans le))] at i
    exact ⟨i.1.2, by exact_mod_cast (le_div_iff₀' (by positivity)).1 i.1.1.2,
      by exact_mod_cast (div_le_iff₀' m).1 (le_of_not_ge fun h => i.2 ⟨⟨i.1.1.1, h⟩, i.1.2⟩)⟩
  have inj : (pnorm : Place ℚ → ℕ).Injective := fun a b e => Rat.HeightOneSpectrum.primesEquiv.injective
    (Subtype.ext (by simpa only [GaussianFoundations.Theta.pnorm_rat] using e))
  refine ⟨T.preimage pnorm inj.injOn, ?_, fun v i => (mem (mem_preimage.1 i)).2⟩
  rw [sum_preimage pnorm T _ (fun p : ℕ => (q / p : ℕ) * log p) fun p i n =>
    (n ⟨(GaussianFoundations.Theta.ratPrimes ⟨p, (mem i).1⟩).1, GaussianFoundations.Theta.pnorm_ratPrimes _⟩).elim]
  have : 2 * W ≤ ∑ p ∈ T, log p / p := by
    have a := (abs_le.1 (mertens _ one)).2
    have b := (abs_le.1 (mertens _ (one.trans le))).1
    rw [log_div (m.trans_le ge).ne' (by positivity)] at a b
    rw [sum_sdiff_eq_sub (by gcongr)]
    simp only [Function.comp] at big; linarith
  refine (show _ ≤ q / 2 * ∑ p ∈ T, log p / p by nlinarith).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p i => ?_
  obtain ⟨P, a, -⟩ := mem i
  have : q ≤ 2 * p * (q / p) := by nlinarith [Nat.lt_mul_div_succ q P.pos, Nat.div_pos (show p ≤ q by nlinarith) P.pos]
  rw [div_mul_div_comm, mul_div_right_comm]
  gcongr
  exact (div_le_iff₀' (by simpa using P.pos)).2 (by exact_mod_cast this)

variable {τ : Scale} {L : Lin} [World L]

theorem exists_count_int (𝓦 : Wide τ ℚ L) {c : ℝ} (pc : 0 < c) (C₁ : ℕ) : ∃ M : ℕ, ∀ᶠ q : ℕ in atTop, ∀ (A : Finset ℤ) (X : Marked ℚ L),
    Ico (0 : ℤ) q ⊆ A → (∀ a ∈ A, |a| ≤ C₁ * q) → X.support = A.image (↑) →
    (∀ p : ℕ, 0 < p → q ≤ M * p → ∀ a, ∃ Z, ∀ b ∈ A, ↑p ∣ b - a → rk Z / 2 + c ≤ rk (Z ⊓ X b)) →
      ∀ s > 0, c / 2 * (s * #A) ≤ count 𝓦.toMatrices X s (s * #A / 2) := by
  obtain ⟨C, pC, main⟩ := Patterns.exists_sum_le 𝓦
  obtain ⟨h, ph, e⟩ : ∃ h > 0, C * h = c / 8 := ⟨c / 8 / C, by positivity, by field_simp⟩
  obtain ⟨K, k⟩ := exists_nat_ge h⁻¹
  obtain ⟨M, primes⟩ := exists_primes K (8 * (8 * C * (2 * C₁ + 1) + 1) / c / h)
  obtain ⟨B, large⟩ := eventually_atTop.1 ((eventually_gt_atTop ((2 * C₁ + 1) * M)).and (((tendsto_exp_atTop.comp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ph)).atTop_div_const two_pos).eventually_ge_atTop (((2 * C₁ + 1) * M)! : ℝ)))
  refine ⟨M, ?_⟩
  filter_upwards [primes, eventually_gt_atTop (M * B)] with q ⟨S, sum, mem⟩ gt A X sub small supp tilt s ps
  have pq : (0 : ℝ) < q := by norm_cast; omega
  have ne : A.Nonempty := ⟨0, sub (by simpa using pq)⟩
  have diam a (i : a ∈ A) b (j : b ∈ A) : |a - b| ≤ ((2 * C₁ + 1) * q : ℕ) := by
    push_cast; linarith [abs_sub a b, small a i, small b j]
  have := main (X := X) (h := h) (c := c) (θ := classDepth) (n := fun v => (q / pnorm v : ℕ)) (S := S) (supp ▸ ne.image _) (supp ▸ isRadius_lcm diam)
    (by positivity) ps (fun v i => by
      obtain ⟨a, b⟩ := mem v i
      obtain ⟨x, y⟩ := large (pnorm v) (Nat.lt_of_mul_lt_mul_left (gt.trans_le b)).le
      refine supp ▸ bubbling_int v sub diam (by nlinarith) (by nlinarith) x ph ?_ y
      exact (inv_le_iff_one_le_mul₀' ph).1 (k.trans (Nat.cast_le.2 ((Nat.le_div_iff_mul_le (prime_pnorm v).pos).2 (by nlinarith))))) fun v i => by
      rw [supp, forall_mem_image]
      intro a _
      rw [filter_close_int]
      exact (tilt _ (prime_pnorm v).pos (mem v i).2 a).imp fun Z z => forall_mem_image.2 fun b j => z b (mem_filter.1 j).1 (mem_filter.1 j).2
  rw [supp, card_image_of_injective _ Int.cast_injective, e] at this
  simp only [mul_assoc h, ← mul_sum] at this
  rw [← mul_assoc] at this
  rw [← le_div_iff₀ (by have := ne.card_pos; positivity)]
  by_contra! lt
  have := (mul_le_mul (mul_le_mul_of_nonneg_left sum ph.le) (show c / 8 ≤ _ by linarith) (by positivity) (by positivity)).trans this
  rw [show h * (8 * (8 * C * (2 * C₁ + 1) + 1) / c / h * q) * (c / 8) = (8 * C * (2 * C₁ + 1) + 1) * q by field_simp] at this
  push_cast at this; linarith

end Grand.Descent
