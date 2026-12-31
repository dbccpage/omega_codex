import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.Defs

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IsUltrametricDist
section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma lt_add {a b : K} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (norm_add_le_max a b).trans_lt (max_lt ha hb)

private lemma le_add {a b : K} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (norm_add_le_max a b).trans (max_le ha hb)

private lemma lt_sub {a b : K} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a - b‖ < c := by
  rw [sub_eq_add_neg]; exact lt_add ha (by rwa [norm_neg])

private lemma le_sub {a b : K} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]; exact le_add ha (by rwa [norm_neg])

private lemma eq_add {a b : K} {c : ℝ} (ha : ‖a‖ = c) (hb : ‖b‖ < c) : ‖a + b‖ = c := by
  rw [norm_add_eq_max_of_norm_ne_norm (by rw [ha]; exact hb.ne'), ha, max_eq_left hb.le]

omit [IsUltrametricDist K] in
private lemma mul_le1 {a b : K} {c : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ c) : ‖a * b‖ ≤ c := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

omit [IsUltrametricDist K] in
private lemma norm_mul_lt_of_le_one_of_lt {a b : K} {c : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < c) : ‖a * b‖ < c := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hb

private def ultrametricUnitBallSubring₂ (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' ha hb := mul_le1 ha hb
  one_mem' := by simp
  add_mem' ha hb := le_add ha hb
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

private lemma frob {p : ℕ} (hp : p.Prime) (k : ℕ) {u : K} (hu : ‖u‖ ≤ 1) :
    ‖(1 + u) ^ p ^ k - 1 - u ^ p ^ k‖ ≤ ‖(p : K)‖ := by
  obtain ⟨s, hs⟩ := exists_add_pow_prime_pow_eq hp (1 : ultrametricUnitBallSubring₂ K) ⟨u, hu⟩ k
  have h := congrArg (fun x : ultrametricUnitBallSubring₂ K => (x : K)) hs
  simp only [Subring.coe_add, Subring.coe_pow, Subring.coe_mul, Subring.coe_one, Subring.coe_natCast] at h
  have : (1 + u) ^ p ^ k - 1 - u ^ p ^ k = (u * s) * p := by rw [h]; ring
  rw [this]
  exact mul_le1 (mul_le1 hu s.2) le_rfl

private lemma taylor (a : ℕ) {u : K} (hu : ‖u‖ ≤ 1) : ∃ e : K, ‖e‖ ≤ 1 ∧
    2 * (1 + u) ^ a = 2 + 2 * a * u + a * (a - 1) * u ^ 2 + e * u ^ 3 := by
  induction a with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ a ih =>
    obtain ⟨e, he, h⟩ := ih
    have ha : ‖(a : K)‖ ≤ 1 := norm_natCast_le_one K a
    refine ⟨e + a * (a - 1) + u * e, le_add (le_add he (mul_le1 ha (le_sub ha (by simp)))) (mul_le1 hu he), ?_⟩
    rw [pow_succ, ← mul_assoc, h]; push_cast; ring

private lemma taylor2 (a : ℕ) {u d : K} (hu : ‖u‖ ≤ 1) (hd : ‖d‖ ≤ 1) : ∃ e : K, ‖e‖ ≤ 1 ∧
    2 * ((1 + d * u) * (1 + u) ^ a) = 2 + 2 * (d + a) * u + a * (-(a + 1) + 2 * (d + a)) * u ^ 2 + e * u ^ 3 := by
  obtain ⟨e, he, h⟩ := taylor a hu
  have ha : ‖(a : K)‖ ≤ 1 := norm_natCast_le_one K a
  refine ⟨e + d * (a * (a - 1)) + d * (u * e),
    le_add (le_add he (mul_le1 hd (mul_le1 ha (le_sub ha (by simp))))) (mul_le1 hd (mul_le1 hu he)), ?_⟩
  rw [mul_left_comm, h]; ring

private lemma ratio (a : ℕ) {u u' d : K} {R : ℝ} (hR0 : 0 < R) (hR : R < 1) (hu : ‖u‖ = R) (hu' : ‖u'‖ = R)
    (huu : ‖u ^ 2 - u' ^ 2‖ = R ^ 2) (hd : ‖d‖ = 1) (hda : ‖d + a‖ < R) (ha : ‖(a : K)‖ = 1)
    (ha1 : ‖(a + 1 : K)‖ = 1) (h2 : ‖(2 : K)‖ = 1) :
    ‖((1 + d * u) * (1 + u) ^ a) / ((1 + d * u') * (1 + u') ^ a) - 1‖ = R ^ 2 := by
  obtain ⟨e, he, h⟩ := taylor2 a (hu.le.trans hR.le) hd.le
  obtain ⟨e', he', h'⟩ := taylor2 a (hu'.le.trans hR.le) hd.le
  have hG : ‖(1 + d * u') * (1 + u') ^ a‖ = 1 := by
    rw [norm_mul, norm_pow, eq_add norm_one (norm_mul_lt_of_le_one_of_lt hd.le (hu'.trans_lt hR)),
      eq_add norm_one (hu'.trans_lt hR)]; simp
  have hG0 : (1 + d * u') * (1 + u') ^ a ≠ 0 := by
    intro h0; rw [h0] at hG; simp at hG
  rw [div_sub_one hG0, norm_div, hG, div_one, ← one_mul ‖_‖, ← h2, ← norm_mul, mul_sub, h, h']
  have h3 : R ^ 3 < R ^ 2 := pow_lt_pow_right_of_lt_one₀ hR0 hR (by norm_num)
  have hc : ‖(a : K) * (-(a + 1) + 2 * (d + a)) * (u ^ 2 - u' ^ 2)‖ = R ^ 2 := by
    rw [norm_mul, norm_mul, ha, huu, eq_add (c := 1) (by rw [norm_neg, ha1]) (norm_mul_lt_of_le_one_of_lt h2.le (hda.trans hR))]
    simp
  have h1 : ‖2 * ((d + a) * (u - u'))‖ < R ^ 2 := by
    refine norm_mul_lt_of_le_one_of_lt h2.le ?_
    rw [norm_mul, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hda (le_sub hu.le hu'.le) (norm_nonneg _) hR0
  have h4 : ‖e * u ^ 3 - e' * u' ^ 3‖ < R ^ 2 :=
    lt_sub (norm_mul_lt_of_le_one_of_lt he (by rwa [norm_pow, hu])) (norm_mul_lt_of_le_one_of_lt he' (by rwa [norm_pow, hu']))
  rw [← eq_add hc (lt_add h1 h4)]
  congr 1; ring

private lemma near_one {a : K} {c : ℝ} (hc : c ≤ 1) (ha : ‖a - 1‖ < c) : ‖a‖ = 1 := by
  have := eq_add (norm_one (α := K)) (ha.trans_le hc)
  simpa using this

private lemma near_mul {a b : K} {c : ℝ} (hc : c ≤ 1) (ha : ‖a - 1‖ < c) (hb : ‖b - 1‖ < c) :
    ‖a * b - 1‖ < c := by
  have : a * b - 1 = (a - 1) + a * (b - 1) := by ring
  rw [this]; exact lt_add ha (norm_mul_lt_of_le_one_of_lt (near_one hc ha).le hb)

private lemma near_inv {a : K} {c : ℝ} (hc : c ≤ 1) (ha : ‖a - 1‖ < c) : ‖a⁻¹ - 1‖ < c := by
  have h1 := near_one hc ha
  have h0 : a ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have : a⁻¹ - 1 = a⁻¹ * -(a - 1) := by field_simp; ring
  rw [this]; exact norm_mul_lt_of_le_one_of_lt (by rw [norm_inv, h1]; simp) (by rwa [norm_neg])

private lemma near_pow {a : K} {c : ℝ} (hc : c ≤ 1) (ha : ‖a - 1‖ < c) (n : ℕ) : ‖a ^ n - 1‖ < c := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans_lt ha
  | succ n ih => rw [pow_succ]; exact near_mul hc ih ha

private lemma near_zpow {a : K} {c : ℝ} (hc : c ≤ 1) (ha : ‖a - 1‖ < c) (n : ℤ) : ‖a ^ n - 1‖ < c := by
  cases n with
  | ofNat n => simpa using near_pow hc ha n
  | negSucc n => rw [zpow_negSucc]; exact near_inv hc (near_pow hc ha _)

omit [IsUltrametricDist K] in
private lemma prod_zpow_sum {q : K} (hq : q ≠ 0) (I : Finset ℕ) (b : ℕ → ℤ) :
    ∏ i ∈ I, q ^ b i = q ^ ∑ i ∈ I, b i := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hq]

private lemma third {z z' : K} {r : ℝ} (I : Finset ℕ) (x : ℕ → K) (b : ℕ → ℤ) (hr0 : 0 < r) (hr : r < 1)
    (hz : ‖z - 1‖ = r) (hz' : ‖z' - 1‖ = r) (hx : ∀ i ∈ I, ‖x i - 1‖ < r ^ 3) (hb : ∑ i ∈ I, b i = 0) :
    ‖∏ i ∈ I, ((z - x i) / (z' - x i)) ^ b i - 1‖ < r ^ 2 := by
  have hc : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr.le
  have key : ∀ v : K, ‖v - 1‖ = r → ∀ i ∈ I, ‖(v - x i) / (v - 1) - 1‖ < r ^ 2 := by
    intro v hv i hi
    have h0 : v - 1 ≠ 0 := by intro h; rw [h, norm_zero] at hv; exact hr0.ne hv
    rw [div_sub_one h0, norm_div, hv, div_lt_iff₀ hr0, ← pow_succ, ← norm_neg]
    rw [show -(v - x i - (v - 1)) = x i - 1 by ring]; exact hx i hi
  have h0 : z - 1 ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact hr0.ne hz
  have h0' : z' - 1 ≠ 0 := by intro h; rw [h, norm_zero] at hz'; exact hr0.ne hz'
  have : ∏ i ∈ I, ((z - x i) / (z' - x i)) ^ b i =
      (∏ i ∈ I, ((z - x i) / (z - 1) * ((z' - x i) / (z' - 1))⁻¹) ^ b i) * ∏ i ∈ I, ((z - 1) / (z' - 1)) ^ b i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_zpow]; congr 1
    rw [inv_div, div_eq_mul_inv _ (z' - x i), div_eq_mul_inv _ (z' - x i)]
    generalize (z' - x i)⁻¹ = s
    field_simp
  rw [this, prod_zpow_sum (div_ne_zero h0 h0'), hb, zpow_zero, mul_one]
  refine Finset.prod_induction _ (fun v : K => ‖v - 1‖ < r ^ 2) (fun _ _ => near_mul hc) (by simpa using pow_pos hr0 2) ?_
  intro i hi
  exact near_zpow hc (near_mul hc (key z hz i hi) (near_inv hc (key z' hz' i hi))) _

private lemma sq_near {y W : K} {R : ℝ} (hR : R < 1) (hW : ‖W‖ = R) (hy : ‖y - W‖ < R ^ 2) :
    ‖y‖ = R ∧ ‖y ^ 2 - W ^ 2‖ < R ^ 2 := by
  have hR0 : 0 ≤ R := hW ▸ norm_nonneg _
  have h1 : ‖y‖ = R := by
    have := eq_add hW (hy.trans_le (by nlinarith))
    simpa using this
  refine ⟨h1, ?_⟩
  rw [sq_sub_sq]
  exact norm_mul_lt_of_le_one_of_lt ((le_add h1.le hW.le).trans hR.le) hy
end

private lemma norm_nat {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

private lemma norm_unit {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (h : ¬ p ∣ n) : ‖(n : PadicAlgCl p)‖ = 1 := by
  rw [norm_nat, Padic.norm_natCast_eq_one_iff]; exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 h

theorem ratioDistanceFromOne_holds : RatioDistanceFromOne := by
  intro p hp k a t z z' r I x b hp2 hpa hr hz hz' hzz hpr ht hx hb
  have hn : p ^ k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  have hr0 : 0 < r := by
    rcases (hz ▸ norm_nonneg (z - 1) : 0 ≤ r).eq_or_lt with h | h
    · rw [← h, zero_pow (by omega)] at hpr; exact absurd hpr hp0.not_gt
    · exact h
  have ha : ‖(a : PadicAlgCl p)‖ = 1 := norm_unit fun h => hpa (h.mul_right _)
  have ha1 : ‖(a + 1 : PadicAlgCl p)‖ = 1 := by
    have := norm_unit (p := p) (n := a + 1) fun h => hpa (h.mul_left _)
    simpa using this
  have h2 : ‖(2 : PadicAlgCl p)‖ = 1 := by
    have := norm_unit (p := p) (n := 2) fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
    simpa using this
  have hh := third I x b hr0 hr hz hz' hx hb
  generalize ∏ i ∈ I, ((z - x i) / (z' - x i)) ^ b i = h at hh ⊢
  have fr : ∀ v : PadicAlgCl p, ‖v - 1‖ ≤ 1 → ‖v ^ p ^ k - 1 - (v - 1) ^ p ^ k‖ < r ^ (2 * p ^ k) := by
    intro v hv
    have := frob hp.out k hv
    rw [norm_nat, Padic.norm_p, add_sub_cancel] at this
    exact this.trans_lt hpr
  have hH : ‖h ^ p ^ k - 1‖ < r ^ (2 * p ^ k) := by
    have h1 : ‖(h - 1) ^ p ^ k‖ < r ^ (2 * p ^ k) := by
      rw [norm_pow, pow_mul]; exact pow_lt_pow_left₀ hh (norm_nonneg _) hn
    have := lt_add (fr h (hh.le.trans (pow_le_one₀ hr0.le hr.le))) h1
    simpa using this
  have f1 := fr z (hz.le.trans hr.le)
  have f2 := fr z' (hz'.le.trans hr.le)
  have hW : ‖(z - 1) ^ p ^ k‖ = r ^ p ^ k := by rw [norm_pow, hz]
  have hW' : ‖(z' - 1) ^ p ^ k‖ = r ^ p ^ k := by rw [norm_pow, hz']
  have hR : r ^ p ^ k < 1 := pow_lt_one₀ hr0.le hr hn
  have hR0 : 0 < r ^ p ^ k := pow_pos hr0 _
  rw [div_pow]
  simp only [pow_mul'] at hzz hH f1 f2 ⊢
  generalize r ^ p ^ k = R at *
  generalize (z - 1) ^ p ^ k = W at *
  generalize (z' - 1) ^ p ^ k = W' at *
  generalize z ^ p ^ k = Z at *
  generalize z' ^ p ^ k = Z' at *
  generalize h ^ p ^ k = H at *
  obtain ⟨y1, y2⟩ := sq_near hR hW f1
  obtain ⟨y1', y2'⟩ := sq_near hR hW' f2
  have yy : ‖(Z - 1) ^ 2 - (Z' - 1) ^ 2‖ = R ^ 2 := by
    rw [← eq_add hzz (lt_sub y2 y2')]; congr 1; ring
  have hda : ‖(1 - t) + a‖ < R := by
    rw [← norm_neg, show -(1 - t + a) = t - (a + 1) by ring]; exact ht
  have hd : ‖1 - t‖ = 1 := by
    have := eq_add (a := -(a : PadicAlgCl p)) (by rw [norm_neg, ha]) (hda.trans hR)
    rw [← this]; congr 1; ring
  have hd0 : 1 - t ≠ 0 := by intro h0; rw [h0] at hd; simp at hd
  have hA := ratio a (u := (Z - 1) / (1 - t)) (u' := (Z' - 1) / (1 - t)) hR0 hR
    (by rw [norm_div, hd, y1, div_one]) (by rw [norm_div, hd, y1', div_one])
    (by rw [div_pow, div_pow, ← sub_div, norm_div, norm_pow (1 - t), hd, yy]; simp) hd hda ha ha1 h2
  have e1 : ∀ V : PadicAlgCl p, 1 + (1 - t) * ((V - 1) / (1 - t)) = V := fun V => by field_simp; ring
  have e2 : ∀ V : PadicAlgCl p, 1 + (V - 1) / (1 - t) = (V - t) / (1 - t) := fun V => by field_simp; ring
  rw [e1, e1, e2, e2, mul_div_mul_comm, ← div_pow, div_div_div_cancel_right₀ hd0] at hA
  generalize Z / Z' * ((Z - t) / (Z' - t)) ^ a = A at hA ⊢
  have hA1 : ‖A‖ = 1 := near_one le_rfl (hA.trans_lt (by nlinarith))
  rw [← eq_add hA (norm_mul_lt_of_le_one_of_lt hA1.le hH)]; congr 1; ring
end ProPGrothendieck.AbsoluteGenusZero
