import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Topology
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.C (val_mul_lt_of_le_one_of_lt val_prime_eq_norm val_sum_pow_sub_sum_pow_le)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {u s a b G : F} {η η' ϱ : Qb p}
theorem deriv_div_deriv_mem_and_abv_le (h : IsSmoothWithCoordinate v D L u) (m : a ∈ L) : D a / D u ∈ L ∧ v (D a / D u) ≤ v a :=
  ⟨div_mem (h.2.2.2.2 a m).1 (h.2.2.2.2 u h.1.1).1, by rw [map_div₀, div_le_iff₀ (v.pos h.2.2.2.1)]; exact (h.2.2.2.2 a m).2⟩
theorem abv_deriv_div_sub_deriv_div_lt_one (h : IsSmoothWithCoordinate v D L u) (m : a ∈ L) (n : b ∈ L) (k : v (a - b) < 1) : v (D a / D u - D b / D u) < 1 := by
  have := (deriv_div_deriv_mem_and_abv_le h (sub_mem m n)).2.trans_lt k
  rwa [map_sub, sub_div] at this
theorem coeff_eq_of_hasSum_eq_on_unit_disc₂ {c d : ℕ → ℂ_[p]} (h : ∀ x : ℂ_[p], ‖x‖ < 1 → ∃ y, HasSum (fun n => c n * x ^ n) y ∧ HasSum (fun n => d n * x ^ n) y) : c = d := by
  refine sub_eq_zero.1 ((FormalMultilinearSeries.ofScalars_series_eq_zero ℂ_[p]).1 (HasFPowerSeriesAt.eq_zero (x := 0) (hasFPowerSeriesAt_iff.2 ?_)))
  filter_upwards [Metric.ball_mem_nhds 0 one_pos] with x o
  obtain ⟨y, a, b⟩ := h x (by simpa using o)
  simpa [mul_sub, mul_comm] using a.sub b
theorem hasSum_inv_add_pow_succ {ω : Qb p} (h : ‖ω‖ = 1) (κ : ℕ) {x : ℂ_[p]} (l : ‖x‖ < 1) : HasSum (fun n => (T.R.NegativePowerCoeff ω (κ + 1) n : ℂ_[p]) * x ^ n) ((ω + x)⁻¹ ^ (κ + 1)) := by
  have n : ‖algebraMap _ ℂ_[p] ω‖ = 1 := (PadicComplex.norm_extends p ω).trans h
  have o := norm_ne_zero_iff.1 (n ▸ one_ne_zero)
  convert (hasSum_choose_mul_geometric_of_norm_lt_one κ (r := -x / algebraMap _ _ ω) (by rwa [norm_div, n, div_one, norm_neg])).mul_left ((algebraMap _ ℂ_[p] ω)⁻¹ ^ (κ + 1)) using 1
  · funext m
    rw [T.R.NegativePowerCoeff, Ring.choose_neg, show ((κ + 1 : ℕ) : ℤ) + m - 1 = (m + κ : ℕ) by push_cast; ring, Ring.choose_natCast, Nat.choose_symm_add, Units.smul_def, Int.coe_negOnePow_natCast, PadicComplex.coe_eq, div_eq_mul_inv, mul_pow, neg_pow x]
    simp only [map_mul, map_pow, map_inv₀, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, map_neg, map_one, map_natCast]
    ring
  · rw [PadicComplex.coe_eq, one_div, ← inv_pow, ← mul_pow, ← mul_inv, mul_sub, mul_div_cancel₀ _ o, mul_one, sub_neg_eq_add]
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include na
omit [Algebra (Qb p) F] in
theorem abv_add_pow_prime_pow_sub_le (h : v a ≤ 1) (k : v b ≤ 1) (n : ℕ) : v ((a + b) ^ p ^ n - a ^ p ^ n - b ^ p ^ n) ≤ v p := by
  obtain ⟨c, e⟩ := exists_add_pow_prime_pow_eq hp.out (⟨a, h⟩ : integralElementsSubring₂ na) ⟨b, k⟩ n
  rw [show (a + b) ^ p ^ n = a ^ p ^ n + b ^ p ^ n + p * a * b * c from congrArg Subtype.val e, show ∀ x y z : F, x + y + z - x - y = z from fun _ _ _ => by ring, mul_assoc, mul_assoc, v.map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) ((integralElementsSubring₂ na).mul_mem h (mul_mem k c.2))
include vc
theorem abv_sub_lt_one_of_prime_pow_sub_lt_one (h : v a ≤ 1) (k : v b ≤ 1) {n : ℕ} (e : v (a ^ p ^ n - b ^ p ^ n) < 1) : v (a - b) < 1 := by
  have := abv_sub_lt_of_lt_of_lt na e ((abv_add_pow_prime_pow_sub_le na k (abv_sub_le_of_le_of_le na h k) n).trans_lt (val_prime_eq_norm vc ▸ AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂))
  rw [add_sub_cancel, sub_sub_cancel, map_pow] at this
  exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
theorem abv_sub_pow_and_abv_deriv_le_level_down (h0 : ϱ ≠ 0) (h1 : ‖ϱ‖ ≤ 1) (vu : v u ≤ 1) (e : s = 1 + (ϱ ^ p)⁻¹ • ((1 + ϱ • (u - 1)) ^ p - 1)) : v (s - u ^ p) ≤ v p / ‖ϱ ^ p‖ ∧ v (D s) ≤ v p / ‖ϱ ^ p‖ * v (D u) := by
  have o := pow_ne_zero p h0
  have t := abv_sub_le_of_le_of_le na vu v.map_one.le
  have x : v (ϱ • (u - 1)) ≤ 1 := by rw [abv_smul_eq_norm_mul vc]; exact mul_le_one₀ h1 (v.nonneg _) t
  constructor
  · have a1 := (abv_add_pow_sub_pow_sub_pow_le_abv_prime na hp.out v.map_one.le t).trans (le_div_self (v.nonneg _) (norm_pos_iff.2 o) (norm_pow ϱ p ▸ pow_le_one₀ (norm_nonneg _) h1))
    have a2 : v ((ϱ ^ p)⁻¹ • ((1 + ϱ • (u - 1)) ^ p - 1 ^ p - (ϱ • (u - 1)) ^ p)) ≤ v p / ‖ϱ ^ p‖ := by
      rw [abv_smul_eq_norm_mul vc, norm_inv, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (abv_add_pow_sub_pow_sub_pow_le_abv_prime na hp.out v.map_one.le x) (by positivity)
    convert abv_sub_le_of_le_of_le na a2 a1 using 2
    rw [e, smul_sub _ _ (_ ^ p), smul_pow, inv_smul_smul₀ o, one_pow, add_sub_cancel]
    ring
  · simp only [e, map_add, map_sub, D.map_one_eq_zero, D.map_smul, D.leibniz_pow, zero_add, sub_zero, nsmul_eq_mul, smul_eq_mul]
    rw [abv_smul_eq_norm_mul vc, norm_inv, div_eq_inv_mul, map_mul, map_mul, abv_smul_eq_norm_mul vc, mul_assoc]
    gcongr
    exact mul_le_of_le_one_left (by positivity) ((integralElementsSubring₂ na).pow_mem (abv_add_le_of_le_of_le na v.map_one.le x) _) |>.trans (mul_le_of_le_one_left (v.nonneg _) h1)
theorem exists_approx_pth_root_level_up (p2 : p ≠ 2) (h : IsSmoothWithCoordinate v D L s) (h' : IsSmoothWithCoordinate v D L' u) (le : L ≤ L') {r : ℝ} (r0 : v p ≤ r) (r1 : r < 1) (e1 : v (s - u ^ p) ≤ r) (e2 : v (D s) ≤ r * v (D u)) (lG : G ∈ L) (vG : v G ≤ 1) :
    ∃ b ∈ L', v b ≤ 1 ∧ v (G - b ^ p) ≤ r ∧ v ((D b / D u) ^ p - D G / D s) < 1 := by
  obtain ⟨s1, s2⟩ := s0_holds p F v D L p2 na vc _ h
  obtain ⟨b, e⟩ := (s2 G lG).1
  have vp := r0.trans_lt r1
  replace e := e.trans (mul_le_of_le_one_left (v.nonneg _) vG)
  have vb : ∀ i, v (b i) ≤ 1 := fun i => (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ((s1 b i).trans (by simpa using abv_sub_le_of_le_of_le na vG (e.trans vp.le)))
  have q := abv_deriv_div_sub_deriv_div_lt_one h lG (sum_mem fun i _ => mul_mem (pow_mem h.1.1 _) (pow_mem (b i).2 _)) (e.trans_lt vp)
  have vf : ∀ i : Fin p, v (u ^ i.1 * b i) ≤ 1 := fun i => (integralElementsSubring₂ na).mul_mem (pow_mem h'.1.2.1 _) (vb i)
  have mf : ∀ i : Fin p, u ^ i.1 * b i ∈ L' := fun i => mul_mem (pow_mem h'.1.1 _) (le (b i).2)
  have d0 := h'.2.2.2.1
  have d1 := h.2.2.2.1
  have g : ∀ m, v (s ^ m - (u ^ p) ^ m) ≤ r := fun m => (abv_pow_sub_pow_le_abv_sub na h.1.2.1 ((integralElementsSubring₂ na).pow_mem h'.1.2.1 p) m).trans e1
  have e3 : v (∑ i, s ^ i.1 * (b i).1 ^ p - ∑ i, (u ^ i.1 * b i) ^ p) ≤ r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (v · ≤ r) (fun _ _ => abv_add_le_of_le_of_le na) (v.map_zero.trans_le ((v.nonneg _).trans r0)) fun i _ => ?_
    rw [mul_pow, pow_right_comm, ← sub_mul, map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) ((integralElementsSubring₂ na).pow_mem (vb i) p)).trans (g _)
  have k : ∀ i : Fin p, v ((D (u ^ i.1 * b i) / D u) ^ p - D (s ^ i.1 * (b i).1 ^ p) / D s) < 1 := fun i => by
    have k1 : v (D (u ^ i.1 * b i) / D u - i.1 * (u ^ (i.1 - 1) * b i)) < 1 := by
      convert val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).pow_mem h'.1.2.1 i.1) (b := D (b i) / D u) (r := 1) (by
        rw [map_div₀, div_lt_one (v.pos d0)]
        exact (((h.2.2.2.2 _ (b i).2).2.trans (mul_le_of_le_one_left (v.nonneg _) (vb i))).trans e2).trans_lt (mul_lt_of_lt_one_left (v.pos d0) r1)) using 2
      simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
      field
    obtain ⟨c, hr⟩ := Int.prime_dvd_pow_self_sub hp.out i.1
    replace hr : (i.1 : F) ^ p - i.1 = p * c := by exact_mod_cast congrArg (Int.cast : ℤ → F) hr
    have k3 : v (u ^ (i.1 - 1) * b i) ≤ 1 := (integralElementsSubring₂ na).mul_mem (pow_mem h'.1.2.1 _) (vb i)
    convert abv_sub_lt_of_lt_of_lt na (abv_sub_lt_of_lt_of_lt na (abv_add_lt_of_lt_of_lt na ((abv_pow_sub_pow_le_abv_sub na ((deriv_div_deriv_mem_and_abv_le h' (mf i)).2.trans (vf i)) ((integralElementsSubring₂ na).mul_mem (natCast_mem _ _) k3) p).trans_lt k1) (val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).mul_mem (pow_mem k3 p) (intCast_mem _ c)) vp))
      (val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).mul_mem (natCast_mem _ i.1) (pow_mem (vb i) p)) ((g (i.1 - 1)).trans_lt r1)))
      (val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).mul_mem (mul_mem (pow_mem h.1.2.1 i.1) (pow_mem (vb i) (p - 1))) ((deriv_div_deriv_mem_and_abv_le h (b i).2).2.trans (vb i))) vp) using 2
    rw [show D (s ^ i.1 * (b i).1 ^ p) / D s = i.1 * (b i).1 ^ p * s ^ (i.1 - 1) + s ^ i.1 * (b i).1 ^ (p - 1) * (D (b i) / D s) * p by
      simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul]; field, mul_pow, mul_pow, pow_right_comm u p]
    linear_combination (u ^ (i.1 - 1)) ^ p * (b i).1 ^ p * hr
  refine ⟨_, sum_mem fun i _ => mf i, (integralElementsSubring₂ na).sum_mem fun i _ => vf i, by simpa using abv_sub_le_of_le_of_le na (abv_add_le_of_le_of_le na (e.trans r0) e3) ((val_sum_pow_sub_sum_pow_le na Finset.univ _ vf).trans r0), ?_⟩
  have := abv_sub_lt_of_lt_of_lt na (abv_add_lt_of_lt_of_lt na ((val_sum_pow_sub_sum_pow_le na Finset.univ _ fun i => (deriv_div_deriv_mem_and_abv_le h' (mf i)).2.trans (vf i)).trans_lt vp)
    (Finset.sum_induction _ (v · < 1) (fun _ _ => abv_add_lt_of_lt_of_lt na) (by simp) fun i (_ : i ∈ Finset.univ) => k i)) q
  simp only [map_sum, Finset.sum_div, Finset.sum_sub_distrib] at this ⊢
  convert this using 2
  ring
theorem abv_kummer_normal_form_sub_lt_one (h0 : η ≠ 0) (h1 : ‖η‖ < 1) (e' : η' ^ p = -(p * η)) (va : v a ≤ 1) (q : v (G - a ^ p) * ‖η‖ ^ (p - 1) < v p) :
    v (η • a) < 1 ∧ v ((η' ^ p)⁻¹ • ((1 + η ^ p • G) / (1 + η • a) ^ p - 1) - a) < 1 := by
  have v1 : v (algebraMap _ F η) < 1 := vc η ▸ h1
  have x1 : v (η • a) < 1 := by rw [Algebra.smul_def, mul_comm]; exact val_mul_lt_of_le_one_of_lt va v1
  have x2 : v (1 + η • a) = 1 := (abv_eq_of_abv_sub_lt₂ na (by simpa using x1)).trans v.map_one
  have p0 : (p : F) ≠ 0 := v.ne_zero_iff.1 (by rw [val_prime_eq_norm vc]; simpa using hp.out.ne_zero)
  obtain ⟨c, c1, c2⟩ := exists_one_add_pow_prime_eq₂ na hp.out x1.le
  have g := (abv_pow_sub_pow_le_abv_sub na x2.le v.map_one.le p).trans_lt (by simpa using x1)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hp.out.two_le
  refine ⟨x1, lt_of_eq_of_lt (congrArg v ?_) (val_mul_lt_of_le_one_of_lt (a := ((1 + η • a) ^ p)⁻¹) (by simp [x2]) (abv_sub_lt_of_lt_of_lt na (abv_sub_lt_of_lt_of_lt na (val_mul_lt_of_le_one_of_lt ((integralElementsSubring₂ na).mul_mem va c1) x1)
    (show v ((G - a ^ p) / p * algebraMap _ F η ^ n * algebraMap _ F η) < 1 by
      rwa [mul_assoc, ← pow_succ, div_mul_eq_mul_div, map_div₀, div_lt_one (v.pos p0), map_mul, map_pow, vc, show n + 1 = p - 1 by omega])) (val_mul_lt_of_le_one_of_lt va g)))⟩
  have := pow_ne_zero p (v.ne_zero_iff.1 (x2 ▸ one_ne_zero))
  have := (map_ne_zero (algebraMap _ F)).2 h0
  generalize (1 + η • a) ^ p = w at *
  rw [e', one_pow]
  simp only [Algebra.smul_def, map_inv₀, map_neg, map_mul, map_pow, map_natCast, mul_pow] at c2 ⊢
  generalize algebraMap _ F η = e at *
  rw [show e ^ p = e ^ n * e * e by rw [hn]; ring] at c2 ⊢
  field_simp
  linear_combination c2
end ProPGrothendieck.CurveTowers.T.L
