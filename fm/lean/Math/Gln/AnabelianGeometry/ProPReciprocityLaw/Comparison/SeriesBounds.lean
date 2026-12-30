import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Series
open MvPowerSeries

variable {σ τ K A : Type} [NormedField K]

variable (K) in
structure IsBound [CommRing A] [Algebra K A] (P : ℝ → A → Prop) : Prop where
  nonneg : ∀ {M x}, P M x → 0 ≤ M
  mono : ∀ {M N x}, P M x → M ≤ N → P N x
  one : P 1 1
  add : ∀ {M x y}, P M x → P M y → P M (x + y)
  mul : ∀ {M N x y}, P M x → P N y → P (M * N) (x * y)
  smul : ∀ {M x} (c : K), P M x → P (‖c‖ * M) (c • x)

variable (K A) in
theorem isBound_norm [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [NormOneClass A] : IsBound K fun M (x : A) => ‖x‖ ≤ M where
  nonneg h := (norm_nonneg _).trans h
  mono := le_trans
  one := norm_one.le
  add h k := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
  mul := norm_mul_le_of_le
  smul c h := by rw [norm_smul]; gcongr

theorem isBound_boundedBy [IsUltrametricDist K] : IsBound K (BoundedBy (σ := σ) (K := K)) where
  nonneg h := (norm_nonneg _).trans (h 0)
  mono h k d := (h d).trans k
  one d := by
    classical
    rw [coeff_one]
    split_ifs <;> simp
  add h k d := (isBound_norm K K).add (h d) (k d)
  mul h k d := by
    classical
    rw [coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨(0, d), by simp⟩
      fun _ _ => norm_mul_le_of_le (h _) (k _)
  smul c h d := (isBound_norm K K).smul c (h d)

namespace IsBound
variable [CommRing A] [Algebra K A] {P : ℝ → A → Prop} (hP : IsBound K P) {M N r : ℝ} {x y : A}
  {a b : σ → A}
include hP

theorem zero (hM : 0 ≤ M) : P M 0 := hP.mono (by simpa using hP.smul 0 hP.one) hM

theorem sub (hx : P M x) (hy : P M y) : P M (x - y) := by
  rw [sub_eq_add_neg]
  exact hP.add hx (by simpa using hP.smul (-1) hy)

theorem sum (hM : 0 ≤ M) {s : Finset σ} (ha : ∀ i ∈ s, P M (a i)) : P M (∑ i ∈ s, a i) :=
  Finset.sum_induction _ _ (fun _ _ => hP.add) (hP.zero hM) ha

theorem prod {M : σ → ℝ} (s : Finset σ) (ha : ∀ i, P (M i) (a i)) :
    P (∏ i ∈ s, M i) (∏ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => exact hP.one
  | cons i s hi ih => simpa only [Finset.prod_cons] using hP.mul (ha i) ih

theorem pow (hx : P M x) (n : ℕ) : P (M ^ n) (x ^ n) := by
  simpa using hP.prod (Finset.range n) fun _ => hx

theorem pow_of_one (hx : P 1 x) (n : ℕ) : P 1 (x ^ n) := by simpa using hP.pow hx n

theorem monomial [Fintype σ] (ha : ∀ i, P r (a i)) (d : σ →₀ ℕ) :
    P (r ^ d.degree) (∏ i, a i ^ d i) := by
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact hP.prod _ fun i => hP.pow (ha i) _

theorem monomial_of_one [Fintype σ] (ha : ∀ i, P 1 (a i)) (d : σ →₀ ℕ) :
    P 1 (∏ i, a i ^ d i) := by
  simpa using hP.monomial ha d

theorem smul_prod_sub_prod (hM : 0 ≤ M) (ha : ∀ i, P 1 (a i)) (hb : ∀ i, P 1 (b i)) (c : K)
    (hab : ∀ i, P M (c • (a i - b i))) (s : Finset σ) :
    P M (c • (∏ i ∈ s, a i - ∏ i ∈ s, b i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hP.zero hM
  | cons i s hi ih =>
    have h₁ := hP.mul (ha i) ih
    have h₂ := hP.mul (hP.prod s hb) (hab i)
    rw [Finset.prod_const_one] at h₂
    convert hP.add h₁ h₂ using 1
    · rw [one_mul]
    · simp only [Finset.prod_cons, Algebra.smul_def]
      ring

theorem pow_sub_pow (hx : P 1 x) (hy : P 1 y) (hxy : P r (x - y)) (n : ℕ) :
    P r (x ^ n - y ^ n) := by
  simpa using hP.smul_prod_sub_prod (hP.nonneg hxy) (fun _ => hx) (fun _ => hy) 1
    (fun _ => by simpa using hxy) (Finset.range n)

theorem pow_sub_pow_le_norm [IsUltrametricDist K] (hN : 0 ≤ N)
    (hr : ∀ k : ℕ, r ^ (k + 1) ≤ N * ‖(k + 1 : K)‖) (hy : P 1 y) (hxy : P r (x - y)) (n : ℕ) :
    P (N * ‖(n : K)‖) (x ^ n - y ^ n) := by
  obtain _ | n := n
  · simpa using hP.zero le_rfl
  have e : x ^ (n + 1) - y ^ (n + 1) = ∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : K) • ((x - y) ^ (k + 1) * y ^ (n - k)) := by
    conv_lhs => rw [← sub_add_cancel x y, add_pow, Finset.sum_range_succ']
    simp [Algebra.smul_def, mul_comm]
  rw [e]
  refine hP.sum (by positivity) fun k _ =>
    hP.mono (hP.smul _ (hP.mul (hP.pow hxy _) (hP.pow_of_one hy _))) ?_
  have hk : ‖((n + 1).choose (k + 1) : K)‖ * ‖(k + 1 : K)‖ ≤ ‖((n + 1 : ℕ) : K)‖ := by
    rw [← norm_mul, ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul,
      norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)
  grw [mul_one, hr k, mul_left_comm, hk]

end IsBound

section padic
variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {r : ℝ}
include p

theorem one_le_mul_norm_natCast {n : ℕ} (hn : n ≠ 0) : 1 ≤ n * ‖(n : K)‖ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 hn), Padic.valuation_natCast, zpow_neg,
    zpow_natCast, le_mul_inv_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd

variable (K) in
theorem exists_pow_le_mul_norm (h0 : 0 ≤ r) (hr : r < 1) :
    ∃ N, 0 ≤ N ∧ ∀ k : ℕ, r ^ (k + 1) ≤ N * ‖(k + 1 : K)‖ := by
  obtain ⟨N, hN⟩ := (tendsto_self_mul_const_pow_of_lt_one h0 hr).bddAbove_range
  have h (k : ℕ) : k * r ^ k ≤ N := hN ⟨k, rfl⟩
  refine ⟨N, by simpa using h 0, fun k => ?_⟩
  grw [← h (k + 1), mul_right_comm, ← Nat.cast_add_one,
    ← one_le_mul_norm_natCast p k.add_one_ne_zero, one_mul]

theorem IsBound.exists_term_sub_term [IsUltrametricDist K] [Fintype σ] [CommRing A] [Algebra K A]
    {P : ℝ → A → Prop} (hP : IsBound K P) {f : MvPowerSeries σ K}
    (hf : ∀ i, IsBounded (pderiv i f)) (hr : r < 1) :
    ∃ M, ∀ a b : σ → A, (∀ i, P 1 (a i)) → (∀ i, P r (a i - b i)) →
      ∀ d, P M (coeff d f • (∏ i, a i ^ d i - ∏ i, b i ^ d i)) := by
  obtain ⟨N, hN, hk⟩ := exists_pow_le_mul_norm K p (le_max_right r 0) (max_lt hr one_pos)
  choose M hM using hf
  obtain ⟨L, hL, hML⟩ := (Set.finite_range M).bddAbove.exists_ge 0
  refine ⟨N * L, fun a b ha hab d => ?_⟩
  have hb (i : σ) : P 1 (b i) := by simpa using hP.sub (ha i) (hP.mono (hab i) hr.le)
  refine hP.smul_prod_sub_prod (by positivity) (fun i => hP.pow_of_one (ha i) _)
    (fun i => hP.pow_of_one (hb i) _) _ (fun i => ?_) _
  have hd : ‖coeff d f‖ * ‖(d i : K)‖ ≤ L := by
    by_cases hi : d i = 0
    · simpa [hi] using hL
    obtain ⟨e, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    simpa [coeff_pderiv] using (hM i e).trans (hML _ ⟨i, rfl⟩)
  refine hP.mono
    (hP.smul _ (hP.pow_sub_pow_le_norm hN hk (hb i) (hP.mono (hab i) (le_max_left _ _)) _)) ?_
  grw [mul_left_comm, hd]

end padic

theorem exists_eq_mul_self {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) : ∃ s, 0 ≤ s ∧ s < 1 ∧ r = s * s :=
  ⟨√r, r.sqrt_nonneg, by simpa using Real.sqrt_lt_sqrt h0 hr, (Real.mul_self_sqrt h0).symm⟩

theorem norm_sum_mul_le [IsUltrametricDist K] {s : Finset σ} (hs : s.Nonempty) {x : σ → K}
    {t M : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, ‖x i‖ * t ≤ M) : ‖∑ i ∈ s, x i‖ * t ≤ M := by
  obtain ⟨i, hi, hx⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs x
  grw [hx, h i hi]

variable [Fintype σ]

variable (σ) in
theorem summable_pow_degree {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) :
    Summable fun d : σ →₀ ℕ => r ^ d.degree := by
  classical
  have h : Summable fun d : σ → ℕ => ∏ i, r ^ d i := by
    refine summable_of_sum_le (c := ∏ _i : σ, ∑' k : ℕ, r ^ k) (fun d => by positivity) fun s => ?_
    calc ∑ d ∈ s, ∏ i, r ^ d i
        ≤ ∑ d ∈ Fintype.piFinset fun i => s.image (· i), ∏ i, r ^ d i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hd)
            fun _ _ _ => by positivity
      _ = ∏ i, ∑ k ∈ s.image (· i), r ^ k := (Finset.prod_univ_sum _ _).symm
      _ ≤ _ := by
          gcongr with i
          exact (summable_geometric_of_lt_one h0 hr).sum_le_tsum _ fun _ _ => by positivity
  refine (h.comp_injective (DFunLike.coe_injective (F := σ →₀ ℕ))).congr fun d => ?_
  simp [Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]

theorem summable_norm_coeff_mul_pow {f : MvPowerSeries σ K} (hf : IsConvergent f) {r : ℝ}
    (h0 : 0 ≤ r) (hr : r < 1) : Summable fun d : σ →₀ ℕ => ‖coeff d f‖ * r ^ d.degree := by
  obtain ⟨s, hs0, hs, rfl⟩ := exists_eq_mul_self h0 hr
  obtain ⟨M, hM⟩ := hf s hs0 hs
  refine ((summable_pow_degree σ hs0 hs).mul_left M).of_nonneg_of_le (fun d => by positivity)
    fun d => ?_
  grw [mul_pow, ← mul_assoc, hM d]

section norm
variable [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [NormOneClass A] {a : σ → A}

theorem norm_term_le {r : ℝ} (ha : ‖a‖ ≤ r) (c : K) (d : σ →₀ ℕ) :
    ‖c • ∏ i, a i ^ d i‖ ≤ ‖c‖ * r ^ d.degree :=
  (isBound_norm K A).smul c
    ((isBound_norm K A).monomial (fun i => (norm_le_pi_norm a i).trans ha) d)

theorem summable_norm_term {f : MvPowerSeries σ K} (hf : IsConvergent f) (ha : ‖a‖ < 1) :
    Summable fun d : σ →₀ ℕ => ‖coeff d f • ∏ i, a i ^ d i‖ :=
  (summable_norm_coeff_mul_pow hf (norm_nonneg a) ha).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun _ => norm_term_le le_rfl _ _

end norm

variable (σ) in
def exponents (n : ℕ) : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le n).toFinset

@[simp]
theorem mem_exponents {n : ℕ} {d : σ →₀ ℕ} : d ∈ exponents σ n ↔ d.degree ≤ n := by
  simp [exponents]

theorem exponents_nonempty (n : ℕ) : (exponents σ n).Nonempty := ⟨0, by simp⟩

variable {F : σ → MvPowerSeries τ K} (h0 : ∀ i, constantCoeff (F i) = 0)
include h0

theorem coeff_prod_pow_eq_zero {d : σ →₀ ℕ} {e : τ →₀ ℕ} (h : e.degree < d.degree) :
    coeff e (∏ i, F i ^ d i) = 0 := by
  refine coeff_of_lt_order ((Nat.cast_lt.2 h).trans_le (le_trans ?_ (le_order_prod _ _)))
  rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (h0 i)

theorem coeff_subst_eq_sum (f : MvPowerSeries σ K) (e : τ →₀ ℕ) :
    coeff e (subst F f) = ∑ d ∈ exponents σ e.degree, coeff d f * coeff e (∏ i, F i ^ d i) := by
  simp only [coeff_subst (hasSubst_of_constantCoeff_zero h0), Finsupp.prod_pow, smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun d hd => ?_)
  rw [coeff_prod_pow_eq_zero h0 (by simpa using hd), mul_zero]

theorem hasSum_coeff_subst (f : MvPowerSeries σ K) (e : τ →₀ ℕ) :
    HasSum (fun d : σ →₀ ℕ => coeff d f * coeff e (∏ i, F i ^ d i)) (coeff e (subst F f)) := by
  rw [coeff_subst_eq_sum h0]
  exact hasSum_sum_of_ne_finset_zero fun d hd => by
    rw [coeff_prod_pow_eq_zero h0 (by simpa using hd), mul_zero]

end MainClauses.AnabelianReciprocity.ProP.Comparison.Series
