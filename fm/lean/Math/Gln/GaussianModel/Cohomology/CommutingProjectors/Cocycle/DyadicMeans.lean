import Mathlib
noncomputable section
namespace GaussianCohomology.Spin.Cocycle
open Function Filter Topology MeasureTheory Finset
open scoped BigOperators
variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : ℕ → ℝ} {x y c κ b : ℝ}

def dyadicBlock (k : ℕ) : Finset ℕ := Ico (2 ^ k) (2 * 2 ^ k)

@[simp] theorem dyadicBlock_nonempty (k) : (dyadicBlock k).Nonempty := by simp [dyadicBlock]

theorem lt_of_mem_dyadicBlock {j k} (h : j ∈ dyadicBlock k) : k < j := Nat.lt_two_pow_self.trans_le (mem_Ico.1 h).1

def HasMean (f : ℕ → ℝ) (x : ℝ) : Prop := Tendsto (fun k => 𝔼 j ∈ dyadicBlock k, f j) atTop (𝓝 x)

namespace HasMean

theorem const (x) : HasMean (fun _ => x) x := by simp [HasMean]

theorem add (h : HasMean f x) (k : HasMean g y) : HasMean (fun j => f j + g j) (x + y) := by
  simpa [HasMean, expect_add_distrib] using Tendsto.add h k

theorem sub (h : HasMean f x) (k : HasMean g y) : HasMean (fun j => f j - g j) (x - y) := by
  simpa [HasMean, expect_sub_distrib] using Tendsto.sub h k

theorem mul (h : HasMean f x) (c) : HasMean (c * f ·) (c * x) := by simpa [HasMean, mul_expect] using h.const_mul c

theorem sum (s : Finset ι) {f : ι → ℕ → ℝ} {x : ι → ℝ} (h : ∀ i, HasMean (f i) (x i)) : HasMean (∑ i ∈ s, f i ·) (∑ i ∈ s, x i) := by
  simpa [HasMean, expect_sum_comm] using tendsto_finsetSum s fun i _ => h i

theorem congr (h : HasMean f x) (e : ∀ᶠ j in atTop, f j = g j) : HasMean g x :=
  h.congr' <| (eventually_forall_ge_atTop.2 e).mono fun _ e => expect_congr rfl fun j m => e j (lt_of_mem_dyadicBlock m).le

theorem eq (h : HasMean f x) (e : ∀ᶠ j in atTop, f j = y) : x = y := tendsto_nhds_unique (h.congr e) (const y)

theorem nonneg (h : HasMean f x) (p : ∀ j, 0 ≤ f j) : 0 ≤ x := ge_of_tendsto' h fun _ => expect_nonneg fun j _ => p j

end HasMean

structure Bdd (μ : Measure Ω) (F : Ω → ℝ) : Prop where
  meas : AEStronglyMeasurable F μ
  le : ∀ᵐ ω ∂μ, |F ω| ≤ 1

variable {F G L : Ω → ℝ} {Z : ℕ → Ω → ℝ}

theorem Bdd.one : Bdd μ fun _ => 1 := ⟨by fun_prop, by simp⟩

theorem Bdd.mul (h : Bdd μ F) (k : Bdd μ G) : Bdd μ fun ω => F ω * G ω :=
  ⟨h.1.mul k.1, by filter_upwards [h.2, k.2] with ω a b; grw [abs_mul, a, b, one_mul]⟩

theorem Bdd.mean (h : ∀ j, Bdd μ (Z j)) (k) : Bdd μ fun ω => 𝔼 j ∈ dyadicBlock k, Z j ω :=
  ⟨by have := fun j => (h j).1; simp only [expect_eq_sum_div_card, div_eq_mul_inv]; fun_prop,
    (ae_all_iff.2 fun j => (h j).2).mono fun _ l => (abs_expect_le ..).trans (expect_le (by simp) fun j _ => l j)⟩

structure Lim (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (L : Ω → ℝ) : Prop where
  terms (j) : Bdd μ (Z j)
  ae : ∀ᵐ ω ∂μ, HasMean (Z · ω) (L ω)

theorem Lim.bdd (h : Lim μ Z L) : Bdd μ L := ⟨aestronglyMeasurable_of_tendsto_ae _ (fun k => (Bdd.mean h.1 k).1) h.2, by
  filter_upwards [h.2, ae_all_iff.2 fun k => (Bdd.mean h.1 k).2] with ω t l using le_of_tendsto' t.abs l⟩

variable [IsProbabilityMeasure μ]

theorem Bdd.integrable (h : Bdd μ F) : Integrable F μ := .of_bound h.1 1 h.2

theorem integral_mean (h : ∀ j, Bdd μ (Z j)) (f : Bdd μ F) (k) :
    ∫ ω, (𝔼 j ∈ dyadicBlock k, Z j ω) * F ω ∂μ = 𝔼 j ∈ dyadicBlock k, ∫ ω, F ω * Z j ω ∂μ := by
  simp only [mul_comm _ (F _), mul_expect]
  simp only [expect_eq_sum_div_card, integral_div, integral_finsetSum _ fun j _ => (f.mul (h j)).integrable]

theorem Lim.integral (h : Lim μ Z L) (f : Bdd μ F) (e : ∀ᶠ j in atTop, ∫ ω, F ω * Z j ω ∂μ = c) : ∫ ω, L ω * F ω ∂μ = c := by
  have m k := (Bdd.mean h.1 k).mul f
  exact HasMean.eq ((tendsto_integral_of_dominated_convergence _ (fun k => (m k).1) (integrable_const 1) (fun k => (m k).2)
    (h.2.mono fun ω t => t.mul_const (F ω))).congr (integral_mean h.1 f)) e

theorem exists_lim (h : ∀ j, Bdd μ (Z j)) {p : ℕ → Prop} (ev : ∀ᶠ j in atTop, p j) (e : ∀ i j, p i → p j → i ≠ j → ∫ ω, Z i ω * Z j ω ∂μ = c) :
    ∃ L, Lim μ Z L ∧ ∫ ω, L ω * L ω ∂μ = c := by
  let m k ω := 𝔼 j ∈ dyadicBlock k, Z j ω
  have b k : Bdd μ (m k) := .mean h k
  have I k l : ∫ ω, m k ω * m l ω ∂μ = 𝔼 i ∈ dyadicBlock k, 𝔼 j ∈ dyadicBlock l, ∫ ω, Z i ω * Z j ω ∂μ :=
    (integral_mean h (b l) k).trans (expect_congr rfl fun i _ => integral_mean h (h i) l)
  have ev' : ∀ᶠ k in atTop, ∀ j ∈ dyadicBlock k, p j := (eventually_forall_ge_atTop.2 ev).mono fun _ e j m => e j (lt_of_mem_dyadicBlock m).le
  have sq {k} (q : ∀ j ∈ dyadicBlock k, p j) : ∫ ω, m k ω * m k ω ∂μ ≤ c + (1 - c) / 2 ^ k := by
    refine (I k k).trans_le (expect_le (by simp) fun i a => (expect_le_expect (g := fun j => c + if i = j then 1 - c else 0) fun j a' => ?_).trans ?_)
    · split_ifs with n
      · simpa using integral_mono_ae ((h i).mul (h j)).integrable (integrable_const 1) (((h i).mul (h j)).2.mono fun _ => le_of_abs_le)
      · simp [e i j (q i a) (q j a') n]
    · rw [expect_add_distrib, expect_const (by simp), expect_eq_sum_div_card, sum_ite_eq, ite_eq_left a]; simp [dyadicBlock, two_mul]
  have i k : Integrable (fun ω => m k ω - m (k + 1) ω) μ := (b _).integrable.sub (b _).integrable
  have s : Summable fun k => ∫ ω, ‖m k ω - m (k + 1) ω‖ ∂μ := by
    refine .of_norm_bounded_eventually_nat (((summable_geometric_of_lt_one (r := 3 / 2 / 2) (by norm_num) (by norm_num)).mul_left (3 / 2 * (1 - c))).add
      (summable_geometric_of_lt_one (r := (3 / 2)⁻¹) (by norm_num) (by norm_num))) ?_
    filter_upwards [ev', (tendsto_add_atTop_nat 1).eventually ev'] with k q q'
    have j k l := ((b k).mul (b l)).integrable
    have x : ∫ ω, m k ω * m (k + 1) ω ∂μ = c := by
      rw [I, expect_congr rfl fun i a => expect_congr rfl fun j a' => e i j (q i a) (q' j a') (by simp [dyadicBlock] at a a'; omega)]; simp
    rw [Real.norm_of_nonneg (by positivity), div_pow _ (2 : ℝ), inv_pow]
    have t : (0 : ℝ) < (3 / 2) ^ k := by positivity
    generalize (3 / 2 : ℝ) ^ k = r at t
    have j₁ := j k k; have j₂ := j (k + 1) (k + 1); have j₃ := (j k (k + 1)).const_mul 2
    have j₄ := ((j₁.fun_add j₂).sub' j₃).const_mul r
    refine (integral_mono (i k).norm (j₄.fun_add (integrable_const r⁻¹)) fun ω => ?_).trans ?_
    · dsimp; field_simp
      nlinarith [sq_nonneg (r * |m k ω - m (k + 1) ω| - 1), sq_abs (m k ω - m (k + 1) ω), abs_nonneg (m k ω - m (k + 1) ω)]
    · grw [integral_add j₄ (integrable_const _), integral_const_mul, integral_sub (j₁.fun_add j₂) j₃, integral_add j₁ j₂, integral_const_mul, x, sq q, sq q']
      simp only [integral_const, probReal_univ, one_smul]; apply le_of_eq; ring
  have l : Lim μ Z fun ω => limUnder atTop (m · ω) := by
    refine ⟨h, (summable_norm_of_tsum_eLpNorm_ne_top (f := fun k ω => m k ω - m (k + 1) ω) le_rfl ?_).mono fun ω s =>
      (cauchySeq_of_summable_dist (f := (m · ω)) s).tendsto_limUnder⟩
    convert s.tsum_ofReal_ne_top with k
    rw [ofReal_integral_norm_eq_lintegral_enorm (i k), eLpNorm_one_eq_lintegral_enorm (i k).1]
  exact ⟨_, l, l.integral l.bdd (ev.mono fun i q => l.integral (h i) ((ev.and (eventually_ne_atTop i)).mono fun j r => e i j q r.1 r.2.symm))⟩

theorem Bdd.ae_eq (l : Bdd μ L) (f : Bdd μ F) (r : ℝ) (e : ∫ ω, L ω * L ω ∂μ - 2 * r * ∫ ω, L ω * F ω ∂μ + r ^ 2 * ∫ ω, F ω * F ω ∂μ = 0) :
    ∀ᵐ ω ∂μ, L ω = r * F ω := by
  have i := (l.mul l).integrable; have j := (l.mul f).integrable.const_mul (2 * r); have k := (f.mul f).integrable.const_mul (r ^ 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i j, ← integral_add (i.sub' j) k,
    integral_eq_zero_iff_of_nonneg (fun ω => by dsimp; nlinarith [sq_nonneg (L ω - r * F ω)]) ((i.sub' j).fun_add k)] at e
  exact e.mono fun ω e => sub_eq_zero.1 (sq_eq_zero_iff.1 (by dsimp at e; linarith))

structure IsArray (μ : Measure Ω) (X : ι → ι → Ω → ℝ) (κ b : ℝ) : Prop where
  bdd (p q) : Bdd μ (X p q)
  symm (p q) : X p q = X q p
  cycle {n} (t : Fin (n + 2) → ι) : (List.ofFn t).Nodup → ∫ ω, ∏ i, X (t i) (t (i + 1)) ω ∂μ = κ ^ (n + 2) * b
  path : ∃ c, ∀ p q r, [p, q, r].Nodup → ∫ ω, X p q ω * X p q ω * (X p r ω * X p r ω) ∂μ = c
  indep (p q r s) : [p, q, r, s].Nodup →
    ∫ ω, X p q ω * X p q ω * (X r s ω * X r s ω) ∂μ = (∫ ω, X p q ω * X p q ω ∂μ) * ∫ ω, X r s ω * X r s ω ∂μ

theorem IsArray.ae_kernel [Countable ι] {X : ι → ι → Ω → ℝ} (h : IsArray μ X κ b) {e : ℕ → ι} (inj : Injective e) :
    ∀ᵐ ω ∂μ, ∃ K : ι → ι → ℝ, (∀ p q, HasMean (fun j => X p (e j) ω * X q (e j) ω) (K p q) ∧ |K p q| ≤ 1 ∧ (p ≠ q → K p q = κ * X p q ω)) ∧
      HasMean (fun j => K (e j) (e j)) (κ ^ 2 * b) := by
  have ev p : ∀ᶠ j in atTop, e j ≠ p := Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually (eventually_cofinite_ne p)
  have B p q j := (h.bdd p (e j)).mul (h.bdd q (e j))
  have two {p q} (n : p ≠ q) : ∫ ω, X p q ω * X p q ω ∂μ = κ ^ 2 * b := by simpa [h.symm q p] using h.cycle ![p, q] (by simpa)
  have ex p q : ∃ K, Lim μ (fun j ω => X p (e j) ω * X q (e j) ω) K ∧ ∀ᵐ ω ∂μ, p ≠ q → K ω = κ * X p q ω := by
    obtain rfl | n := eq_or_ne p q
    · obtain ⟨c, k⟩ := h.path
      exact (exists_lim (B p p) (ev p) fun i j _ _ n => k _ _ _ (by have := inj.ne n; simp; grind)).imp (by simp +contextual)
    obtain ⟨K, l, s⟩ := exists_lim (c := κ ^ 4 * b) (B p q) ((ev p).and (ev q)) fun i j _ _ n => by
      rw [← h.cycle ![p, e i, q, e j] (by have := inj.ne n; simp; grind)]
      congr! 2; simp [Fin.prod_univ_four, h.symm (e _)]; ring
    refine ⟨K, l, (l.bdd.ae_eq (h.bdd p q) κ ?_).mono fun _ e _ => e⟩
    rw [s, two n, l.integral (c := κ ^ 3 * b) (h.bdd p q)]; · ring
    filter_upwards [ev p, ev q] with j _ _
    rw [← h.cycle ![p, q, e j] (by simp; grind)]
    congr! 2; simp [Fin.prod_univ_three, h.symm (e _)]; ring
  choose K l k using ex
  obtain ⟨T, t, s⟩ := exists_lim (c := κ ^ 2 * b * (κ ^ 2 * b)) (fun j => (l (e j) (e j)).bdd) (eventually_true _) fun i j _ _ n => by
    have := inj.ne n
    refine (l _ _).integral (l _ _).bdd ?_
    filter_upwards [ev (e i), ev (e j)] with r a _
    refine (l _ _).integral (B ..) ?_
    filter_upwards [ev (e i), ev (e j), ev (e r)] with s _ a' _
    rw [h.indep _ _ _ _ (by simp; grind), two a.symm, two a'.symm]
  have tr := t.bdd.ae_eq .one (κ ^ 2 * b) <| by
    rw [s, t.integral (c := κ ^ 2 * b) .one (.of_forall fun j => ?_)]; · simp; ring
    simpa using (l (e j) (e j)).integral .one ((ev (e j)).mono fun i n => by simpa using two n.symm)
  filter_upwards [t.ae, tr, ae_all_iff.2 fun p => ae_all_iff.2 fun q => (l p q).ae.and ((l p q).bdd.le.and (k p q))] with ω t e k
  exact ⟨_, k, by simpa [e] using t⟩

end GaussianCohomology.Spin.Cocycle
