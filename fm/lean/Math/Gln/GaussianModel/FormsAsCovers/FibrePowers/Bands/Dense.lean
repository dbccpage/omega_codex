import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Averaging
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Theta
import Gln.GaussianModel.Foundations.Zeros.Primes
import Gln.GaussianModel.Foundations.CurveSquare.Main
import Gln.GaussianModel.Foundations.Zeros.Margin.FourierVanishing
import Gln.GaussianModel.Foundations.Zeros.Margin.PositiveTrace
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations Rules Filter Topology MeasureTheory Real
open GaussianFoundations.Zeros (flowTestFunctions URep Spectrum)
open Complex (I)
variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} [C.Wide] {S : Spectrum Z} {A θ θ' : Z → ℝ} {M ε : ℝ} {h : ℕ → ℝ}

theorem exists_size_le (Z : GaussianFoundations.Flow) : ∃ K : ℝ, ∀ {M} {A : Z → ℝ}, Continuous A → Bound 1 M A → Bound (-1) M A → Integrable A (both Z) ∧ size A ≤ M * K := by
  have i : Integrable (fun z => exp (-|Z.pos z| - Z.pos z / 2)) (both Z) := by
    refine integrable_both.2 (((Z.measurePreserving_pos.integrable_comp_of_integrable (Zeros.Margins.integrable_decay one_half_pos)).const_mul 2).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z => ?_))
    rw [Flow.exp, norm_of_nonneg (by positivity), mul_one_add, ← exp_add, two_mul, Function.comp_apply]
    gcongr <;> linarith [le_abs_self (Z.pos z), neg_abs_le (Z.pos z)]
  refine ⟨∫ z, exp (-|Z.pos z| - Z.pos z / 2) ∂both Z, fun {M A} c a b => ?_⟩
  have l (z) : |A z| ≤ M * exp (-|Z.pos z| - Z.pos z / 2) := by
    obtain e | e := abs_choice (Z.pos z) <;> rw [e]
    exacts [(b z).trans_eq (by ring_nf), (a z).trans_eq (by ring_nf)]
  have j := (i.const_mul M).mono' c.aestronglyMeasurable (.of_forall l)
  exact ⟨j, (integral_mono j.abs (i.const_mul M) l).trans_eq (integral_const_mul ..)⟩

theorem mult_nonneg (S : Spectrum Z) (χ t) : 0 ≤ S.m χ t := (eq_or_ne (S.m χ t) 0).elim (·.ge) fun n => zero_le_one.trans (S.one_le n)

theorem exists_decay (c : Continuous A) (k : HasCompactSupport A) (r) : ∃ M, Bound r M A :=
  ⟨_, (exists_bound c k).choose_spec.inside (exists_inside k).choose_spec r⟩

theorem decay_limit (s : Summable (h · ^ 2)) (one : ∑' n, h n ^ 2 ≤ 1) (a : A ∈ flowTestFunctions Z) (t : ∀ z, Tendsto (spreads h · A z) atTop (𝓝 (θ z))) (c) : ∃ M, Bound c M θ := by
  obtain ⟨f, -, lim, bound⟩ := exists_limit s one a
  obtain rfl : f = θ := funext fun z => tendsto_nhds_unique (lim z) (t z)
  obtain ⟨_, m⟩ := exists_curveThetaIntegral a c
  obtain ⟨_, k⟩ := exists_decay (Zeros.flowTestFunctions.continuous a) (Zeros.flowTestFunctions.compact a) c
  rw [← sub_add_cancel f A]
  exact ⟨_, (bound m 0).add k⟩

theorem exists_theta_limit (G : S.Gives C.energy) (s : Summable (h · ^ 2)) (one : ∑' n, h n ^ 2 ≤ 1) (a : A ∈ flowTestFunctions Z) (p : 0 ≤ A)
    (kill : ∀ (σ : URep Z) (t : ℝ), σ.Irreducible → S.m σ.char t ≠ 0 → σ.hat (1 / 2 + t * I) A = 0 ∨ ∃ n, cos (t * h n) = 0) :
    ∃ θ, IsTheta C θ ∧ ∀ z, Tendsto (spreads h · A z) atTop (𝓝 (θ z)) := by
  obtain ⟨θ, c, lim, b⟩ := exists_limit s one a
  obtain ⟨M, m⟩ := exists_curveThetaIntegral a 1
  obtain ⟨M', m'⟩ := exists_curveThetaIntegral a (-1)
  obtain ⟨K, k⟩ := exists_size_le Z
  have fin (n) : C.Fin (spreads h n A) := (G.of_test (spreads_mem a h n) (spreads_nonneg p h n)).1
  have near (n) := k (M := exp (1 / 2) * max M M' * ∑' k, h (k + n) ^ 2) (c.sub (Zeros.flowTestFunctions.continuous (spreads_mem a h n)))
    ((b m n).mono (by rw [one_pow]; gcongr; simp)) ((b m' n).mono (by rw [neg_one_sq]; gcongr; simp))
  have energy : Tendsto (fun n => 2 * C.E (spreads h n A)) atTop (𝓝 0) := by
    have e (χ t) : ∃ f : ℕ → ℝ, (∀ n, S.m χ t * Zeros.normSq χ t (spreads h n A) = f n ∧ ‖f n‖ ≤ S.m χ t * Zeros.normSq χ t A) ∧ ∀ᶠ n in atTop, f n = 0 := by
      obtain z | z := eq_or_ne (S.m χ t) 0
      · exact ⟨0, by simp [z], .of_forall fun _ => rfl⟩
      obtain ⟨σ, i, rfl⟩ := S.irr z
      have := mult_nonneg S σ.char t
      refine ⟨_, fun n => ⟨rfl, ?_⟩, ?_⟩ <;> simp only [σ.normSq_eq t (Zeros.flowTestFunctions.isBdd (spreads_mem a _ _)), σ.normSq_eq t (Zeros.flowTestFunctions.isBdd a), hat_spreads a]
      · open scoped Matrix.Norms.Frobenius in
        rw [norm_of_nonneg (mul_nonneg this (sq_nonneg _)), norm_smul, mul_pow]
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ?_) this
        rw [norm_eq_abs, sq_abs, ← Finset.prod_pow]; exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => cos_sq_le_one _
      obtain z | ⟨n, z⟩ := kill σ t i z
      · rw [z]; open scoped Matrix.Norms.Frobenius in simp
      · filter_upwards [eventually_gt_atTop n] with j l
        rw [Finset.prod_eq_zero (Finset.mem_range.2 l) z]; open scoped Matrix.Norms.Frobenius in simp
    choose f e zero using e
    have t := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun n (x : (Z → ℂ) × ℝ) => f x.1 x.2 n) (g := fun _ => 0) (G.hasSum (fin 0)).summable
      (fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (zero x.1 x.2))) (.of_forall fun n x => (e x.1 x.2 n).2)
    rw [tsum_zero] at t
    exact t.congr fun n => (tsum_congr fun x : (Z → ℂ) × ℝ => (e x.1 x.2 n).1.symm).trans (G.hasSum (fin n)).tsum_eq
  refine ⟨θ, ⟨fun z => ge_of_tendsto' (lim z) fun n => spreads_nonneg p h n z, c, by simpa using (near 0).1.add (integrable_open (fin 0).isOpen), fun ε e => ?_⟩, lim⟩
  obtain ⟨n, u, v⟩ := ((energy.eventually_le_const e).and ((((tendsto_sum_nat_add (h · ^ 2)).const_mul (exp (1 / 2) * max M M')).mul_const K).eventually_le_const
    (u := ε) (by simpa))).exists
  exact ⟨_, fin n, by linarith, (near n).2.trans v⟩

theorem exists_steps (S : Spectrum Z) (F : Finset (Z → ℂ)) (p : 0 < ε) : ∃ (s : Finset ℝ) (h : ℕ → ℝ), Summable (h · ^ 2) ∧ ∑' n, h n ^ 2 ≤ ε ∧
    ∀ χ ∈ F, ∀ t ∉ s, S.m χ t ≠ 0 → ∃ n, cos (t * h n) = 0 := by
  classical
  obtain ⟨f, sum, pos, le⟩ : ∃ f : ℝ → ℝ, Summable f ∧ 0 ≤ f ∧ ∀ χ ∈ F, ∀ t, S.m χ t ≠ 0 → 1 / (1 + t ^ 2) ≤ f t :=
    have z (t : ℝ) (χ) (_ : χ ∈ F) : 0 ≤ S.m χ t / (1 + t ^ 2) := div_nonneg (mult_nonneg ..) (by positivity)
    ⟨_, summable_sum fun χ _ => S.summable χ, fun t => Finset.sum_nonneg (z t), fun χ m t n => le_trans (by gcongr; exact S.one_le n) (Finset.single_le_sum (z t) m)⟩
  obtain ⟨u, inj, sub⟩ : ∃ u : ℕ → ℝ, u.Injective ∧ f.support ⊆ .range u := by
    have := (sum.countable_support.union (Set.countable_range ((↑) : ℕ → ℝ))).to_subtype
    have := ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono (Set.subset_union_right (s := f.support))).to_subtype
    obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥(f.support ∪ Set.range ((↑) : ℕ → ℝ))) := inferInstance
    exact ⟨_, Subtype.val_injective.comp e.injective, fun t m => ⟨e.symm ⟨t, .inl m⟩, by simp⟩⟩
  let g (n) := if (π / 2 / u n) ^ 2 ≤ π ^ 2 * f (u n) then π / 2 / u n else 0
  have s : Summable (g · ^ 2) := ((sum.comp_injective inj).mul_left (π ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => by
    unfold g; split_ifs with l
    exacts [l, by simpa using mul_nonneg (sq_nonneg π) (pos (u n))]
  obtain ⟨N, small, far⟩ := (((tendsto_sum_nat_add (g · ^ 2)).eventually_le_const p).and
    (eventually_forall_ge_atTop.2 ((sum.comp_injective inj).tendsto_atTop_zero.eventually_le_const one_half_pos))).exists
  refine ⟨(Finset.range N).image u, fun n => g (n + N), (summable_nat_add_iff N).2 s, small, fun χ m t out ne => ?_⟩
  have l := le χ m t ne
  obtain ⟨n, rfl⟩ := sub (l.trans_lt' (by positivity)).ne'
  have big : N ≤ n := not_lt.1 fun l => out (Finset.mem_image_of_mem _ (by simpa))
  rw [div_le_iff₀ (by positivity)] at l
  have one : 1 ≤ u n ^ 2 := by linarith [mul_le_mul_of_nonneg_right (show f (u n) ≤ _ from far n big) (by positivity : 0 ≤ 1 + u n ^ 2)]
  have ne : u n ≠ 0 := fun e => by norm_num [e] at one
  have : (π / 2 / u n) ^ 2 ≤ π ^ 2 * f (u n) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show 1 / 4 ≤ f (u n) * u n ^ 2 by linarith [le_mul_of_one_le_right (show 0 ≤ f (u n) from pos _) one]) (sq_nonneg π)]
  exact ⟨n - N, by simp [big, g, this, mul_div_cancel₀ _ ne]⟩

theorem slide_eq_shift (x : ℝ) (A : Z → ℝ) : slide x A = exp (-x / 2) • Z.shift (Z.real x) A := slide_eq

theorem IsTheta.slide (k : IsTheta C θ) (x) : IsTheta C (slide x θ) := by
  have s {A : Z → ℝ} (i : Integrable A (both Z)) : Integrable (Z.shift (Z.real x) A) (both Z) ∧ size (Z.shift (Z.real x) A) ≤ (1 + exp x) * size A := by
    have j {A : Z → ℝ} (i : Integrable A (both Z)) : Integrable (Z.shift (Z.real x) A) (both Z) :=
      integrable_both.2 ((((integrable_of_both i).1.add ((integrable_of_both i).2.1.const_mul (exp x))).comp_mul_right (Z.real x)⁻¹).congr
        (.of_forall fun z => by simp [Flow.shift]; field_simp))
    have e {A : Z → ℝ} (i : Integrable A (both Z)) : size A = mass |A| + comass |A| := by
      simpa only [size, integral_both, one_add_mul] using! integral_add (integrable_of_both i.abs).1 (integrable_of_both i.abs).2.1
    refine ⟨j i, ?_⟩
    rw [e i, e (j i), show |Z.shift (Z.real x) A| = Z.shift (Z.real x) |A| from rfl, mass_shift, comass_shift, Z.exp_real]
    linarith [mul_nonneg (exp_pos x).le (show 0 ≤ mass |A| from integral_nonneg (abs_nonneg _)),
      show 0 ≤ comass |A| from integral_nonneg fun z => mul_nonneg (Z.exp_pos z).le (abs_nonneg (A z))]
  rw [slide_eq_shift]
  refine .smul ⟨fun z => k.nonneg (z * (Z.real x)⁻¹), k.continuous.comp (by fun_prop), (s k.integrable).1, fun ε e => ?_⟩ (exp_pos _).le
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (1 + exp x)
  obtain ⟨ψ, f, a, b⟩ := k.near δ d
  exact ⟨_, (f.shift (Z.real x)).1, by grw [(f.shift _).2, Z.exp_real, a]; linarith, (s (k.integrable.sub (integrable_open f.isOpen))).2.trans (by grw [b, l])⟩

variable [Zeros.Riemann] (G : S.Gives C.energy)
include G

theorem exists_theta_test (a : A ∈ flowTestFunctions Z) (p : 0 < ε) :
    ∃ θ θ', IsTheta C θ ∧ IsTheta C θ' ∧ Bound 0 ε (θ - θ' - A) ∧ ∀ c, (∃ M, Bound c M (θ - θ')) ∧ ∃ M, Bound c M θ := by
  classical
  obtain ⟨M, m⟩ := exists_curveThetaIntegral a 0
  obtain ⟨F, few⟩ := Zeros.flowTestFunctions.finite a
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos p) (M + ε / 2)
  obtain ⟨s, h, sum, small, kill⟩ := exists_steps S (insert 1 F) (lt_min one_pos d)
  obtain ⟨one, small⟩ := le_min_iff.1 small
  obtain ⟨B, b, near, curveThetaIntegral, zero⟩ := exists_notch a m s (half_pos p)
  obtain ⟨P₀, test, le, plain⟩ : ∃ P ∈ flowTestFunctions Z, |B| ≤ P ∧ ∀ σ : URep Z, σ.Irreducible → σ.char ≠ 1 → ∀ s, σ.hat s P = 0 := by
    obtain ⟨r, inside⟩ := exists_inside (Zeros.flowTestFunctions.compact b)
    obtain ⟨K, k⟩ := (Zeros.flowTestFunctions.compact b).exists_bound_of_continuous (Zeros.flowTestFunctions.continuous b)
    let f : ContDiffBump (0 : ℝ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
    refine ⟨fun z => f (Z.pos z) * K, Zeros.flowTestFunctions.comp_pos (f.contDiff.mul contDiff_const) f.hasCompactSupport.mul_right, fun z => ?_, fun σ i n s => ?_⟩
    · obtain l | l := lt_or_ge r |Z.pos z|
      · simpa [inside z l] using mul_nonneg f.nonneg ((norm_nonneg _).trans (k z))
      · simpa [f.one_of_mem_closedBall (x := Z.pos z) (by simp [f]; linarith [le_abs_self r])] using k z
    rw [σ.hat_pos_mul s f (c := fun _ => K) fun _ _ => rfl, i.mean_one n, smul_zero]
  obtain ⟨P, test, le', zero'⟩ := exists_comb test ((abs_nonneg B).trans le) s
  replace le := le.trans le'
  have k (σ : URep Z) (t : ℝ) (i : σ.Irreducible) (n : S.m σ.char t ≠ 0) :
      (σ.hat (1 / 2 + t * I) B = 0 ∧ σ.hat (1 / 2 + t * I) P = 0) ∨ ∃ n, cos (t * h n) = 0 := by
    by_cases m : σ.char ∈ insert 1 F
    · refine (em (t ∈ s)).imp (fun e => ⟨zero σ t (.inl e), zero' σ t ((em (σ.char = 1)).imp (fun o => ⟨e, ?_⟩) (plain σ i · _))⟩) (kill _ m t · n)
      rintro rfl; simp [o, S.zeta, Zeros.Riemann.centre] at n
    rw [Finset.mem_insert, not_or] at m
    exact .inl ⟨zero σ t (.inr (few σ i m.2 _)), zero' σ t (.inr (plain σ i m.1 _))⟩
  obtain ⟨θ, u, t⟩ := exists_theta_limit G sum one (add_mem b test) (neg_le_iff_add_nonneg'.1 ((neg_le_abs B).trans le)) fun σ t i n =>
    (k σ t i n).imp_left fun e => by rw [σ.hat_add _ (Zeros.flowTestFunctions.isBdd b) (Zeros.flowTestFunctions.isBdd test), e.1, e.2, add_zero]
  obtain ⟨θ', u', t'⟩ := exists_theta_limit G sum one test ((abs_nonneg B).trans le) fun σ t i n => (k σ t i n).imp_left (·.2)
  obtain ⟨f, -, lim, bound⟩ := exists_limit sum one b
  obtain rfl : f = θ - θ' := funext fun z => tendsto_nhds_unique (lim z) (by simpa using (t z).sub (t' z))
  refine ⟨θ, θ', u, u', ?_, fun c => ⟨decay_limit sum one b lim c, decay_limit sum one (add_mem b test) t c⟩⟩
  rw [← sub_add_sub_cancel _ B A]
  exact ((bound curveThetaIntegral 0).add near).mono (by simp; linarith [mul_le_mul_of_nonneg_left small curveThetaIntegral.nonneg])

theorem exists_theta (c : Continuous A) (k : HasCompactSupport A) (p : 0 < ε) :
    ∃ θ θ', IsTheta C θ ∧ IsTheta C θ' ∧ Bound 0 ε (θ - θ' - A) ∧ ∀ c, (∃ M, Bound c M (θ - θ')) ∧ ∃ M, Bound c M θ := by
  obtain ⟨r, l⟩ := (k.image Z.continuous_pos).bddAbove
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos p) (exp ((r + 1) / 2))
  have sub : tsupport A ⊆ Z.pos ⁻¹' .Iio (r + 1) := fun z m => (l ⟨z, m, rfl⟩).trans_lt (lt_add_one r)
  obtain ⟨B, b, sub', near⟩ := Zeros.flowTestFunctions.dense c k isOpen_Iio sub d
  have close : Bound 0 (ε / 2) (B - A) := fun z => by
    by_cases m : Z.pos z < r + 1
    · rw [show (0 - 1 / 2) * Z.pos z = -(Z.pos z / 2) by ring, exp_neg, le_mul_inv_iff₀ (exp_pos _)]
      grw [show |(B - A) z| ≤ δ from abs_le.2 (by constructor <;> simp only [Pi.sub_apply] <;> linarith [near z]), m]; linarith
    simp only [Pi.sub_apply, image_eq_zero_of_notMem_tsupport (mt (@sub z) m), image_eq_zero_of_notMem_tsupport (mt (@sub' z) m), sub_self, abs_zero]; positivity
  obtain ⟨θ, θ', u, u', e, decay⟩ := exists_theta_test G b (half_pos p)
  exact ⟨θ, θ', u, u', by simpa using e.add close, decay⟩

theorem exists_balanced (c : Continuous A) (k : HasCompactSupport A) (p : 0 < ε) : ∃ θ ∈ balanced C, ∀ z, |θ z - A z| ≤ ε * exp (-Z.pos z / 2) := by
  obtain ⟨θ, θ', u, u', near, decay⟩ := exists_theta G c k (half_pos p)
  obtain ⟨M, b⟩ := (decay 0).1
  obtain ⟨q, q0, q1, small⟩ : ∃ q > 0, q ≤ 1 ∧ 3 * M * q ≤ ε / 2 :=
    let ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos p) (3 * M); ⟨min 1 δ, by positivity, by simp, by have := b.nonneg; grw [min_le_right, l]⟩
  have step {θ θ'} (u : IsTheta C θ) (u' : IsTheta C θ') (x) : ∃ φ φ', IsTheta C φ ∧ IsTheta C φ' ∧ φ - φ' = θ - θ' + -q • slide x (θ - θ') ∧
      mass φ' - mass φ = (1 - q * exp (-x / 2)) * (mass θ' - mass θ) ∧ comass φ' - comass φ = (1 - q * (exp (-x / 2) * exp x)) * (comass θ' - comass θ) := by
    have v := (u.slide x).smul q0.le; have v' := (u'.slide x).smul q0.le
    refine ⟨_, _, u.add v', u'.add v, by rw [map_sub]; module, ?_⟩
    simp only [degrees_add u.integrable v'.integrable, degrees_add u'.integrable v.integrable]
    simp only [slide_eq_shift, mass_smul, comass_smul, mass_shift, comass_shift, Z.exp_real]; constructor <;> ring
  obtain ⟨φ, φ', v, v', e, m, -⟩ := step u u' (2 * log q)
  obtain ⟨ψ, ψ', w, w', e', m', n⟩ := step v v' (-(2 * log q))
  rw [show -(2 * log q) / 2 = -log q by ring, exp_neg, exp_log q0, mul_inv_cancel₀ q0.ne', sub_self, zero_mul] at m
  rw [← exp_add, show - -(2 * log q) / 2 + -(2 * log q) = -log q by ring, exp_neg, exp_log q0, mul_inv_cancel₀ q0.ne', sub_self, zero_mul] at n
  rw [m, mul_zero] at m'
  have b₁ := (b.slide (2 * log q)).smul (-q)
  have b₂ := ((near.add b₁).add (((b.add b₁).slide (-(2 * log q))).smul (-q))).mono (M' := ε) (by
    simp only [zero_mul, neg_zero, exp_zero, abs_neg, abs_of_pos q0]; linarith [mul_le_mul_of_nonneg_left q1 (mul_nonneg q0.le b.nonneg)])
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub _ A, ← e, ← e'] at b₂
  exact ⟨_, ⟨ψ, ψ', ⟨w, w', sub_eq_zero.1 m', sub_eq_zero.1 n⟩, rfl⟩, fun z => (b₂ z).trans_eq (by ring_nf)⟩
end FormsAsCovers.Powers.Bands
