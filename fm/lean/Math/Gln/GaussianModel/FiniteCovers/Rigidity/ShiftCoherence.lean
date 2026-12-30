import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.Main
import Gln.GaussianModel.FiniteCovers.Rigidity.Frames

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology Matrix
open Entropy (Leads)
open Integers (PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z) {ι α : Type} {ξ : ℕ → ℝ}
  {κ : Z → ℝ} {B ε : ℝ}

theorem Rarely.mono {P Q : ℕ → PrimePlace L → Prop} {B'} (h : Rarely D ξ B P) (b : B' ≤ B) (l : ∀ j ω, Q j ω → P j ω) : Rarely D ξ B' Q :=
  tendsto_nhds_bot_mono' h fun j => measure_mono fun ω m => ⟨m.1.trans b, l j ω m.2⟩

theorem Rarely.exists_mem {P : α → ℕ → PrimePlace L → Prop} {s : Finset α} (h : ∀ a ∈ s, Rarely D ξ B (P a)) :
    Rarely D ξ B fun j ω => ∃ a ∈ s, P a j ω :=
  tendsto_nhds_bot_mono' (by simpa using tendsto_finsetSum s h) fun _ =>
    (measure_biUnion_finset_le ..).trans' (measure_mono fun _ ⟨l, _, m, p⟩ => by exact Set.mem_biUnion m ⟨l, p⟩)

theorem tendsto_total_zero {f : ℕ → Z → ℝ} (k : Confined κ) (p : ∀ ζ, 0 ≤ κ ζ) (g : Z) (m : ∀ j, Measurable (f j)) (b : ∀ j ζ, f j ζ ∈ Set.Icc 0 B)
    (r : ∀ B, ∀ ε > 0, Rarely D ξ B fun j ω => ε < f j (T.θ ω * (Z.real (ξ j) * g)⁻¹)) :
    Tendsto (fun j => T.total (fun ζ => κ ζ * f j ζ) (Z.real (ξ j) * g)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun j => n.trans_le (T.total_nonneg (fun ζ => mul_nonneg (p ζ) (b j ζ).1) _), fun ε e => ?_⟩
  obtain ⟨A, a⟩ := k.bounded; obtain ⟨S, s⟩ := k.support
  obtain ⟨C, c⟩ := (T.bddReal_total k measurable_id).bounded
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt e C
  have t := (((ENNReal.tendsto_toReal (by simp)).comp (r (S + |Z.pos g|) η q)).mul_const (A * B)).const_add (C * η)
  filter_upwards [t.eventually_lt_const (u := ε) (by simpa)] with j l
  set z := Z.real (ξ j) * g
  let E := {ω : PrimePlace L | |Real.log ω.1 - ξ j| ≤ S + |Z.pos g| ∧ η < f j (T.θ ω * z⁻¹)}
  have u : MeasurableSet E := (measurableSet_prime fun p => |Real.log p - ξ j| ≤ _).inter (measurableSet_lt measurable_const ((m j).comp (by fun_prop)))
  have i : Integrable (E.indicator fun _ => A * B) (weights D) :=
    (integrable_indicator_iff u).2 (integrableOn_const (weights_ne_top fun _ h => sub_le_iff_le_add.1 (le_of_abs_le h.1)))
  have w := (T.integrable_total k z).mul_const η
  refine lt_of_le_of_lt ((integral_mono_of_nonneg (.of_forall fun ω => mul_nonneg (p _) (b j _).1) (w.add i) (.of_forall fun ω => ?_)).trans ?_) l
  · have := p (T.θ ω * z⁻¹); have a := le_of_abs_le (a (T.θ ω * z⁻¹)); obtain ⟨_, _⟩ := b j (T.θ ω * z⁻¹)
    by_cases h : ω ∈ E
    · simp only [Pi.add_apply, Set.indicator_of_mem h]; nlinarith
    simp only [Pi.add_apply, Set.indicator_of_notMem h, add_zero]
    by_cases n : κ (T.θ ω * z⁻¹) = 0
    · simp [n]
    refine mul_le_mul_of_nonneg_left (not_lt.1 fun v => h ⟨?_, v⟩) this
    have := s _ n; rw [T.pos_θ_mul_inv, Z.pos_mul, Z.pos_real] at this; grind
  · rw [integral_add' w i, integral_mul_const, integral_indicator_const _ u]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_of_abs_le (c z)) q.le) le_rfl

variable {ℓ N n : ℕ} [Fact ℓ.Prime] [NeZero N] {R : Digits L ℓ} (M : Frame Z) (c : Leads R) (W : Loads Z ι) (μ : ι → ℕ)
  {δ : ι → Z → Controls ℓ → UnitAddCircle}

theorem exists_states (ℓ) [NeZero ℓ] (K : Finset ℕ) : ∃ u : (K → Fin ℓ) → Controls ℓ, ∀ x, ∀ j ∈ (K : Set ℕ), u (K.restrict x) j = x j :=
  ⟨fun a j => if m : j ∈ K then a ⟨j, m⟩ else 0, by simp +contextual⟩

theorem Frame.tendsto_d2 {δ δ' : ℕ → ι → Z → Controls ℓ → UnitAddCircle} {K : Finset ℕ} (h : ∀ j, IsShift (δ j)) (h' : ∀ j, IsShift (δ' j))
    (d : ∀ j i ζ, DependsOn (fun u => dist (δ j i ζ u) (δ' j i ζ u)) K) (g : Z) (t : ℕ → ℝ)
    (r : ∀ i u B, ∀ ε > 0, Rarely D ξ B fun j ω => ε < dist (δ j i (T.θ ω * (Z.real (ξ j) * g)⁻¹) u) (δ' j i (T.θ ω * (Z.real (ξ j) * g)⁻¹) u)) :
    Tendsto (fun j => d2 (T.mixed W (M.marks c μ N n (δ j)) (t j) (Z.real (ξ j) * g)) (T.mixed W (M.marks c μ N n (δ' j)) (t j) (Z.real (ξ j) * g)))
      atTop (𝓝 0) := by
  have k j := M.bddFlags_marks (N := N) (n := n) c μ (h j)
  have k' j := M.bddFlags_marks (N := N) (n := n) c μ (h' j)
  obtain ⟨u, e⟩ := exists_states ℓ K
  refine squeeze_zero (fun _ => d2_nonneg ..) (fun j => T.d2_mixed_le W (k j) _ _ (k' j)) ?_
  rw [← Finset.sum_const_zero (s := W.index)]
  refine tendsto_finsetSum _ fun i _ => tendsto_total_zero (B := 2) T (W.confined i) (W.nonneg i) g (fun j => ((k j i).d2 (k' j i)).measurable)
    (fun j ζ => ⟨d2_nonneg .., d2_mark_le_two ..⟩) fun B ε p => ?_
  obtain ⟨η, q, l⟩ := ((tendsto_perturbationRadius c ((continuous_const_mul ((ℓ : ℝ) ^ N)).tendsto' 0 0 (by simp))).eventually_le_const p).exists_gt
  refine (Rarely.exists_mem (s := .univ) fun a _ => r i (u a) B η q).mono le_rfl fun j ω w => ?_
  contrapose! w
  refine (M.d2_marks_le c μ (h j) (h' j) fun x => ?_).trans l
  gcongr; exact (d j i _ (e x)).ge.trans (w _ (Finset.mem_univ _))

theorem Frame.eventually_translate (h : IsShift δ) (k : ∀ i, Continuous (W.κ i)) (s : ∀ i u, Continuous (δ i · u)) (p : 0 < ε) :
    ∀ᶠ u in 𝓝 (1 : Z), ∀ δ', IsShift δ' → ∀ t z, d2 (T.mixed W (M.marks c μ N n (δ + fun i ζ => δ' i (ζ * u⁻¹))) (t - Z.pos u) (u⁻¹ * z))
      (T.mixed W (M.marks c μ N n (δ + δ')) t z) ≤ ε := by
  classical
  obtain ⟨S, o, sup⟩ := exists_support W
  obtain ⟨B, -, b⟩ := exists_burden_le W T
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (W.index.card * (8 * (S + 1) + 4) + B)
  obtain ⟨K, d⟩ := h.2
  obtain ⟨v, e⟩ := exists_states ℓ K
  have C : IsCompact {ζ : Z | |Z.pos ζ| ≤ S + 1} := by simpa only [abs_le] using Z.isCompact_setOf_pos_mem_Icc _ _
  have small (F : Z × Z → ℝ) (f : Continuous F) (z : ∀ ζ, F (1, ζ) = 0) : ∀ᶠ u in 𝓝 1, ∀ ζ, |Z.pos ζ| ≤ S + 1 → F (u, ζ) ≤ η :=
    C.eventually_forall_of_forall_eventually fun ζ _ => (f.tendsto' _ _ (z ζ)).eventually_le_const q
  filter_upwards [W.index.eventually_all.2 fun i _ => small (fun x => |W.κ i (x.2 * x.1) - W.κ i x.2|) (by fun_prop) (by simp),
    W.index.eventually_all.2 fun i _ => small (fun x => perturbationRadius c (ℓ ^ N * (M.D * ‖(μ i : ℝ) • M.row (x.2 * x.1) - (μ i : ℝ) • M.row x.2‖ *
      (ℓ : ℝ) ^ (n : ℤ) + ∑ a, dist (δ i (x.2 * x.1) (v a)) (δ i x.2 (v a))))) (by fun_prop) (by simp),
    (Continuous.tendsto' (f := fun u : Z => |Z.pos u|) (by fun_prop) 1 0 (by simp)).eventually_le_const one_pos] with u a w one δ' h' t z
  have H : IsShift (δ + fun i ζ => δ' i (ζ * u⁻¹)) := h.add ⟨fun i x => (h'.1 i x).comp (by fun_prop), h'.2.imp fun _ h _ _ => h _ _⟩
  have m i : BddFlags fun ζ => M.marks c μ N n (δ + fun i ζ => δ' i (ζ * u⁻¹)) i (ζ * u) := (M.bddFlags_marks c μ H i).comp (by fun_prop)
  have m' := M.bddFlags_marks (N := N) (n := n) c μ (h.add h')
  rw [← T.mixed_translate]
  refine (d2_triangle _ _ _).trans ((add_le_add ((T.d2_mixed_loads (W.translate u) m t z W le_rfl rfl).trans
    (Finset.sum_le_card_nsmul _ _ (η * (8 * (S + 1) + 4)) fun i j => ?_)) ((T.d2_mixed_le W m t z m').trans
      ((weigh_le W T z (fun i => (m i).d2 (m' i)) fun i j ζ n => ?_).trans (mul_le_mul_of_nonneg_right (b z) q.le)))).trans
        (le_of_eq_of_le (by simp; ring) l.le))
  · have j : i ∈ W.index := j
    have v ζ (n : ¬|Z.pos ζ| ≤ S + 1) : W.κ i (ζ * u) - W.κ i ζ = 0 := by
      have x := sup i j ζ; have y := sup i j (ζ * u); rw [Z.pos_mul] at y; clear * - x y n one; grind
    simp only [Loads.translate_κ, j, ite_true]
    refine T.total_le (fun ζ => ?_) (by positivity) (fun ζ => not_imp_comm.1 fun n => by simp [v ζ n]) z
    by_cases n : |Z.pos ζ| ≤ S + 1
    · rw [abs_mul, abs_abs, abs_of_nonneg (Flag.norm_nonneg _)]; exact (mul_le_of_le_one_right (abs_nonneg _) (M.norm_marks_le ..)).trans (a i j ζ n)
    · simp [v ζ n, q.le]
  · refine (d2_mark_le c (M.plain H ..) (M.plain (h.add h') ..) fun x => ?_).trans (w i j ζ (by linarith [sup i j ζ n]))
    gcongr; refine (_root_.dist_add_add_le ..).trans (add_le_add ((dist_coe_le ..).trans ?_) ?_)
    · rw [← sub_dotProduct]; refine (abs_dot_le ..).trans ?_; gcongr; exact norm_part_le ..
    · simp only [Pi.add_apply, mul_inv_cancel_right, dist_add_right, ← d i _ (e (x ∘ .inr))]
      exact Finset.single_le_sum (f := fun a => dist (δ i (ζ * u) (v a)) (δ i ζ (v a))) (fun _ _ => dist_nonneg) (Finset.mem_univ _)

omit [NeZero N] in
theorem exists_levels (r : Tendsto ξ atTop atTop) (C a : ℝ) : ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
    Tendsto (fun j => Real.exp (C * ξ j) / (ℓ : ℝ) ^ n j) atTop (𝓝 0) ∧ ∀ᶠ j in atTop, (n j : ℝ) ^ (4⁻¹ : ℝ) ≤ ξ j + a := by
  have s := tendsto_atTop_add_const_right _ a r
  refine ⟨fun j => ⌊(ξ j + a) ^ 2⌋₊, tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp s),
    squeeze_zero' (.of_forall fun _ => by positivity) ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp r), ?_⟩
  · filter_upwards [r.eventually_ge_atTop 1, r.eventually_ge_atTop (2 * C + 3 - 2 * a)] with j p l
    calc _ ≤ Real.exp (C * ξ j) / Real.exp 2⁻¹ ^ ⌊(ξ j + a) ^ 2⌋₊ := by
          gcongr; exact ((Real.exp_bound_div_one_sub_of_interval (by simp) (by norm_num)).trans (by norm_num)).trans (two_le_base (ℓ := ℓ))
      _ ≤ _ := by rw [← Real.exp_nat_mul, ← Real.exp_sub]; apply Real.exp_le_exp.2; nlinarith [Nat.lt_floor_add_one ((ξ j + a) ^ 2), sq_nonneg a]
  · filter_upwards [s.eventually_ge_atTop 1] with j p
    rw [Real.rpow_inv_le_iff_of_pos (by simp) (by linarith) (by simp), Real.rpow_ofNat]
    exact (Nat.floor_le (sq_nonneg _)).trans (pow_le_pow_right₀ p (by simp))

theorem exists_near_of_mean {U : Set Z} (u : U ∈ 𝓝 1) (p : 0 < ε) : ∃ η > 0, ∀ (f : Z → ℝ) (z : Z), BddReal f →
    ∫ x in unitBand Z (Z.pos z - 2⁻¹), |f x| ≤ η → ∃ u ∈ U, |f (u⁻¹ * z)| < ε := by
  obtain ⟨r, q, l⟩ := Metric.mem_nhds_iff.1 (inter_mem (inv_mem_nhds_one Z u) (Metric.ball_mem_nhds 1 (ε := 2⁻¹) (by simp)))
  have v : 0 < volume.real (Metric.ball (1 : Z) r) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ q).ne' measure_ball_lt_top.ne
  refine ⟨_, half_pos (mul_pos p v), fun f z b i => ?_⟩
  by_contra! n
  have s : (· * z⁻¹) ⁻¹' Metric.ball 1 r ⊆ unitBand Z (Z.pos z - 2⁻¹) := fun x m => by
    have := abs_lt.1 ((Z.abs_pos_sub_le _ _).trans_lt (l m).2); simp [Z.pos_mul] at this; constructor <;> linarith [this.1, this.2]
  have I : IntegrableOn (|f ·|) (unitBand Z (Z.pos z - 2⁻¹)) := b.abs.integrable
  have w := (setIntegral_ge_of_const_le_real (c := ε) (measurable_mul_const z⁻¹ Metric.isOpen_ball.measurableSet)
    (by rw [measure_preimage_mul_right]; exact measure_ball_lt_top.ne) (fun x m => by simpa using n _ (l m).1)
    (I.mono_set s)).trans
      ((setIntegral_mono_set I (.of_forall fun _ => abs_nonneg _) s.eventuallyLE).trans i)
  rw [Measure.real, measure_preimage_mul_right] at w
  exact (half_lt_self (mul_pos p v)).not_ge w

variable [SlidingFunctions.Values T] [LieValues T] (h : IsShift δ) (one : 1 ≤ W.price) (k : ∀ i, Smooth (W.κ i)) (s : ∀ i u, Smooth (δ i · u))
  (r : Tendsto ξ atTop atTop) (g : Z) (t : ℕ → ℝ) {K : Finset ℕ}
include h one k s r

theorem Frame.le_of_push {x : ℕ → Controls ℓ → Fin M.D → ℝ} {C : ℝ} (d : ∀ j, DependsOn (x j) K) (b : ∀ᶠ j in atTop, ∀ u, ‖x j u‖ ≤ Real.exp (C * ξ j))
    (p : 0 < ε) : ∀ᶠ n in atTop, ∀ᶠ j in atTop, √(M.coh W T c μ N δ) ≤
      ‖T.mixed W (M.marks c μ N n (δ + fun i ζ u => ((μ i * M.val (x j u) (ζ * (Z.real (ξ j) * g)) : ℝ) : UnitAddCircle))) (t j) (Z.real (ξ j) * g)‖ + 5 * ε := by
  obtain ⟨e, E, level⟩ := M.exists_level W T N c μ
  obtain ⟨A, o, a⟩ := M.exists_row_le W μ
  obtain ⟨B, -, bur⟩ := exists_burden_le W T
  have S j z : IsShift fun i ζ u => ((μ i * M.val (x j u) (ζ * z) : ℝ) : UnitAddCircle) :=
    ⟨fun i u => Continuous.measurable (by fun_prop), K, fun _ _ _ _ e => by simp only [d j e]⟩
  obtain ⟨G, grow⟩ : ∃ G, ∀ᶠ j in atTop, 1 ≤ Real.exp (G * ξ j) ∧
      ∀ u : Z, |Z.pos u| ≤ 1 → ∀ v, ‖M.ρ (u⁻¹ * (Z.real (ξ j) * g)) *ᵥ x j v‖ ≤ Real.exp (G * ξ j) := by
    obtain ⟨_, _, _, F, f, l, -⟩ := M.exists_linear
    refine ⟨1 + 2 * |M.β| + |C|, ?_⟩
    filter_upwards [b, r.eventually_ge_atTop (1 + |Z.pos g|), (Real.tendsto_exp_atTop.comp r).eventually_ge_atTop (M.D * F)] with j b y w
    have q : 0 ≤ ξ j := le_trans (by positivity) y
    refine ⟨Real.one_le_exp (by positivity), fun u m v => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (abs_dot_le ..).trans ?_⟩
    calc _ ≤ M.D * (F * Real.exp (|M.β| * (2 * ξ j))) * Real.exp (|C| * ξ j) := by
          gcongr
          · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (l ..).trans ?_
            gcongr _ * Real.exp ?_; refine (le_abs_self _).trans ?_; rw [abs_mul]; gcongr; simp [Z.pos_mul]; clear * - m y; grind
          · exact (b v).trans (by gcongr; exact le_abs_self _)
      _ ≤ Real.exp (ξ j) * Real.exp (|M.β| * (2 * ξ j)) * Real.exp (|C| * ξ j) := by rw [← mul_assoc]; gcongr ?_ * _ * _; exact w
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  obtain ⟨n', high, small, low⟩ := exists_levels (ℓ := ℓ) r G (Z.pos g - 2⁻¹)
  have err := (tendsto_perturbationRadius c (e := fun j => max (6 * M.D * Real.exp (G * ξ j) / ℓ ^ n' j) (ℓ ^ N * (M.D * A / ℓ ^ n' j))) (by
    simpa [mul_div_assoc] using (small.const_mul (6 * M.D : ℝ)).max
      ((((tendsto_base_pow (ℓ := ℓ)).comp high).const_div_atTop (M.D * A)).const_mul ((ℓ : ℝ) ^ N)))).const_mul B
  filter_upwards [E.eventually_le_const p] with n l
  obtain ⟨η, q, near⟩ := exists_near_of_mean ((M.eventually_translate (N := N) (n := n) T c W μ h (fun i => (k i).continuous) (fun i u => (s i u).continuous) p).and
    (((Continuous.tendsto' (f := fun u : Z => |Z.pos u|) (by fun_prop) 1 0 (by simp)).eventually_le_const one_pos).and
      ((Continuous.tendsto' (f := fun u : Z => 2 * |Z.pos u| * B) (by fun_prop) 1 0 (by simp)).eventually_le_const p))) (pow_pos p 2)
  filter_upwards [grow, low, high.eventually_ge_atTop n, high.eventually (M.mean_coh T c W μ N h one k s η q),
    err.eventually_le_const (u := ε) (by simpa)] with j grow low high law err
  have m n {δ} (h : IsShift δ) := M.bddFlags_marks (N := N) (n := n) c μ h
  obtain ⟨u, ⟨h₁, w, unit⟩, h₂⟩ := near _ (Z.real (ξ j) * g) (((T.bddFlags_mixed W (m _ h) measurable_const measurable_id).norm.pow 2).sub (.const _))
    (law (t j) _ (low.trans_eq (by simp [Z.pos_mul, add_sub_assoc])))
  generalize Z.real (ξ j) * g = z at *
  replace h₁ := le_of_abs_le ((Flag.abs_norm_sub_le ..).trans (h₁ _ (S j z) (t j) z))
  simp only [mul_assoc _ u⁻¹] at h₁
  have H := h.add (S j (u⁻¹ * z))
  have h₃ := le_of_abs_le ((Flag.abs_norm_sub_le ..).trans ((T.d2_mixed_unit W (m n H) (t j) (u⁻¹ * z) (t j - Z.pos u)).trans (le_trans (by
    rw [sub_sub_cancel]; gcongr
    exact (weigh_le W T _ (fun i => (m n H i).norm) fun _ _ _ _ => M.norm_marks_le ..).trans ((mul_one _).trans_le (bur _))) unit)))
  have h₄ := level _ H _ _ high (t j) (u⁻¹ * z)
  let γ := R.gate (nudge M.D (n' j) fun y => M.ρ (u⁻¹ * z) *ᵥ x j (y ∘ .inr))
  have h₅ := le_of_abs_le ((Flag.abs_norm_sub_le ..).trans ((T.d2_mixed_le W (fun i => (m (n' j) h i).aut γ) (t j) (u⁻¹ * z) (m (n' j) H)).trans
    ((weigh_le W T _ (fun i => ((m _ h i).aut γ).d2 (m _ H i)) fun i y ζ f => M.d2_marks_push (e := fun v => M.ρ (u⁻¹ * z) *ᵥ x j v) c μ h H
      ⟨K, fun _ _ e => by simp only [d j e]⟩ grow.1 (grow.2 u w) (le_max_left _ (ℓ ^ N * (M.D * A / ℓ ^ n' j))) fun v => le_max_of_le_right (by
        simp only [Pi.add_apply, M.val_mulVec, dist_self, add_zero]; gcongr; exact a i y ζ f)).trans
          ((mul_le_mul_of_nonneg_right (bur _) (wobble_nonneg c (by positivity))).trans err))))
  rw [T.mixed_aut W (m _ h), norm_aut] at h₅
  have q := Flag.norm_nonneg (T.mixed W (M.marks c μ N (n' j) δ) (t j) (u⁻¹ * z))
  have h₆ := (Real.sqrt_le_left (x := M.coh W T c μ N δ) (add_nonneg q p.le)).2 (by have := (abs_lt.1 h₂).1; simp only [id] at this; nlinarith)
  linarith

theorem Frame.le_of_reaches {ψ : ℕ → Z → Controls ℓ → UnitAddCircle} (m : ∀ j u, Measurable (ψ j · u)) (d : ∀ j z, DependsOn (ψ j z) K)
    (reach : ∀ u, M.Reaches T ξ (ψ · · u)) (p : 0 < ε) : ∀ᶠ n in atTop, ∀ᶠ j in atTop, M.coh W T c μ N δ ≤
      ‖T.mixed W (M.marks c μ N n (δ + fun i ζ u => μ i • ψ j (ζ * (Z.real (ξ j) * g)) u)) (t j) (Z.real (ξ j) * g)‖ ^ 2 + ε := by
  obtain ⟨v, e⟩ := exists_states ℓ K
  choose x C b w using fun a => reach (v a)
  obtain ⟨A, a⟩ := Finite.exists_le C
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (12 * √(M.coh W T c μ N δ))
  have f j : DependsOn (fun u : Controls ℓ => x (K.restrict u) j) K := fun _ _ e => by simp only [K.dependsOn_restrict e]
  filter_upwards [M.le_of_push (N := N) (C := A) T c W μ h one k s r g t f (by
    filter_upwards [eventually_all.2 b, r.eventually_ge_atTop 0] with j b _ u; exact (b _).trans (by gcongr; exact a _)) q] with n push
  have near := M.tendsto_d2 (N := N) (n := n) (ξ := ξ) (K := K) T c W μ
    (δ := fun j => δ + fun i ζ (u : Controls ℓ) => ((μ i * M.val (x (K.restrict u) j) (ζ * (Z.real (ξ j) * g)) : ℝ) : UnitAddCircle))
    (δ' := fun j => δ + fun i ζ u => μ i • ψ j (ζ * (Z.real (ξ j) * g)) u)
    (fun j => h.add ⟨fun i u => Continuous.measurable (by fun_prop), K, fun _ _ _ _ e => by simp only [K.dependsOn_restrict e]⟩)
    (fun j => h.add ⟨fun i u => (continuous_nsmul _).measurable.comp ((m j u).comp (measurable_mul_const _)), K, fun _ _ _ _ e => by simp only [d _ _ e]⟩)
    (fun _ _ _ _ _ e => by simp only [Pi.add_apply, dist_add_left, K.dependsOn_restrict e, d _ _ e]) g t fun i u B ε p => by
      obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (μ i : ℝ)
      refine (w (K.restrict u) B η q).mono le_rfl fun j ω y => ?_
      simp only [Pi.add_apply, dist_add_left, inv_mul_cancel_right, ← nsmul_eq_mul, AddCircle.coe_nsmul] at y
      rw [dist_eq_norm, ← nsmul_sub] at y
      simp only [d _ _ (e u), dist_eq_norm]
      exact lt_of_mul_lt_mul_left ((l.trans y).trans_le norm_nsmul_le) (by simp)
  filter_upwards [push, near.eventually_le_const q] with j push near
  have u {a y y' : ℝ} (o : 0 ≤ a) (h : a ≤ y + 5 * η) (k : y - y' ≤ η) : a ^ 2 ≤ y' ^ 2 + 12 * a * η := by nlinarith [sq_nonneg (a - y')]
  exact (Real.sq_sqrt (M.coh_nonneg W T c μ h)).ge.trans
    ((u (Real.sqrt_nonneg _) push (le_of_abs_le ((Flag.abs_norm_sub_le ..).trans near))).trans (add_le_add le_rfl l.le))

end FiniteCoverTheory.Rigid
