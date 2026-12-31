import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.SmoothingOperator
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.RightTranslations
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.Support

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix MeasureTheory
open scoped MatrixGroups

attribute [-simp] Complex.coe_smul

variable {n : ℕ} {x : Point n} {B T : FormOperator n} {W : Forms n} (δ : ℂ)

lemma K₁_mem (S : Subalgebra ℂ (FormOperator n)) (a : avg (newton n) δ ∈ S) (u : ∀ q, keep q ∈ S) (v : ∀ q, partner q ∈ S)
    (z : ∀ e j, contractOp e (zeta j) ∈ S) : K₁ δ ∈ S := by
  refine S.smul_mem (mul_mem ?_ (sum_mem fun j _ => mul_mem (z _ j) (z _ j))) _
  unfold smoothingCorrection
  induction (univ : Finset (Bool × Bool)).toList with
  | nil => exact a
  | cons q L h => have w := mul_mem (mul_mem (v q) h) (mul_mem (u q) (v q)); exact add_mem (mul_mem (u q) w) (mul_mem w (u q))

lemma commute_K₁ (a : Commute B (avg (newton n) δ)) (u : ∀ q, Commute B (keep q)) (v : ∀ q, Commute B (partner q))
    (z : ∀ e j, Commute B (contractOp e (zeta j))) : Commute B (K₁ δ) := by
  have (T : FormOperator n) : T ∈ Subalgebra.centralizer ℂ {B} ↔ Commute B T := by simp [Subalgebra.mem_centralizer_iff, commute_iff_eq]
  simp only [← this] at a u v z ⊢; exact K₁_mem δ _ a u v z

lemma keep_K₁ (q) : Commute (keep q) (K₁ δ : FormOperator n) := ((commute_keep_correction q _).mul_right (commute_keep_lefschetz q)).smul_right _

lemma base_K₁ {h : Coef n} (s : ∀ v, ∀ x ∈ dom n, h (hop v x) = h x) : Commute (mul h) (K₁ δ) := by
  have c (o e : Bool) (k) : Commute (mul h) (clOp o e k) := by cases o; exacts [mul_contractOp .., mul_wedgeOp ..]
  exact commute_K₁ δ (FormOperator.ext fun W x m => by simp [avg_apply _ _ _ m, s _ x m, ← integral_smul, smul_comm (h x)])
    (fun _ => c ..) (fun _ => c ..) fun _ _ => c false ..

theorem eqn_K₁ {b c} (h : IsEqn b c B) : Commute B (K₁ δ) := by
  rcases h with e | e | e
  · exact base_K₁ δ fun v x m => by simp [detAt_flatTranslate v m]
  · exact base_K₁ δ fun v x m => by simp [detAt_flatTranslate v m, yAt_flatTranslate v m]
  convert (base_K₁ δ (h := detCoef.bar e) fun v x m => by simp [detAt_flatTranslate v m]).mul_left (keep_K₁ (n := n) δ (true, e)) using 1
  exact FormOperator.ext fun W x _ => by simp [dyWedgeOperator, wedgeOp_apply, keep, clOp_apply, clAt, cl, kept, smul_sum, mul_smul, -Fintype.sum_sum_type]

lemma K₁_of (S : Subalgebra ℂ (FormOperator n)) (o : ops n ≤ S) (a : avg (newton n) δ ∈ S) (f : ∀ j i e, mul ((frameC j i).bar e) ∈ S) : K₁ δ ∈ S := by
  refine K₁_mem δ S a ?_ ?_ fun e j => ?_
  · rintro ⟨_ | _, e⟩
    · refine o (contractOp_mem e (Sum.elim pC (-βC)) (·.rec (fun i => (isBase_pCoord i).mem) fun i => neg_mem (βC_mem i)) ?_)
      rintro x m (_ | _) <;> simp [kept, eulerC, dualFrame_inl] <;> simp [dualFrame, sum_βC_mul m]
    refine o (wedgeOp_mem e (Sum.elim βC pC) (·.rec βC_mem fun i => (isBase_pCoord i).mem) ?_)
    rintro x - (_ | _) <;> simp [kept, coframe_inl] <;> simp [coframe, mul_comm]
  · rintro ⟨_ | _, e⟩; exacts [o (wedgeOp_inl_mem e dualP_mem_invariants), o (contractOp_timesG_mem e dualP_mem_invariants)]
  convert sum_mem (t := univ) fun i _ => mul_mem (f j i e)
    (o (sub_mem (IsGen.contract e (.inl i)).mem (mul_mem (βC_mem i e) (contractOp_timesG_mem e dualP_mem_invariants)))) using 1
  refine FormOperator.ext fun W x _ => ?_
  simp [contractOp_apply, zeta, dualFrame_inl, smul_add, sum_add_distrib, sum_smul, smul_sum, mul_smul, sub_eq_add_neg]
  rw [sum_comm]; simp only [smul_comm (tw e (frameC j _ x)) (tw e (βC _ x))]

theorem right_K₁ (γ : SL(n, ℂ)) : Commute (right γ) (K₁ δ) ∧ (∀ x, frame (rightAt γ x) = frame x) ∧
    ∀ v x, hop v (rightAt γ x) = rightAt γ (hop v x) := by
  have b (x : Point n) : beta (rightAt γ x) = beta x := funext fun i => by simp [beta_apply]
  have t (x : Point n) : tau (rightAt γ x) = tau x := rfl
  have f (x : Point n) : frame (rightAt γ x) = frame x := by simp only [frame, perp, dual, rad, rho, b, t, rightAt_p]
  have r (x : Point n) : rightAt γ x = mk (gm x * γ.1) x.2.1 (x.2.2 ᵥ* γ.1) := rfl
  have h (v) (x : Point n) : hop v (rightAt γ x) = rightAt γ (hop v x) := by
    simp only [hop, turn, b, t, f, rightAt_p]; simp [r, Matrix.mul_assoc]
  have c (T : FormOperator n) : T ∈ Subalgebra.centralizer ℂ {right γ} ↔ Commute (right γ) T := by simp [Subalgebra.mem_centralizer_iff, commute_iff_eq]
  refine ⟨(c _).1 (K₁_of δ _ (fun _ b => (c _).2 (right_ops γ b)) ((c _).2 (FormOperator.ext fun W x m => ?_)) fun j i e => (c _).2 (FormOperator.ext fun W x _ => ?_)), f, h⟩
  · simp only [Module.End.mul_apply, right_apply, avg_apply _ _ _ m, avg_apply _ _ _ ((rightAt_mem γ x).2 m)]
    rw [← (rightF γ).integral_comp_comm ((newton n).integrable_smul (contDiff_comp_flatTranslate W δ ((rightAt_mem γ x).2 m)).continuous)]; simp [h]
  · simp [right_apply, show frameC j i (rightAt γ x) = frameC j i x from congr(($(f x) *ᵥ Pi.single j 1) i)]

lemma scales_clOp (σ : Scaling) (o e : Bool) {h : Period n → Coef n} (k : ℂ)
    (s : ∀ a x, h a (rescale σ.c σ.d x) = k * (if o then (σ.on a)⁻¹ else σ.on a) * h a x) :
    clOp o e h ∈ σ.scales n (tw e k * if o then σ.t e else (σ.t e)⁻¹) := fun l W w x m => by
  simp only [clOp_apply, clAt, map_sum, map_smul, smul_sum, s]
  refine sum_congr rfl fun a _ => ?_
  have p := σ.ne e; have q := (map_ne_zero (tw e)).2 (σ.on_ne a)
  cases o
  · have := (inv_smul_eq_iff₀ (by simp [σ.factor_idx, p, q])).2 (contract_scaleF σ.factor (idx e a) (W (rescale σ.c σ.d x)))
    simp [cl, ← this, w x m, σ.factor_idx]; match_scalars; field_simp
  · simp [cl, scaleF_wedge, w x m, σ.factor_idx]; match_scalars; field_simp

theorem scales_K₁ (σ : Scaling) : K₁ δ ∈ σ.scales n (σ.t false * σ.t true)⁻¹ := by
  have c := σ.c_ne; have d := σ.d_ne; have r : (‖σ.c‖ : ℂ) ≠ 0 := by simpa
  have p (x : Point n) : gm (rescale σ.c σ.d x) = gm x ∧ (rescale σ.c σ.d x).2.1 = σ.c • x.2.1 ∧ (rescale σ.c σ.d x).2.2 = σ.d • x.2.2 := ⟨rfl, rfl, rfl⟩
  have b (x : Point n) : beta (rescale σ.c σ.d x) = σ.d • beta x := funext fun i => by simp [beta_apply, σ.beta]
  have t (x : Point n) : tau (rescale σ.c σ.d x) = σ.c⁻¹ • tau x := funext fun i => σ.dualP i x
  have l (c : ℂ) (s : Fin n → ℂ) : len (c • s) = ‖c‖ * len s := by simp [len, mul_pow, ← mul_sum]
  have ρ (x : Point n) : rho (rescale σ.c σ.d x) = rho x := by
    simp only [rho, b, p, l]; linear_combination (‖σ.c‖ * ‖σ.d‖ + 1) * len x.2.1 ^ 2 * len (beta x) ^ 2 * σ.norm
  have f (x : Point n) : frame (rescale σ.c σ.d x) = (‖σ.c‖ : ℂ) • frame x := by
    have a : perp (rescale σ.c σ.d x) = perp x := by simp [perp, t, p, c]
    have : vecMulVec (dual (rescale σ.c σ.d x)) (beta (rescale σ.c σ.d x)) = vecMulVec (dual x) (beta x) := by
      have : (‖σ.c‖ : ℂ) ^ 2 * (σ.d * star σ.d) = 1 := by rw [Complex.star_def, Complex.mul_conj', ← mul_pow, ← Complex.ofReal_mul, σ.norm]; simp
      simp only [dual, rad, ρ, b, p, l, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]; congr 1
      rw [Complex.ofReal_mul]; conv_rhs => rw [← one_mul (_ / _), ← this]
      ring
    simp only [frame, a, this, rad, ρ, p, l, smul_smul, Complex.ofReal_mul, mul_div_assoc]
  have a : avg (newton n) δ ∈ σ.scales n 1 := fun l W w x m => by
    let u : Flat n := Sum.elim (fun _ => ‖σ.c‖ * σ.d) fun _ => ‖σ.c‖ / σ.c
    have h (v : Flat n) : hop v (rescale σ.c σ.d x) = rescale σ.c σ.d (hop (u * v) x) := by
      have e : (u * v) ∘ .inl = (‖σ.c‖ * σ.d) • v ∘ .inl ∧ (u * v) ∘ .inr = (‖σ.c‖ / σ.c) • v ∘ .inr := ⟨rfl, rfl⟩
      have : turn (rescale σ.c σ.d x) (frame (rescale σ.c σ.d x) *ᵥ v ∘ .inl) = turn x (frame x *ᵥ (u * v) ∘ .inl) := by
        simp [turn, f, b, t, p, e, c, smul_mulVec, mulVec_smul, mul_assoc]; module
      simp only [hop, this]; generalize turn x _ = G
      apply point_ext₂ <;> simp only [p, gm_mk, mk_p, mk_a, ← smul_vecMul] <;> (try congr 1) <;>
        simp [f, b, t, e, smul_mulVec, mulVec_smul] <;> match_scalars <;> field_simp
    rw [avg_apply _ _ _ m, avg_apply _ _ _ (σ.mem m), ← (scaleF _).integral_comp_comm ((newton n).integrable_smul (contDiff_comp_flatTranslate W δ (σ.mem m)).continuous)]
    simp only [map_smul, h, w _ (flatTranslate_mem_dom _ m), smul_comm _ l, integral_smul, one_mul, mul_smul_comm]
    exact congrArg _ ((exists_newton n).choose_spec.choose_spec.1 u (by rintro (_ | _) <;> simp [u, σ.norm, c]) _ (contDiff_comp_flatTranslate W δ m).continuous)
  have g (k : Fin n) (x : Point n) : timesG dualP k (rescale σ.c σ.d x) = σ.c⁻¹ * timesG dualP k x := by simp [timesG_dual, t, p, smul_vecMul]
  have z (e : Bool) (j : Fin n) := scales_clOp σ false e (h := zeta j) (‖σ.c‖ / σ.c) fun a x => by
    rw [congrFun (zeta_eq j) a, congrFun (zeta_eq j) a]
    cases a <;> simp [f, b, t, p, smul_mulVec, smul_vecMul, Scaling.on, -mulVec_single, -mul_eq_mul_right_iff] <;> field_simp
  refine Submodule.smul_mem _ _ (σ.mul (k := 1) ?_ (sum_mem fun j _ => σ.mul (z false j) (z true j) ?_) (one_mul _))
  swap; simp [σ.conj_c]; field_simp
  unfold smoothingCorrection
  induction (univ : Finset (Bool × Bool)).toList with
  | nil => exact a
  | cons q L h =>
    obtain ⟨o, e⟩ := q
    have u := scales_clOp (n := n) σ o e (h := kept o) (if o then σ.c * σ.d else 1) fun a x => by
      cases o
      · rw [congrFun kept_false a, congrFun kept_false a]; cases a <;> simp [p, Scaling.on]
      · rw [congrFun kept_true a, congrFun kept_true a]; cases a <;> simp [p, b, Scaling.on, mulVec_smul, -mul_eq_mul_right_iff] <;> field_simp
    have v := scales_clOp (n := n) σ (!o) e (h := mate o) (if o then σ.c * σ.d else 1)⁻¹ fun a x => by
      cases o <;> cases a <;> simp [mate, g, σ.dualP, Scaling.on, -mul_eq_mul_right_iff]; field_simp
    have one : (tw e (if o then σ.c * σ.d else 1) * if o then σ.t e else (σ.t e)⁻¹) *
        (tw e (if o then σ.c * σ.d else 1)⁻¹ * if !o then σ.t e else (σ.t e)⁻¹) = 1 := by
      rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀] <;> cases o <;> simp [σ.ne e, c, d]
    have w := σ.mul (σ.mul v h (mul_one _)) (σ.mul u v one) (mul_one _)
    exact add_mem (σ.mul u w one) (σ.mul w u ((mul_comm ..).trans one))

lemma rho_le_mul_rho_flatTranslate_add (v : Flat n) (m : x ∈ dom n) : Newton.rho x ≤ (n + n * n) * Newton.rho (hop v x) + ‖yAt x‖ := by
  have t (i j : Fin n) : ‖x.2.1 i * tau x j‖ ≤ 1 := by
    have := len_pos m.1
    simpa [tau_eq, mul_left_comm ‖x.2.1 i‖, inv_mul_le_iff₀ (pow_pos this 2), ← sq] using
      mul_le_mul (Newton.norm_le_len x.2.1 i) (Newton.norm_le_len x.2.1 j) (norm_nonneg _) this.le
  have r (i j : Fin n) : ‖x.2.1 i * beta (hop v x) j‖ ≤ n * Newton.rho (hop v x) := by
    have := norm_sum_le_of_le univ fun k _ => norm_mul_le_of_le (t i k) (norm_le_pi_norm (fun a : Fin n × Fin n => (hop v x).2.1 a.1 * βC a.2 (hop v x)) (k, j))
    convert this using 1
    · rw [← mul_one (_ * _), ← tau_dotProduct_flatTranslate v m, dotProduct, mul_sum, beta_apply]; exact congrArg _ (sum_congr rfl fun _ _ => by ring)
    · simp [Newton.rho]
  refine (pi_norm_le_iff_of_nonneg (by unfold Newton.rho; positivity)).2 fun ⟨i, j⟩ => ?_
  convert norm_add_le_of_le (r i j) (norm_mul_le_of_le (t i j) (norm_sub_le_of_le (le_refl ‖yAt x‖) (norm_sum_le_of_le univ fun k _ => r k k))) using 1
  · rw [← dotProduct, dotProduct_comm, beta_flatTranslate v m, ← beta_apply]; congr 1; simp [tau_p m, beta_p]; ring
  · simp; ring

variable (n) in
def spreads : Subalgebra ℂ (ℝ → FormOperator n) where
  carrier := {T | ∀ r, ∃ s, ∀ R ≥ 1, ∀ W ∈ within n (r * R), T R W ∈ within n (s * R)}
  mul_mem' a b r := let ⟨s, p⟩ := b r; (a s).imp fun _ q R h W w => q R h _ (p R h W w)
  add_mem' a b r := let ⟨s, p⟩ := a r; let ⟨t, q⟩ := b r; ⟨max s t, fun R h W w =>
    add_mem (within_mono (by gcongr; exact le_sup_left) (p R h W w)) (within_mono (by gcongr; exact le_sup_right) (q R h W w))⟩
  algebraMap_mem' c r := ⟨r, fun _ _ _ w => Submodule.smul_mem _ c w⟩

lemma diff_spreads (b : B ∈ diffOps n) : (fun _ => B) ∈ spreads n := fun r => ⟨r, fun _ _ => diffOps_within b⟩

lemma mild_spreads {T} (t : T ∈ mild n) : T ∈ spreads n := fun r => let ⟨C, c⟩ := mild_within t
  ⟨r + C, fun R h W w => by simpa [abs_of_pos (one_pos.trans_le h), add_mul] using c R _ W w⟩

lemma K₁_spreads (δ : ℝ → ℂ) : (fun R => K₁ (δ R)) ∈ spreads n := by
  have c (o e : Bool) (h) : (fun _ => clOp o e h) ∈ spreads n := diff_spreads (sum_mem fun _ _ => mul_mem (mul_mem_diffOps _) (cliff_mem_diffOps _))
  have m : (fun R => smoothingCorrection (avg (newton n) (δ R))) ∈ spreads n := by
    unfold smoothingCorrection
    induction (univ : Finset (Bool × Bool)).toList with
    | nil =>
      refine fun r => ⟨(n + n * n) * r + 1, fun R h W w x m l => ?_⟩
      have (v : Flat n) : W (hop v x) = 0 := w _ (flatTranslate_mem_dom v m) (by
        rw [yAt_flatTranslate v m]; by_contra! o
        nlinarith [rho_le_mul_rho_flatTranslate_add v m, mul_le_mul_of_nonneg_left o (by positivity : (0 : ℝ) ≤ n + n * n), norm_nonneg (yAt x)])
      simp [avg_apply _ _ _ m, this]
    | cons q L h =>
      have u := c q.1 q.2 (kept q.1); have v := c (!q.1) q.2 (mate q.1)
      have w := mul_mem (mul_mem v h) (mul_mem u v)
      convert add_mem (mul_mem u w) (mul_mem w u) using 1; ext1; simp only [List.foldr_cons, Pi.add_apply, Pi.mul_apply]; rfl
  refine fun r => (mul_mem m (sum_mem (t := univ) fun j _ => mul_mem (c false false (zeta j)) (c false true (zeta j))) r).imp
    fun s p R h W w => Submodule.smul_mem _ _ ?_
  have := p R h W w; simp only [Pi.mul_apply, Finset.sum_apply] at this; exact this

lemma smoother_spreads (ε : ℝ → ℝ) (L) : (fun R => smoother (ε R) L) ∈ spreads n ∧ (fun R => homotopy (ε R) L) ∈ spreads n := by
  induction L with
  | nil => exact ⟨one_mem _, zero_mem _⟩
  | cons d L h =>
    have k := K₁_spreads (n := n) fun R => ε R ^ d
    have p := diff_spreads (ops_le (d₁_mem (n := n))); have q := diff_spreads (ops_le (d₂_mem (n := n)))
    refine ⟨?_, add_mem h.2 (mul_mem k h.1)⟩
    convert mul_mem (sub_mem (one_mem _) (sub_mem (add_mem (sub_mem (mul_mem (mul_mem p q) k) (mul_mem (mul_mem p k) q))
      (mul_mem (mul_mem q k) p)) (mul_mem (mul_mem k q) p))) h.1 using 1
    ext1; simp only [smoother_cons, hat, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]

structure Fine (d : ℤ) (T : FormOperator n) : Prop where
  right (γ : SL(n, ℂ)) : Commute (right γ) T
  scales (σ : Scaling) : T ∈ σ.scales n ((σ.t false * σ.t true) ^ d)
  leaf (k : ℤ) : ∀ W ∈ onLeaf n k, T W ∈ onLeaf n k
  ideal (b c : ℂ) : ∀ W ∈ ideal n b c, T W ∈ ideal n b c
  dy : Commute (dyWedgeOperator false * dyWedgeOperator true) T

lemma commute_dyWedge_differentials : Commute (dyWedgeOperator false * dyWedgeOperator true) (d₁ : FormOperator n) ∧ Commute (dyWedgeOperator false * dyWedgeOperator true) (d₂ : FormOperator n) := by
  constructor <;> exact LinearMap.ext fun W => by simp [d₁, d₂, del_dyWedgeOperator, theta_dyWedgeOperator]

namespace Fine

variable {d e j : ℤ}

lemma zero : Fine d (0 : FormOperator n) := ⟨by simp, by simp, by simp, by simp, by simp⟩
lemma one : Fine 0 (1 : FormOperator n) := ⟨by simp, fun σ => by simpa using σ.one, by simp, by simp, by simp⟩

lemma add (a : Fine d B) (b : Fine d T) : Fine d (B + T) := ⟨fun γ => (a.1 γ).add_right (b.1 γ), fun σ => add_mem (a.2 σ) (b.2 σ),
  fun k W w => add_mem (a.3 k W w) (b.3 k W w), fun c k W w => add_mem (a.4 c k W w) (b.4 c k W w), a.5.add_right b.5⟩

lemma sub (a : Fine d B) (b : Fine d T) : Fine d (B - T) := ⟨fun γ => (a.1 γ).sub_right (b.1 γ), fun σ => sub_mem (a.2 σ) (b.2 σ),
  fun k W w => sub_mem (a.3 k W w) (b.3 k W w), fun c k W w => sub_mem (a.4 c k W w) (b.4 c k W w), a.5.sub_right b.5⟩

lemma mul (a : Fine d B) (b : Fine e T) (h : d + e = j := by omega) : Fine j (B * T) :=
  ⟨fun γ => (a.1 γ).mul_right (b.1 γ), fun σ => σ.mul (a.2 σ) (b.2 σ) (by rw [← h, zpow_add₀ (mul_ne_zero (σ.ne _) (σ.ne _))]),
    fun k W w => a.3 k _ (b.3 k W w), fun c k W w => a.4 c k _ (b.4 c k W w), a.5.mul_right b.5⟩

lemma sum {T : ℕ → FormOperator n} (s : Finset ℕ) (t : ∀ i, Fine d (T i)) : Fine d (∑ i ∈ s, T i) := sum_induction _ _ (fun _ _ => add) zero fun i _ => t i

lemma dd : Fine 1 (d₁ * d₂ : FormOperator n) := ⟨fun γ => right_made γ d_one_mul_d_two_mem_generated, fun σ => σ.mul σ.d₁ σ.d₂, fun _ _ => made_onLeaf d_one_mul_d_two_mem_generated,
  fun _ _ _ => made_ideal d_one_mul_d_two_mem_generated, commute_dyWedge_differentials.1.mul_right commute_dyWedge_differentials.2⟩

lemma hat (a : Fine (-1) T) : Fine 0 (hat T) := by
  have c {A : FormOperator n} (p : Commute A d₁) (q : Commute A d₂) (t : Commute A T) : Commute A (Newton.hat T) :=
    ((((p.mul_right q).mul_right t).sub_right ((p.mul_right t).mul_right q)).add_right ((q.mul_right t).mul_right p)).sub_right ((t.mul_right q).mul_right p)
  refine ⟨fun γ => c (right_ops γ d₁_mem) (right_ops γ d₂_mem) (a.1 γ), fun σ => by simpa using σ.hat (by simpa using a.2 σ), fun k W w => ?_,
    fun b c W w => ?_, c commute_dyWedge_differentials.1 commute_dyWedge_differentials.2 a.5⟩
  · have p {W} (w : W ∈ onLeaf n (k + 1)) : d₁ W ∈ onLeaf n k := by simpa using d₁_onLeaf w
    have q {W} (w : W ∈ onLeaf n (k - 1)) : d₂ W ∈ onLeaf n k := by simpa using d₂_onLeaf w
    exact sub_mem (add_mem (sub_mem (p (d₂_onLeaf (a.3 _ _ w))) (p (a.3 _ _ (d₂_onLeaf w)))) (q (a.3 _ _ (d₁_onLeaf w)))) (a.3 _ _ (q (d₁_onLeaf w)))
  · exact sub_mem (add_mem (sub_mem (d₁_ideal (d₂_ideal (a.4 b c _ w))) (d₁_ideal (a.4 b c _ (d₂_ideal w))))
      (d₂_ideal (a.4 b c _ (d₁_ideal w)))) (a.4 b c _ (d₂_ideal (d₁_ideal w)))

lemma K₁ : Fine (-1) (K₁ δ : FormOperator n) := by
  refine ⟨fun γ => (right_K₁ δ γ).1, fun σ => by simpa using scales_K₁ δ σ, fun k W w => ⟨fun σ h => ?_, fun e => ?_⟩,
    fun b c W w => keeps_ideal (fun B V h => ?_) w, (eqn_K₁ δ (.dy (b := 0) (c := 0) _)).mul_left (eqn_K₁ δ (.dy (b := 0) (c := 0) _))⟩
  · simpa [h] using scales_K₁ δ σ _ W (w.1 σ h)
  · exact congr($((keep_K₁ δ (false, e)).eq) W).trans (by rw [Module.End.mul_apply, show keep (false, e) W = 0 from w.2 e, map_zero])
  · rw [← Module.End.mul_apply, ← (eqn_K₁ δ h).eq]; exact h.mem _

lemma smoother (ε L) : Fine 0 (smoother ε L : FormOperator n) ∧ Fine (-1) (homotopy ε L : FormOperator n) := by
  induction L with
  | nil => exact ⟨one, zero⟩
  | cons d L h => exact ⟨(one.sub (K₁ _).hat).mul h.1, h.2.add ((K₁ _).mul h.1)⟩

lemma newton (R) : Fine 0 (P R : FormOperator n) ∧ Fine (-1) (K R : FormOperator n) := by
  have m : K₀ R ∈ made n := Algebra.subset_adjoin (.inr ⟨R, .inl rfl⟩)
  have k : Fine (-1) (K₀ R : FormOperator n) := ⟨fun γ => right_made γ m, fun σ => by simpa using σ.K₀ R, fun _ _ => made_onLeaf m,
    fun _ _ _ => made_ideal m, (dyWedgeOperator_K₀ _ R).mul_left (dyWedgeOperator_K₀ _ R)⟩
  have (i : ℕ) : Fine 0 ((1 - Newton.hat (K₀ R) : FormOperator n) ^ i) := by induction i with | zero => exact one | succ i h => exact h.mul (one.sub k.hat)
  exact ⟨this _, k.mul (sum _ this)⟩

lemma Z (j) : Fine 0 (Z j : FormOperator n) :=
  (newton _).1.add (dd.mul (e := -1) (sum _ fun _ => ((newton _).1.mul (newton _).2).sub ((newton _).2.mul (newton _).1)))

end Fine

end FormsAsCovers.Infinity.Tail
