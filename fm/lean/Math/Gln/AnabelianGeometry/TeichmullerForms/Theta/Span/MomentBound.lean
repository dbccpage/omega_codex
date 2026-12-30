import Gln.AnabelianGeometry.TeichmullerForms.Theta.Span.Schroedinger
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Span.LaplaceMethod
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Product
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Span
open Finset Matrix Siegel Siegel.Theta ComplexConjugate Filter Topology
open PadicInt (toZModPow)
open scoped NNReal InnerProductSpace

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n] {k : ℕ}

def characteristic (b : n ⊕ n → ZMod (p ^ (2 * k))) (i : n ⊕ n) : ℚ_[p] := 2 * (b i).val / p ^ k

def IsQuasiperiodic {R : Type} (θ : (n ⊕ n → ℚ_[p]) → R) : Prop :=
  ∀ y m, ‖m‖ ≤ 1 → ‖(pairing y m + splitForm m) / 2‖ ≤ 1 → θ (y + m) = θ y

theorem IsQuasiperiodic.apply_eq {R : Type} {θ : (n ⊕ n → ℚ_[p]) → R} (h : IsQuasiperiodic θ)
    (a : n ⊕ n → ℤ_[p]) {b : n ⊕ n → ZMod (p ^ (2 * k))} (e : ∀ i, toZModPow _ (a i) = b i) :
    θ (fun i => 2 * a i / p ^ k) = θ (characteristic b) := by
  have : (p : ℚ_[p]) ≠ 0 := mod_cast hp.out.ne_zero
  have H (i) : (p : ℤ_[p]) ^ (2 * k) ∣ a i - (b i).val := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, e,
      ZMod.natCast_zmod_val, sub_self]
  choose m hm using H
  rw [← h (characteristic b) (fun i => ((2 : ℕ) * p ^ k * m i : ℤ_[p]))
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => PadicInt.norm_le_one _)]
  · congr 1; ext i
    simp only [eq_add_of_sub_eq (hm i), Pi.add_apply, characteristic, PadicInt.coe_mul, PadicInt.coe_add,
      PadicInt.coe_pow, PadicInt.coe_natCast]
    field_simp; ring
  refine le_of_eq_of_le (congrArg norm ?_)
    ((2 : ℕ) * (pairing (fun i => ((b i).val : ℤ_[p])) m + p ^ (2 * k) * splitForm m) : ℤ_[p]).2
  simp only [pairing, splitForm, characteristic, PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_pow,
    PadicInt.coe_natCast, PadicInt.coe_sum, Finset.mul_sum, ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun _ _ => by field_simp; ring

variable [DecidableEq n]

theorem IsQuasiperiodic.apply_act {R : Type} {θ : (n ⊕ n → ℚ_[p]) → R} (h : IsQuasiperiodic θ)
    (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (b : n ⊕ n → ZMod (p ^ (2 * k))) :
    θ (act u (characteristic b)) = θ (characteristic ((toZModPow (2 * k)).mapMatrix u *ᵥ b)) := by
  refine Eq.trans (congrArg θ (funext fun i => ?_)) (h.apply_eq (u *ᵥ fun i => (b i).val) fun i => ?_)
  · simp only [act, mulVec, dotProduct, characteristic, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_natCast,
      Finset.mul_sum, sum_div]
    exact sum_congr rfl fun j _ => by change (u i j : ℚ_[p]) * _ = _; ring
  · simp only [RingHom.map_mulVec, Function.comp_def, map_natCast, ZMod.natCast_zmod_val, RingHom.mapMatrix_apply]

omit [DecidableEq n] in
theorem isQuasiperiodic_theta (τ : Matrix n n ℂ) : IsQuasiperiodic (theta (p := p) τ) := fun y m h₁ h₂ => by
  classical rw [theta_add_integral τ y h₁, stdChar_eq_one h₂, one_mul]

variable (p k) in
theorem hasAmbiguity_theta {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) (κ : ℂ) :
    HasAmbiguity (N := p ^ (2 * k)) (p ^ k) (fun b => κ * theta τ (characteristic b))
      fun c m => (‖κ‖ ^ 2 : ℝ) * productCoeff τ (fun i => 2 * (c i).val / p ^ k) m := by
  intro c b
  have h₀ : (p : ℚ) ≠ 0 := mod_cast hp.out.ne_zero
  have hχ (z : ℤ) : ZMod.stdAddChar (z : ZMod (p ^ (2 * k))) = stdChar p (z / p ^ (2 * k) : ℚ) := by
    rw [stdChar_ratCast ⟨2 * k, z, by field_simp⟩, ZMod.stdAddChar_coe, e, mul_div_assoc]; simp
  convert (hasSum_theta_add_mul_conj (p := p) hτ (a := fun i => 2 * (c i).val / p ^ k)
    (fun i => ⟨k, (c i).val, by push_cast; field_simp⟩) (characteristic b)).mul_left (κ * conj κ) using 1
  · ext m
    have e : pairing (Int.cast ∘ frequency (p ^ k) c m - (c + c)) b =
        (pairing (fun i => 2 * (p ^ k * m i + (c i).val)) fun i => (b i).val : ℤ) := by
      simp only [pairing, frequency, Pi.sub_apply, Pi.add_apply, Function.comp_apply]
      push_cast [ZMod.natCast_zmod_val]
      exact sum_congr rfl fun _ _ => by ring
    rw [e, hχ, Complex.mul_conj', mul_assoc]
    simp only [pairing, characteristic]
    push_cast
    have : (p : ℚ_[p]) ≠ 0 := mod_cast hp.out.ne_zero
    rw [sum_div]
    congr 4; ext; field_simp; ring
  · dsimp only
    rw [map_mul, mul_mul_mul_comm, ← (isQuasiperiodic_theta τ).apply_eq (b := b + c) (fun i => ((b i).val + (c i).val : ℕ))
      fun i => by rw [map_natCast]; simp]
    congr 3; ext i
    simp only [Pi.add_apply, characteristic]; push_cast; ring

structure IsModerate (B : ℝ) (τ : Matrix n n ℂ) (κ : ℂ) : Prop where
  mem : τ ∈ upperHalfSpace n
  lower : B⁻¹ ≤ ‖κ‖ ^ 2 * meanSquare τ
  upper : ‖κ‖ ^ 2 * meanSquare τ ≤ B
  decay : ∀ x, weight τ x ≤ Real.exp (-(B⁻¹ * x ⬝ᵥ x))

theorem eventually_isModerate (hC : Continuity p n) {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ}
    (h : IsThetaNull ψ ϑ) (h₀ : ϑ ≠ 0) : ∀ᶠ q : ℝ × _ in atTop ×ˢ 𝓝 ϑ, IsThetaNull ψ q.2 →
      ∃ τ u κ, IsMarking ψ u ∧ IsModerate q.1 τ κ ∧ ∀ y, q.2 y = κ * theta τ (act u y) := by
  obtain ⟨τ, u, h⟩ := h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h₀
  have hθ := right_ne_zero_of_mul (h.eq.choose_spec y ▸ hy)
  have cre := continuous_id.matrix_map (m := n) (n := n) Complex.continuous_re
  have cim := continuous_id.matrix_map (m := n) (n := n) Complex.continuous_im
  have cact : Continuous fun u => act u y :=
    (continuous_id.matrix_map continuous_subtype_val).matrix_mulVec continuous_const
  have hloc : ∀ᶠ z in 𝓝 (act u y), ∀ τ, theta τ z = theta τ (act u y) := by
    have : Tendsto (fun m => ‖(pairing (act u y) m + splitForm m) / 2‖) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by unfold pairing splitForm; fun_prop) _ _ (by simp [pairing, splitForm])
    rw [← map_add_left_nhds_zero, eventually_map]
    exact ((tendsto_norm_zero.eventually_le_const one_pos).and (this.eventually_le_const one_pos)).mono
      fun m h τ => isQuasiperiodic_theta τ _ m h.1 h.2
  have cθ := continuousAt_theta (isPositive_of_posDef h.mem.2) (act u y)
  have cμ : ContinuousAt meanSquare τ :=
    (cim.const_smul (2 : ℝ)).matrix_det.sqrt.continuousAt.inv₀ (inv_pos.1 (meanSquare_pos h.mem)).ne'
  have cinv := (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (isUnit_det_im h.mem).unit)).tendsto.comp
    (cim.tendsto τ)
  have cM : ContinuousAt metric τ := ((continuous_snd.matrix_fromBlocks (continuous_snd.mul cre.fst').neg
    (cre.fst'.mul continuous_snd).neg (cim.fst'.add ((cre.fst'.mul continuous_snd).mul cre.fst'))).tendsto _).comp
      (tendsto_id.prodMk_nhds cinv)
  obtain ⟨c, hc, hM⟩ := (isPositive_of_posDef (posDef_metric h.mem)).eventually_le
  have lim := (((((continuous_apply y).tendsto ϑ).comp tendsto_fst).div (cθ.tendsto.comp tendsto_snd) hθ).norm.pow 2).mul
    (cμ.tendsto.comp tendsto_snd)
  obtain ⟨a, ha, ha'⟩ := exists_between (mul_pos (pow_pos (norm_pos_iff.2 (div_ne_zero hy hθ)) 2) (meanSquare_pos h.mem))
  obtain ⟨b, hb⟩ := exists_gt (‖ϑ y / theta τ (act u y)‖ ^ 2 * meanSquare τ)
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.1 (lim.eventually (Icc_mem_nhds ha' hb))
  filter_upwards [((eventually_ge_atTop b).and (tendsto_inv_atTop_zero.eventually_le_const (lt_min ha hc))).prod_mk
    (hU.and (hC ψ ϑ τ u h₀ h _ (prod_mem_nhds (hV.and ((cθ.eventually_ne hθ).and (cM.eventually hM)))
      ((cact.tendsto u).eventually hloc))))]
  rintro ⟨B, ϑ'⟩ ⟨⟨hB, hB'⟩, h₁, h₂⟩ h₃
  obtain ⟨⟨τ', u'⟩, ⟨⟨h₄, h₅, h₆⟩, h₇⟩, hτ', hu', κ, e⟩ := h₂ h₃
  have : ‖ϑ' y / theta τ' (act u y)‖ ^ 2 * meanSquare τ' ∈ Set.Icc a b := hUV h₁ h₄
  dsimp only at e hB'
  rw [e, h₇ τ', mul_div_cancel_right₀ _ h₅] at this
  refine ⟨τ', u', κ, hu', ⟨hτ', (le_min_iff.1 hB').1.trans this.1, this.2.trans hB, fun x => ?_⟩, e⟩
  exact Real.exp_le_exp.2 (neg_le_neg ((mul_le_mul_of_nonneg_right (le_min_iff.1 hB').2
    (dotProduct_star_self_nonneg x)).trans ((h₆ x).trans
      (le_mul_of_one_le_left (lengthSq_nonneg hτ' x) Real.one_le_pi_div_two))))

theorem IsModerate.norm_le {B : ℝ} {τ : Matrix n n ℂ} {κ : ℂ} (h : IsModerate B τ κ) (a m) :
    ‖(‖κ‖ ^ 2 : ℝ) * productCoeff τ a m‖ ≤ B * Real.exp (-(B⁻¹ * (Int.cast ∘ m + a) ⬝ᵥ (Int.cast ∘ m + a))) := by
  rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _), norm_productCoeff h.mem, ← mul_assoc]
  exact mul_le_mul_of_nonneg h.upper (h.decay _) (mul_nonneg (sq_nonneg _) (meanSquare_pos h.mem).le) (Real.exp_pos _).le

variable (p n)

theorem eventually_le_mean {B : ℝ} (hB : 0 < B) : ∀ᶠ k in atTop, ∀ τ κ, IsModerate B τ κ → B⁻¹ / 2 ≤
    (∑ b : n ⊕ n → ZMod (p ^ (2 * k)), ‖κ * theta τ (characteristic b)‖ ^ 2) /
      (p ^ (2 * k) : ℕ) ^ Fintype.card (n ⊕ n) := by
  have hu := (summable_exp_neg_dotProduct (ι := n ⊕ n) (inv_pos.2 hB)).mul_left B
  obtain ⟨S, hS⟩ := hu.vanishing (Iic_mem_nhds (half_pos (inv_pos.2 hB)))
  filter_upwards [S.eventually_all.2 fun m _ => eventually_all.2 fun i =>
    (tendsto_pow_atTop_atTop_of_one_lt (r := (p : ℤ)) (mod_cast hp.out.one_lt)).eventually_gt_atTop |2 * m i|]
    with k hk τ κ h
  refine ge_of_tendsto (hasAmbiguity_theta p k h.mem κ).hasSum_norm_sq ((eventually_ge_atTop {0}).mono fun T hT => ?_)
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, ← Pi.zero_def]
  rw [← add_sum_erase T _ (singleton_subset_iff.1 hT), ite_eq_left (by simp), productCoeff_zero, signedWeight_zero,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re, mul_one, ← sum_filter,
    ← sub_half, sub_eq_add_neg]
  refine add_le_add h.lower (neg_le_of_abs_le ((abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun m _ => ?_)
    (hS _ (disjoint_left.2 fun m hm hmS => ?_)))))
  · simpa only [add_zero] using (Complex.abs_re_le_norm _).trans (h.norm_le 0 m)
  refine ne_of_mem_erase (mem_filter.1 hm).1 (funext fun i => ?_)
  have := (mem_filter.1 hm).2 i
  rw [two_mul k, pow_add, Nat.cast_mul, mul_left_comm, mul_dvd_mul_iff_left (by simp [hp.out.ne_zero])] at this
  simpa using Int.eq_zero_of_abs_lt_dvd this (mod_cast hk m hmS i)

theorem exists_majorant {B : ℝ} (hB : 0 < B) : ∃ u : (n ⊕ n → ℤ) → ℝ≥0, Summable u ∧ ∀ j τ κ, IsModerate B τ κ →
    ∀ (c : n ⊕ n → ZMod (p ^ (2 * (j + 1)))) m,
      ‖(‖κ‖ ^ 2 : ℝ) * productCoeff τ (fun i => 2 * (c i).val / p ^ (j + 1)) m‖ ≤
        u (frequency (p ^ (j + 1)) c m · / (p ^ j : ℕ)) := by
  have h₀ : (0 : ℝ) < p := mod_cast hp.out.pos
  obtain ⟨a, ha, e⟩ : ∃ a > 0, B⁻¹ = a * (8 * p ^ 2) := ⟨B⁻¹ / (8 * p ^ 2), by positivity, by field_simp⟩
  refine ⟨_, (((summable_exp_neg_dotProduct (ι := n ⊕ n) ha).mul_left (Real.exp (a * ∑ _i : n ⊕ n, 2))).mul_left
    B).toNNReal, fun j τ κ h c m => (h.norm_le _ _).trans (le_trans ?_ (Real.le_coe_toNNReal _))⟩
  rw [← Real.exp_add, e, mul_assoc a, ← mul_neg, ← mul_neg a, ← mul_add]
  gcongr B * Real.exp (a * ?_)
  simp only [dotProduct, Finset.mul_sum, ← sum_neg_distrib, ← sum_add_distrib, Function.comp_apply, Pi.add_apply]
  refine sum_le_sum fun i _ => ?_
  have : frequency (p ^ (j + 1)) c m i / (p ^ j : ℕ) = ⌊2 * p * (m i + 2 * (c i).val / p ^ (j + 1) : ℝ)⌋ := by
    rw [← Int.floor_intCast (R := ℝ) (frequency _ c m i), ← Int.floor_div_natCast, frequency]
    congr 1; push_cast; field_simp; ring
  rw [this]
  generalize (m i + 2 * (c i).val / p ^ (j + 1) : ℝ) = x
  nlinarith [Int.floor_le (2 * p * x), Int.lt_floor_add_one (2 * p * x), sq_nonneg (4 * p * x - ⌊2 * p * x⌋)]

variable {p n}

variable (k) in
def thetaVector (t : ℝ) (ϑ : (n ⊕ n → ℚ_[p]) → ℂ) : EuclideanSpace ℂ (n ⊕ n → ZMod (p ^ (2 * k))) :=
  (t : ℂ) • .toLp 2 fun b => ϑ (characteristic b)

theorem inner_thetaVector (t : ℝ) (ϑ ϑ' : (n ⊕ n → ℚ_[p]) → ℂ) : ⟪thetaVector k t ϑ', thetaVector k t ϑ⟫_ℂ =
    (t ^ 2 : ℝ) * ∑ b : n ⊕ n → ZMod (p ^ (2 * k)), ϑ (characteristic b) * conj (ϑ' (characteristic b)) := by
  rw [thetaVector, thetaVector, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, sq,
    Complex.ofReal_mul]
  rfl

theorem sum_mulVec {N : ℕ} [NeZero N] {M : Type} [AddCommMonoid M] {γ : Matrix (n ⊕ n) (n ⊕ n) (ZMod N)}
    (h : IsUnit γ) (f : (n ⊕ n → ZMod N) → M) : ∑ b, f (γ *ᵥ b) = ∑ b, f b :=
  (mulVec_injective_of_isUnit h).bijective_of_finite.sum_comp f

theorem exists_theta_moment (hC : Continuity p n) {ψ : ℚ_[p] → ℂ} {K : Set ((n ⊕ n → ℚ_[p]) → ℂ)}
    (hK : IsCompact K) (h : ∀ ϑ ∈ K, IsThetaNull ψ ϑ ∧ ϑ ≠ 0) : ∃ r ≠ 0, ∃ C ≥ 1, ∀ᶠ k in atTop, ∃ t, ∀ ϑ₀ ∈ K,
      1 ≤ ‖thetaVector k t ϑ₀‖ ∧ ∀ ϑ ∈ K, ∀ (G : Type) [Fintype G] (ρ : G → Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]),
        (∀ g, IsSimilitude 1 (ρ g)) → (fun g => (toZModPow (2 * k)).mapMatrix (ρ g)).Injective →
          ∑ g, ‖⟪thetaVector k t ϑ₀, thetaVector k t (ϑ ∘ act (ρ g))⟫_ℂ‖ ^ r ≤ C := by
  obtain ⟨B, hB, hmod⟩ := ((eventually_gt_atTop 0).and (eventually_forall_mem hK (P := fun B ϑ => IsThetaNull ψ ϑ →
    ∃ τ u κ, IsMarking ψ u ∧ IsModerate B τ κ ∧ ∀ y, ϑ y = κ * theta τ (act u y))
      fun ϑ hϑ => eventually_isModerate hC (h ϑ hϑ).1 (h ϑ hϑ).2)).exists
  obtain ⟨w, ⟨U, hU⟩, hw⟩ := exists_majorant p n hB
  obtain ⟨r, hr, C, hshare⟩ := exists_share_moment (n ⊕ n) (p ^ 2)
  have hp₀ := hp.out.pos
  refine ⟨2 * r, by omega, max 1 (((2 * B * U) ^ 2 * (2 / p) ^ Fintype.card (n ⊕ n)) ^ r * C), le_max_left _ _, ?_⟩
  filter_upwards [eventually_le_mean p n hB, eventually_gt_atTop 0] with k hmean hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 hk
  have eN : p ^ (2 * (j + 1)) = p ^ 2 * (p ^ j) ^ 2 := by ring
  obtain ⟨s, hs, hbox⟩ := hshare (p ^ j) (p ^ (2 * (j + 1))) (by positivity)
    (by rw [eN]; gcongr; nlinarith [hp.out.two_le]) eN.le
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 2 = 2 * B / (p ^ (2 * (j + 1)) : ℕ) ^ Fintype.card (n ⊕ n) :=
    ⟨_, Real.sq_sqrt (by positivity)⟩
  refine ⟨t, fun ϑ₀ h₀ => ?_⟩
  obtain ⟨τ₀, u₀, κ₀, ⟨ν₀, hu₀, hν₀⟩, m₀, e₀⟩ := hmod ϑ₀ h₀ (h ϑ₀ h₀).1
  let red := (toZModPow (p := p) (2 * (j + 1))).mapMatrix (m := n ⊕ n)
  refine ⟨?_, fun ϑ h₁ G _ ρ hρ hinj => le_max_of_le_right ?_⟩
  · rw [← one_le_sq_iff₀ (norm_nonneg _), thetaVector, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [e₀, (isQuasiperiodic_theta τ₀).apply_act, Complex.norm_real, Real.norm_eq_abs, sq_abs, ht]
    rw [sum_mulVec (hu₀.isUnit.map red) fun b => ‖κ₀ * theta τ₀ (characteristic b)‖ ^ 2, div_mul_comm]
    grw [← hmean τ₀ κ₀ m₀]
    field_simp; rfl
  obtain ⟨τ, u, κ, ⟨ν, hu, hν⟩, m, e⟩ := hmod ϑ h₁ (h ϑ h₁).1
  obtain rfl : ν = ν₀ := Units.ext <| Subtype.ext <| sub_eq_zero.1 <| by_contra fun hne => by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm ℚ_[p]
    refine hx.not_ge (stdChar_eq_one_iff.1 ?_)
    rw [← mul_div_cancel₀ x hne, sub_mul, AddChar.map_sub_eq_div, ← hν, hν₀, div_self (stdChar_ne_zero _)]
  let γ (g) := red (u * ρ g * u₀⁻¹)
  have hγ (g) : γ g * red u₀ = red u * red (ρ g) := by
    rw [← map_mul, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hu₀.isUnit), map_mul]
  have hsum : ∑ g, (s (γ g) : ℝ) ^ r ≤ C := by
    rw [← sum_image (f := fun γ => (s γ : ℝ) ^ r) (g := γ) fun a _ b _ e =>
      hinj ((hu.isUnit.map red).mul_left_cancel (by rw [← hγ, e, hγ]))]
    exact (sum_le_univ_sum_of_nonneg fun _ => by positivity).trans hs
  grw [← hsum, Finset.mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [pow_mul _ 2 r, ← mul_pow]
  gcongr ?_ ^ r
  have := (hasAmbiguity_theta p (j + 1) m.mem κ).norm_sum_sq_le (hasAmbiguity_theta p (j + 1) m₀.mem κ₀) (by ring) hU
    (hw j τ κ m) (hw j τ₀ κ₀ m₀) (γ := γ g)
    (by simpa only [mul_one, mul_inv_cancel, map_one, γ, red, RingHom.mapMatrix_apply] using
      ((hu.mul (hρ g)).mul hu₀.inv).map (toZModPow (2 * (j + 1)))) (hbox (γ g))
  rw [← sum_mulVec (hu₀.isUnit.map red)] at this
  simp only [mulVec_mulVec, hγ] at this
  simp only [red, ← map_mul (RingHom.mapMatrix _), ← (isQuasiperiodic_theta _).apply_act, act_mul, ← e, ← e₀] at this
  simp only [inner_thetaVector, Function.comp_apply]
  rw [norm_mul, mul_pow, Complex.norm_of_nonneg (sq_nonneg _), ht]
  grw [this]
  generalize Fintype.card (n ⊕ n) = D
  apply le_of_eq; push_cast; simp only [div_pow]; field_simp; ring

end MainClauses.AnabelianReciprocity.Forms.Theta.Span
