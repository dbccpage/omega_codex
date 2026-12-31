import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Atom

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open MeasureTheory Set Filter Topology Real

variable {n K M : ℕ} {p : Vec n} {φ ψ : Vec n → ℝ} {R : ℝ} {x : Point n} {t : Atom n}

def order (n : ℕ) : ℕ := 5 * (latticePower n + 8)

abbrev Reg (p : Vec n) (φ : Vec n → ℝ) : Prop := Regular p (order n) φ

theorem Regular.eight (h : Reg p φ) : Regular p 8 φ := h.of_le (by unfold order; omega)

theorem Regular.integral (h : Reg p φ) : ∫ v, φ v = 0 := by
  obtain ⟨ψ, k, rfl⟩ := h.eight
  have i : Integrable ψ := k.bump.continuous.integrable_of_hasCompactSupport k.bump.2
  unfold nabla
  rw [integral_sub ((i.const_mul 2).sub' (i.comp_add_right _)) (i.comp_add_right _), integral_sub (i.const_mul 2) (i.comp_add_right _), integral_const_mul,
    integral_add_right_eq_self, integral_add_right_eq_self]; ring

theorem other_le (h : Reg p φ) (hR : 0 < R) : ∃ C ≥ 0, ∀ᶠ ν in atTop, ∀ τ v q, exp ν / R ≤ ‖v‖ → ‖q‖ ≤ R → (2 * τ ≤ ν ∨ ‖q - p‖ ≤ exp (-τ)) →
    |blur φ v (exp τ • q)| ≤ C * exp (-(latticePower n + 8) * (|τ| + ν)) ^ 3 := by
  obtain ⟨S, C, c, a⟩ := blur_far h.bump (9 * (latticePower n + 8))
  obtain ⟨D, d, b⟩ := blur_regular h
  refine ⟨C * (R * R) ^ (9 * (latticePower n + 8)) + 2 * D, by positivity, ?_⟩
  filter_upwards [(tendsto_exp_atTop.atTop_div_const hR).eventually_ge_atTop S, eventually_ge_atTop 0] with ν big z τ v q hv hq o
  have := (latticePower n).cast_nonneg (α := ℝ)
  rw [add_mul]
  by_cases l : 2 * τ ≤ ν
  · refine le_add_of_le_of_nonneg ((a _ _ (big.trans hv)).trans ?_) (by positivity)
    have : ‖exp τ • q‖ / ‖v‖ ≤ R * R * exp (τ - ν) := by
      rw [norm_smul, Real.norm_eq_abs, abs_exp, exp_sub]
      exact le_of_le_of_eq (b := exp τ * R / (exp ν / R)) (by gcongr) (by field_simp)
    grw [this]
    rw [mul_pow, mul_assoc, ← exp_nat_mul, ← exp_nat_mul]; gcongr _ * (_ * exp ?_)
    have : 3 * τ + |τ| ≤ 2 * ν := by cases abs_cases τ <;> linarith
    push_cast; nlinarith
  · refine le_add_of_nonneg_of_le (by positivity) ((b _ _ _ (exp_pos _)).trans ?_)
    grw [o.resolve_left l]
    rw [← inv_pow, ← exp_neg, ← two_mul, ← mul_assoc, mul_comm D, ← exp_nat_mul, ← exp_nat_mul, abs_of_nonneg (by linarith), order]; gcongr _ * exp ?_
    push_cast; nlinarith

theorem jet_other (h : Reg p φ) (hR : 0 < R) : ∃ C ≥ 0, ∀ᶠ ν in atTop, ∀ τ v {Y : Type} (u : Y → Vec n × Vec n) (J : Y → Prop) [DecidablePred J],
    exp ν / R ≤ ‖v‖ → (∀ y, exp ν / R ≤ ‖(u y).1‖ ∧ ‖(u y).2‖ ≤ R) → (∀ y, J y → exp (-τ) < ‖(u y).2 - p‖) → (∀ y, ¬J y → 2 * τ ≤ ν ∨ ‖(u y).2 - p‖ ≤ exp (-τ)) →
    Jet (fun y => u y - (v, p)) (fun y => if J y then 0 else blur φ (u y).1 (exp τ • (u y).2)) (4 * (C * exp |τ| ^ 3 * exp (-(latticePower n + 8) * (|τ| + ν)))) := by
  obtain ⟨C, c, a⟩ := other_le h (R := 2 * R + ‖p‖ + 1) (by positivity)
  obtain ⟨D, d, b⟩ := cubic_blur_smul h.bump
  refine ⟨C + D, by positivity, ?_⟩
  filter_upwards [a, tendsto_exp_atTop.eventually_ge_atTop (2 * R), eventually_ge_atTop 0] with ν a big z τ v Y u J _ hv hu j1 j2
  have e0 := one_le_exp (abs_nonneg τ)
  have e1 : exp (-(latticePower n + 8) * (|τ| + ν)) ≤ exp (-|τ|) := exp_le_exp.2 (by nlinarith [abs_nonneg τ, (latticePower n).cast_nonneg (α := ℝ)])
  have η0 := exp_pos (-(latticePower n + 8) * (|τ| + ν))
  replace a := a τ
  generalize exp (-(latticePower n + 8) * (|τ| + ν)) = η at *
  have e2 := e1.trans (exp_le_one_iff.2 (by simp))
  have e3 : C ≤ (C + D) * exp |τ| ^ 3 := le_trans (by linarith) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ e0))
  have e4 : exp ν / (2 * R + ‖p‖ + 1) + 1 ≤ exp ν / R := le_of_le_of_eq (b := exp ν / (2 * R) + exp ν / (2 * R))
    (add_le_add (by gcongr; linarith [norm_nonneg p]) ((one_le_div (by positivity)).2 big)) (by ring)
  refine ((b (exp τ) _ (exp_pos _).le (exp_le_exp.2 (le_abs_self τ)) e0).mono (by gcongr; linarith)).jet (by positivity) (v, p) η0 e2 (fun w l => ?_) (fun y l => ?_) fun y l => ?_
  · refine (a (v + w.1) (p + w.2) ?_ ?_ (.inr ?_)).trans (by gcongr)
    · linarith [norm_le_add_norm_add v w.1, norm_fst_le w]
    · linarith [norm_add_le p w.2, norm_snd_le w]
    · rw [add_sub_cancel_left]; exact ((norm_snd_le w).trans l).trans (e1.trans (by simp [le_abs_self]))
  · rw [add_sub_cancel, if_neg fun j => (j1 y j).not_ge (((norm_snd_le (u y - (v, p))).trans l).trans (e1.trans (by simp [le_abs_self])))]
  split_ifs with j
  · rw [abs_zero]; constructor <;> positivity
  have := (a (u y).1 (u y).2 (by linarith [(hu y).1]) (by linarith [(hu y).2, norm_nonneg p]) (j2 y j)).trans (mul_le_mul_of_nonneg_right e3 (by positivity))
  exact ⟨this.trans (by gcongr _ * ?_; exact pow_le_of_le_one η0.le e2 (by simp)), this.trans (by rw [pow_succ' η, ← mul_assoc]; gcongr)⟩

abbrev Mat (n : ℕ) := Fin n → Fin n → ℂ

def act (v : Vec n) : Mat n →ₗ[ℝ] Vec n := ⟨⟨fun g => (Matrix.of g).mulVec v, fun a b => Matrix.add_mulVec (.of a) (.of b) v⟩, fun c a => Matrix.smul_mulVec c (.of a) v⟩

instance : Countable (Atom n) := Function.Injective.countable (f := fun (t : Atom n) i => ((t i).re, (t i).im)) fun _ _ h =>
  funext fun i => Zsqrtd.ext (congrArg Prod.fst (congrFun h i)) (congrArg Prod.snd (congrFun h i))

theorem norm_dot_le (a v : Vec n) : ‖a ⬝ᵥ v‖ ≤ n * ‖v‖ * ‖a‖ :=
  (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (norm_le_pi_norm a i) (norm_le_pi_norm v i)).trans_eq (by simp; ring)

theorem norm_act_le (v : Vec n) (g) : ‖act v g‖ ≤ n * ‖v‖ * ‖g‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_dot_le (g i) v).trans (by gcongr; exact norm_le_pi_norm g i)

def herm (a : Vec n) : Mat n := fun i k => a i * star (a k)

def quad (v : Vec n) : Mat n →ₗ[ℝ] ℝ := ⟨⟨fun Q => (act (star v) Q ⬝ᵥ v).re, by simp⟩, by simp⟩

theorem quad_herm (v a : Vec n) : quad v (herm a) = ‖a ⬝ᵥ v‖ ^ 2 := by
  rw [← Complex.ofReal_re (_ ^ 2), Complex.ofReal_pow, ← Complex.mul_conj']
  refine congrArg Complex.re (show ∑ i, (∑ k, a i * star (a k) * star (v k)) * v i = _ from ?_)
  rw [dotProduct, map_sum, Finset.sum_mul_sum]; simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp; ring

theorem norm_quad_le (v : Vec n) (Q) : ‖quad v Q‖ ≤ (n * ‖v‖) ^ 2 * ‖Q‖ :=
  (Complex.abs_re_le_norm _).trans ((norm_dot_le _ _).trans (by grw [norm_act_le]; rw [norm_star]; linarith))

abbrev Displacement₂ (n : ℕ) := Mat n × Vec n × Mat n

def displacement₃ (p : Vec n) (x y : Point n) : Displacement₂ n := (y.1 - x.1, y.2.1 - p, herm y.2.2 - herm x.2.2)

def largeTimes (M : ℕ) (p : Vec n) (y : Point n) : Set ℝ := {τ | log M ≤ 2 * τ ∧ exp (-τ) < ‖y.2.1 - p‖}

theorem measurableSet_largeTimes : MeasurableSet (largeTimes M p x) := by unfold largeTimes; measurability

open Classical in
theorem jet_term (h : Reg p φ) (hR : 0 < R) : ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ t : Atom n, ‖atomVec t‖ = N → ∀ τ c x {Y : Type} (u : Y → Point n), ‖c‖ ≤ R → BoundedLabel R x →
    (∀ y, BoundedLabel R (u y) ∧ ‖(u y).2.1‖ ≤ R) → ∀ M : ℕ, log M ≤ log (2 * N) →
    Jet (fun y => displacement₃ p x (u y)) (fun y => if τ ∈ largeTimes M p (u y) then 0 else atomTerm (fun v => φ (v + c)) (u y) t τ)
      (C * exp (-|τ|) * (2 * N)⁻¹ ^ (latticePower n + 2)) := by
  obtain ⟨C, c, a⟩ := jet_other h (R := 4 * R) (by positivity)
  refine ⟨24 * 16 * C * (n + 1) ^ 6, by positivity, ?_⟩
  filter_upwards [(tendsto_log_atTop.comp (tendsto_id.const_mul_atTop two_pos)).eventually a, eventually_ge_atTop 1, eventually_ge_atTop (2 * R * R)]
    with N a n1 n2 t ht τ c x Y u hc hx hu M hM
  simp only [Function.comp, id] at a
  have far {x : Point n} (hx : BoundedLabel R x) : exp (log (2 * N)) / (4 * R) ≤ ‖address x t + c‖ := by
    have : N ≤ R * ‖address x t‖ := ht ▸ hx.2 _
    rw [exp_log (by positivity), div_le_iff₀ (by positivity)]; nlinarith [norm_le_add_norm_add (address x t) c]
  have k1 : 1 ≤ (n + 1) * (2 * N) := by nlinarith [n.cast_nonneg (α := ℝ)]
  have k2 : n * ‖atomVec t‖ ≤ (n + 1) * (2 * N) := by rw [ht]; nlinarith [n.cast_nonneg (α := ℝ)]
  have j1 := (a τ (address x t + c) (fun y => (address (u y) t + c, (u y).2.1)) (fun y => τ ∈ largeTimes M p (u y)) (far hx)
    (fun y => ⟨far (hu y).1, by linarith [(hu y).2]⟩) (fun _ j => j.2) fun y j => by contrapose! j; exact ⟨hM.trans j.1.le, j.2⟩).comp (δ := fun y => displacement₃ p x (u y))
    ((act (atomVec t)).prodMap (.fst ℝ _ _)) k1 (fun v => norm_prod_le_iff.2 ⟨(norm_act_le _ v.1).trans (by grw [k2, norm_fst_le v]),
      ((norm_fst_le v.2).trans (norm_snd_le v)).trans (le_mul_of_one_le_left (norm_nonneg _) k1)⟩) fun y => by simp [displacement₃]; rfl
  have j2 : Jet (fun y => exp (-2 * τ) * ‖alphaAt (u y) t‖ ^ 2 - exp (-2 * τ) * ‖alphaAt x t‖ ^ 2) (fun y => exp (-π * (exp (-2 * τ) * ‖alphaAt (u y) t‖ ^ 2))) 16 := by
    refine jet_of_le (f := fun q => exp (-π * q)) (convex_Ici 0) (fun _ _ => by fun_prop) (fun q l => ?_) (mem_Ici.2 (by positivity)) fun _ => mem_Ici.2 (by positivity)
    have b (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k (fun q => exp (-π * q)) q‖ ≤ 16 := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul, abs_exp, abs_pow, abs_neg, abs_of_pos pi_pos]
      exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by nlinarith [pi_pos, mem_Ici.1 l]))).trans
        ((pow_le_pow_right₀ (by linarith [two_le_pi]) hk).trans (by nlinarith [pi_pos, pi_le_four]))
    have b2 := b 2 le_rfl; have b1 := b 1 (by simp)
    rw [← norm_iteratedFDeriv_fderiv] at b2; rw [norm_iteratedFDeriv_one] at b1 b2
    exact ⟨by simpa using b 0, b1, b2⟩
  have j3 := j2.comp (δ := fun y => displacement₃ p x (u y)) (exp (-2 * τ) • quad (atomVec t) ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _) (K := exp |τ| ^ 2 * ((n + 1) * (2 * N)) ^ 2)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (one_le_pow₀ k1)) (fun v => by
      change ‖exp (-2 * τ) * quad (atomVec t) v.2.2‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, abs_exp, ← exp_nat_mul, mul_assoc]; gcongr exp ?_ * ?_
      · push_cast; linarith [neg_abs_le τ]
      · grw [norm_quad_le, k2, norm_snd_le v.2, norm_snd_le v]) fun y => by simp [displacement₃, quad_herm, alphaAt, mul_sub]
  refine ((j3.mul j1).congr fun y => by simp only [atomTerm, blur_shift, mul_ite, mul_zero]).mono ?_
  have e : exp (-(latticePower n + 8) * (|τ| + log (2 * N))) ≤ (exp |τ| ^ 8 * (2 * N) ^ (latticePower n + 8))⁻¹ := by
    conv_rhs => rw [← exp_log (x := 2 * N) (by positivity), ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_neg]
    gcongr exp ?_; push_cast; nlinarith [abs_nonneg τ, (latticePower n).cast_nonneg (α := ℝ)]
  grw [e]
  have : 0 < 2 * N := by positivity
  generalize 2 * N = L at this
  refine le_of_eq ?_
  rw [exp_neg, inv_pow, pow_add L, pow_add L]; field_simp; ring

def mainTerm (t : Atom n) (φ : Vec n → ℝ) (x : Point n) : ℝ := if t = 0 then pole φ 0 x.2.1 else newton φ (address x t) x.2.1 ‖alphaAt x t‖

def late (M : ℕ) (p : Vec n) (t : Atom n) (φ : Vec n → ℝ) (x : Point n) : ℝ := ∫ τ in largeTimes M p x, cellBall M t φ x τ

@[simp] theorem atomVec_zero : atomVec (0 : Atom n) = 0 := atomHom.map_zero

@[simp] theorem address_zero (x : Point n) : address x 0 = 0 := by simp [address]

theorem atomVec_cell (t s : Atom n) (M : ℕ) : atomVec (t + M • s) = atomVec t + M • atomVec s := by rw [← atomHom_apply, map_add, map_nsmul]; rfl

theorem main_spec (h : Bump φ) (hx : Tame x) (t) : Integrable (fun τ => atomTerm φ x t τ - if τ ≤ 0 ∧ t = 0 then φ 0 else 0) ∧
    mainTerm t φ x = ∫ τ, (atomTerm φ x t τ - if τ ≤ 0 ∧ t = 0 then φ 0 else 0) := by
  obtain rfl | e := eq_or_ne t 0
  · exact ⟨(integrable_sliced h 0 hx.p_ne).congr (.of_forall fun τ => by simp [atomTerm, alphaAt, sliced]), by simp [mainTerm, pole, sliced, atomTerm, alphaAt]⟩
  · simp only [mainTerm, e, and_false, if_false, sub_zero]
    exact ⟨(newton_eq h _ hx.p_ne (norm_pos_iff.2 (hx.alpha_ne t e))).1, rfl⟩

theorem pos_of_mem_largeTimes (hM : 1 < M) {τ} (h : τ ∈ largeTimes M p x) : 0 < τ := by linarith [h.1, log_pos (x := M) (mod_cast hM)]

theorem integrableOn_cellBall_largeTimes (h : Reg p φ) (hx : Tame x) (hM : 1 < M) (t) : IntegrableOn (cellBall M t φ x) (largeTimes M p x) :=
  (hx.integrable M (by omega) t φ h.bump h.integral).integrableOn.congr_fun (fun τ l => by simp [cellIntegrand, (pos_of_mem_largeTimes hM l).not_ge]) measurableSet_largeTimes

theorem jet_error (h : Reg p φ) (hR : 0 < R) (t : Atom n) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ c x {Y : Type} (u : Y → Point n), ‖c‖ ≤ R → BoundedLabel R x →
    (∀ y, Tame (u y) ∧ BoundedLabel R (u y) ∧ ‖(u y).2.1‖ ∈ Icc R⁻¹ R) → Jet (fun y => displacement₃ p x (u y))
      (fun y => cellGreen M t (fun v => φ (v + c)) (u y) - mainTerm t (fun v => φ (v + c)) (u y) - late M p t (fun v => φ (v + c)) (u y)) ε := by
  classical
  obtain ⟨C, c0, a⟩ := jet_term h hR
  obtain ⟨N, a⟩ := eventually_atTop.1 a
  obtain ⟨D, d, b⟩ := abs_blur_exp_smul_le h.eight hR
  obtain ⟨A, a1, hA⟩ := exists_pow_eight p R
  let B (s : Atom n) := (if s = 0 then D * (1 + A) * (1 + (R + ‖p‖) ^ 2) else 0) + C * ‖atomVec s‖⁻¹ ^ latticePower n
  have sB : Summable B := (hasSum_ite_eq _ _).summable.add ((summable_atoms n).mul_left C)
  let I := max 1 (∑' s, B s)
  have I0 : 0 < I := by simp [I]
  have lim : Tendsto (fun M : ℕ => exp (-(log M / 4)) * (∫ τ : ℝ, exp (-|τ| / 2)) * I) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const four_pos)).mul_const (∫ τ : ℝ, exp (-|τ| / 2))).mul_const I
  filter_upwards [lim.eventually_le_const hε, eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * N),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ‖atomVec t‖)] with M small m1 m2 m3 c x Y u hc hx hu
  have m0 : (1 : ℝ) < M := mod_cast m1
  have far {s : Atom n} (ne : s ≠ 0) : M ≤ M * ‖atomVec s‖ ∧ M * ‖atomVec s‖ ≤ 2 * ‖atomVec (t + M • s)‖ := by
    have := norm_le_add_norm_add (M • atomVec s) (atomVec t)
    rw [add_comm (M • _), ← atomVec_cell, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at this
    constructor <;> nlinarith [one_le_atom ne]
  let f (τ : ℝ) (s : Atom n) (y : Y) := (if τ ∈ largeTimes M p (u y) then 0 else atomTerm (fun v => φ (v + c)) (u y) (t + M • s) τ) -
    if s = 0 then atomTerm (fun v => φ (v + c)) (u y) t τ else 0
  have each (τ s) : Jet (fun y => displacement₃ p x (u y)) (f τ s) (exp (-(log M / 4)) * exp (-|τ| / 2) * B s) := by
    obtain rfl | ne := eq_or_ne s 0
    · have key (y) {m : ℝ} (z : 0 ≤ m) (l : ‖(u y).2.1 - p‖ ^ 2 ≤ (1 + (R + ‖p‖) ^ 2) * m) : |f τ 0 y| ≤ exp (-(log M / 4)) * exp (-|τ| / 2) * B 0 * m := by
        simp only [f, B, if_true, smul_zero, add_zero]; split_ifs with j; swap
        · rw [sub_self, abs_zero]; positivity
        rw [zero_sub, abs_neg, atomTerm, abs_mul, abs_exp, blur_shift]
        refine (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (by rw [neg_mul, neg_nonpos]; positivity))).trans ((b _ _ _ (hu y).2.2.1).trans ?_)
        have t0 := pos_of_mem_largeTimes m1 j
        have e1 : exp (-4 * τ) ≤ ‖(u y).2.1 - p‖ := (exp_le_exp.2 (by linarith)).trans j.2.le
        have e2 : exp (-τ) ≤ exp (-(log M / 4)) * exp (-|τ| / 2) := by rw [← exp_add, abs_of_pos t0, exp_le_exp]; linarith [j.1]
        grw [e1, e2, hA _ (hu y).2.2.2, l, ← show 0 ≤ C * ‖atomVec (0 : Atom n)‖⁻¹ ^ latticePower n by positivity]
        exact le_of_eq (by ring)
      have z : 0 ≤ exp (-(log M / 4)) * exp (-|τ| / 2) * B 0 := by simp only [B, if_true]; positivity
      refine ⟨0, 0, by rwa [abs_zero], by rwa [norm_zero], fun y => ⟨(key y zero_le_one ?_).trans_eq (mul_one _), le_of_eq_of_le (by simp) (key y (sq_nonneg _) ?_)⟩⟩
      · rw [mul_one]; exact le_add_of_nonneg_of_le zero_le_one (by gcongr; exact norm_sub_le_of_le (hu y).2.2.2 le_rfl)
      · refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
        gcongr; exact (norm_fst_le (displacement₃ p x (u y)).2).trans (norm_snd_le _)
    obtain ⟨f1, f2⟩ := far ne
    simp only [f, B, ne, if_false, sub_zero, zero_add]
    refine (a _ (by linarith) (t + M • s) rfl τ c x u hc hx (fun y => ⟨(hu y).2.1, (hu y).2.2.2⟩) M (log_le_log (by linarith) (by linarith))).mono ?_
    have := one_le_atom ne
    calc _ ≤ C * exp (-|τ| / 2) * (‖atomVec s‖⁻¹ ^ latticePower n * exp (-(log M / 8)) ^ 2) := by
          rw [pow_add, exp_neg (_ / 8)]; gcongr _ * exp ?_ * (?_⁻¹ ^ _ * ?_⁻¹ ^ _)
          · linarith [abs_nonneg τ]
          · nlinarith
          · refine le_trans ((le_log_iff_exp_le (by linarith)).1 ?_) (f1.trans f2); linarith [log_pos m0]
      _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf
  refine (Jet.integral (μ := volume) (C := fun τ => exp (-(log M / 4)) * exp (-|τ| / 2) * I) (f := fun τ y => cellIntegrand M t (fun v => φ (v + c)) (u y) τ -
    (atomTerm (fun v => φ (v + c)) (u y) t τ - if τ ≤ 0 ∧ t = 0 then φ (0 + c) else 0) - (largeTimes M p (u y)).indicator (cellBall M t (fun v => φ (v + c)) (u y)) τ)
    (fun τ => ?_) (((integrable_exp_abs two_pos).const_mul _).mul_const _) (fun y => ?_) hε (by rwa [integral_mul_const, integral_const_mul])).congr fun y => ?_
  · refine (Jet.tsum (D := exp (-(log M / 4)) * exp (-|τ| / 2) * I) (each τ) (sB.mul_left _) (by positivity) (by rw [tsum_mul_left]; gcongr; simp [I])).congr fun y => ?_
    have s : HasSum (fun s => atomTerm (fun v => φ (v + c)) (u y) (t + M • s) τ) (cellBall M t (fun v => φ (v + c)) (u y) τ) := by
      refine Summable.hasSum (((summable_blur (h.bump.shift c) hR (g := address (u y)) (fun _ => (hu y).2.1.2 _) (fun t => exp (-τ) • alphaAt (u y) t) 0 (exp τ • (u y).2.1)).comp_injective
        ((add_right_injective t).comp (nsmul_right_injective (n := M) (by omega)))).congr fun s => ?_)
      simp only [Function.comp, gauss, atomTerm, zero_add, norm_smul, Real.norm_eq_abs, abs_exp, mul_pow, ← exp_nat_mul]; congr 1; push_cast; ring_nf
    have z : (∃ s, t + M • s = 0) ↔ t = 0 := ⟨fun ⟨s, e⟩ => by
      obtain rfl | ne := eq_or_ne s 0
      · simpa using e
      · have := far ne; rw [e, atomVec_zero, norm_zero] at this; linarith, fun e => ⟨0, by simp [e]⟩⟩
    simp only [f, cellIntegrand, z, indicator]
    by_cases j : τ ∈ largeTimes M p (u y) <;> simp only [j, if_true, if_false]
    · rw [(hasSum_zero.sub (hasSum_ite_eq _ _)).tsum_eq]; ring
    · rw [(s.sub (hasSum_ite_eq _ _)).tsum_eq]; ring
  all_goals
    have i1 := (hu y).1.integrable M (by omega) t _ (h.shift c).bump (Regular.integral (h.shift c))
    obtain ⟨i2, e⟩ := main_spec (h.shift c).bump (hu y).1 t
    have i3 := (integrableOn_cellBall_largeTimes (h.shift c) (hu y).1 m1 t).integrable_indicator measurableSet_largeTimes
  · exact ((i1.sub i2).sub i3).1
  · rw [integral_sub (i1.sub' i2) i3, integral_sub i1 i2, e, integral_indicator measurableSet_largeTimes]; rfl

end FormsAsCovers.Infinity.Unit
