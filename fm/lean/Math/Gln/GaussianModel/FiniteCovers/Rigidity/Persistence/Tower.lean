import Gln.GaussianModel.FiniteCovers.Rigidity.Persistence.Multiples
import Gln.GaussianModel.FiniteCovers.Rigidity.Persistence.Descent
import Gln.GaussianModel.FiniteCovers.Rigidity.LastDigit
import Gln.GaussianModel.FiniteCovers.Rigidity.ShiftCoherence

noncomputable section
namespace FiniteCoverTheory.Rigid.Persist
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real
open Integers (PrimePlace placesOver)
open scoped Matrix

variable {ℓ : ℕ} [prime : Fact ℓ.Prime] {ξ : ℕ → ℝ}

variable (ℓ) in
theorem exists_high (r : Tendsto ξ atTop atTop) : ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
    (∀ G, Tendsto (fun j => exp (G * ξ j) / (ℓ : ℝ) ^ n j) atTop (𝓝 0)) ∧ ∀ᶠ j in atTop, 3 * (n j : ℝ) ^ (4⁻¹ : ℝ) ≤ ξ j - 2⁻¹ := by
  refine ⟨fun j => ⌊ξ j ^ 2⌋₊, tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp r),
    fun G => squeeze_zero' (.of_forall fun _ => by positivity) ?_ (tendsto_exp_neg_atTop_nhds_zero.comp r), ?_⟩
  · filter_upwards [r.eventually_ge_atTop 1, r.eventually_ge_atTop (2 * G + 3)] with j p l
    calc _ ≤ exp (G * ξ j) / exp 2⁻¹ ^ ⌊ξ j ^ 2⌋₊ := by
          gcongr; exact ((exp_bound_div_one_sub_of_interval (by simp) (by norm_num)).trans (by norm_num)).trans (two_le_base (ℓ := ℓ))
      _ ≤ _ := by rw [← exp_nat_mul, ← exp_sub]; apply exp_le_exp.2; nlinarith [Nat.lt_floor_add_one (ξ j ^ 2)]
  filter_upwards [r.eventually_ge_atTop 16] with j p
  have : (⌊ξ j ^ 2⌋₊ : ℝ) ^ (4⁻¹ : ℝ) ≤ ξ j / 4 := by
    rw [rpow_inv_le_iff_of_pos (by simp) (by linarith) (by simp), rpow_ofNat]
    exact (Nat.floor_le (sq_nonneg _)).trans (by nlinarith [pow_le_pow_left₀ (by simp) p 2])
  linarith

theorem bddReal_sum {ι α : Type*} [MeasurableSpace α] {f : ι → α → ℝ} (s : Finset ι) (h : ∀ i, BddReal (f i)) : BddReal fun x => ∑ i ∈ s, f i x :=
  Finset.sum_fn s f ▸ Finset.sum_induction f BddReal (fun _ _ => .add) (.const 0) fun i _ => h i

variable {L : Lin} [World L] {R : Digits L ℓ} (c : Entropy.Leads R) {Z : Flow}

variable (Z) in
theorem exists_tolerance (N : ℕ) {φ ε : ℝ} (p : 0 < φ) (q : 0 < ε) : ∃ η > 0, ∀ (κ : Z → ℝ) I W e, IsRun ℓ κ I W e →
    ∑ i ∈ W.index, perturbationRadius c (ℓ ^ N * (ℓ ^ i : ℕ) * (2 * (((ℓ : ℝ) ^ e * φ)⁻¹ * η))) ≤ ε := by
  obtain ⟨_, -, h⟩ := exists_perturbationRadius c (base_pos (ℓ := ℓ)) (mod_cast prime.out.ne_one) 1
  obtain ⟨η, o, _, h⟩ := h ε q
  have := base_pos (ℓ := ℓ)
  refine ⟨min η 1 * φ / (2 * ℓ ^ N), by positivity, fun κ I W e r => ?_⟩
  obtain ⟨_, -, -, h⟩ := h Z κ I W e r
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => congrArg _ ?_) ((h (fun _ => min η 1) fun _ => ⟨by positivity, by simp⟩).2 (by simp))
  push_cast; field_simp

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {T : SlidingFunctions.Tower D Z} [SlidingFunctions.Values T] [LieValues T] {M : Frame Z}

include c in
theorem persists (h : M.Integral T) (inj : Function.Injective M.val) {E x} (int : IsIntegralIn T E (M.val x)) (recedes : Tendsto ξ atTop atTop)
    {σ : ℕ → ℝ →+ ℝ} {Φ : C(Z, ℝ)} (ne : Φ ≠ 0) (conv : ConvergesTo T ξ (fun j z => σ j (M.val x z)) Φ) : Persists T E (M.val x) ξ σ := by
  obtain ⟨z₀, ne : Φ z₀ ≠ 0⟩ := DFunLike.ne_iff.1 ne
  obtain ⟨c₀, pos, inc⟩ := h.exists_increment c prime.out.two_le ℓ
  obtain ⟨N, inc, pN, large⟩ := (inc.and ((eventually_gt_atTop 0).and (((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (c.C + 4)).eventually_le_const (u := c₀ / 64) (by positivity)))).exists
  have := NeZero.of_pos pN; have pℓ := base_pos (ℓ := ℓ)
  obtain ⟨η, pη, tol⟩ := exists_tolerance c Z N (abs_pos.2 ne) (ε := c₀ / 320) (by positivity)
  obtain ⟨V, hV, O, hO, flat⟩ := mem_nhds_prod_iff.1 ((Continuous.tendsto' (f := fun y : Z × Z => |Φ (y.1 * y.2⁻¹) - Φ z₀|) (by fun_prop) (z₀, 1) 0
    (by simp)).eventually_le_const (half_pos pη))
  obtain ⟨κ, reg, sub⟩ := exists_region_subset hV
  obtain ⟨I, W, e, run, inc⟩ := (inc κ reg).exists
  obtain ⟨B, sup⟩ := reg.confined.support
  obtain ⟨U, -⟩ := exists_register (I := ℕ) (ZMod (ℓ ^ N)) (Nat.card_zmod _) ∅
  have sep := run.separate reg prime.out.two_le
  have smooth i : Smooth (W.κ i) := run.κ_eq i ▸ reg.smooth
  let t (u : ZMod (ℓ ^ N)) : ℝ := u.val / ℓ ^ (N + e) / Φ z₀
  have sh := isShift_const (Z := Z) (U.finitary.map fun u => ((t u * Φ z₀ : ℝ) : UnitAddCircle)) (ℓ ^ · : ℕ → ℕ)
  obtain ⟨γ, fix, gate⟩ := exists_shift N M c W (ℓ ^ ·) (U.finitary.map fun u => (u.val : ZMod (ℓ ^ (N + e))))
  simp only [show ∀ u : ZMod (ℓ ^ N), (u.val : ZMod (ℓ ^ (N + e))).toAddCircle = ↑(t u * Φ z₀) from fun u => by
    rw [ZMod.toAddCircle_natCast, div_mul_cancel₀ _ ne, Nat.cast_pow]] at gate
  let X n := T.mixed W (M.marks c (ℓ ^ ·) N n 0) 0
  have bdd n : BddFlags (X n) := M.bddFlags_plain T c W _ N n 0 measurable_id
  have shifted n l z := (T.mixed_aut W (M.bddFlags_marks c _ .zero) 0 z γ).symm.trans
    (T.mixed_congr W 0 z fun i m => .of_forall fun _ _ => gate n l i m _)
  obtain ⟨n, rises, high, low⟩ := exists_high ℓ recedes
  obtain ⟨S, pushes⟩ := exists_pushes (b := ((ℓ : ℝ) ^ e * |Φ z₀|)⁻¹) (t := t) N c int sep reg.smooth.continuous sup recedes high σ U.finitary
    (by positivity) fun u => by
      simp only [t, abs_div, abs_pow, Nat.abs_cast]; grw [u.val_le]; push_cast; exact le_of_eq (by field_simp; ring)
  obtain ⟨ν, pν, point⟩ := exists_near_of_mean (inter_mem hO ((Continuous.tendsto' (f := fun u : Z => |Z.pos u|) (by fun_prop) 1 0
    (by simp)).eventually_le_const one_pos)) (ε := c₀ / 32) (by positivity)
  refine ⟨B + 1, ?_⟩
  filter_upwards [congruent T M c (ℓ ^ ·) N run.price_one_le_multiplierConstant smooth, apart (γ := γ) c (ℓ ^ ·) N run.price_one_le_multiplierConstant smooth h (fun _ => fix ..)
    (eventually_atTop.2 ⟨_, fun n l z => by
      rw [shifted n l]; exact M.liesOn_mixed W c T _ sh (fun _ _ => dependsOn_univ _)
        (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp; omega) (by simp) (by simp) 0 z⟩)
    (moves M c T sep reg.smooth.continuous run.mem sh U (fun _ u => by
      rw [← AddCircle.coe_nsmul, ZMod.toAddCircle_apply, nsmul_eq_mul]; congr 1; simp only [t]; push_cast; field_simp; ring) pos large inc
        (eventually_atTop.2 ⟨_, fun n l => gate n l e run.mem⟩)) (half_pos pν)] with p near far K
  obtain ⟨ε, pε, lε⟩ := exists_pos_mul_lt (a := c₀ / 320) (by positivity) K
  obtain ⟨ν', pν', lν⟩ := exists_pos_mul_lt (a := ν / 4) (by positivity) K
  obtain ⟨η', pη', tol'⟩ := exists_tolerance c Z N (abs_pos.2 ne) pε
  refine ⟨η', pη', fun r g whole rel => ?_⟩
  by_contra! rare
  obtain ⟨j, main, parts, low, le, far, near⟩ := ((pushes 1 (one_mem E) isIntegral_one 0 (Φ z₀)
    (fun j ω => |Φ (T.θ ω * (Z.real (ξ j))⁻¹) - Φ z₀| ≤ η / 2) K η pη _ (by positivity) (tol _ _ _ _ run) (by
      simp only [sub_zero, one_mul]; exact (conv _ _ (half_pos pη)).mono le_rfl fun j ω w => by rw [Real.dist_eq]; clear * - w; grind)).and
    ((eventually_all.2 fun l => pushes (g l) (whole l).1 (whole l).2 (r l * log p) 0 (fun _ _ => True) 1 η' pη' ε pε (tol' _ _ _ _ run)
      (by simpa using rare l)).and (low.and (rises.eventually ((eventually_ge_atTop (N + e)).and
        (far.and (eventually_all.2 fun l => near (r l) ν' pν'))))))).exists
  replace far := far _ low; replace near l := near l _ low
  generalize exp (2 * (ξ j - 2⁻¹) / 3) = Δ at far near
  let f l (y : Z × L.Place) := rampDist y.2 (Δ * D.ord p y.2) (X (n j) y.1) (X (n j) (y.1 * (T.θ (p, y.2) ^ r l)⁻¹))
  let F (y : Z × L.Place) := max (c₀ / 16 - rampDist y.2 (Δ * D.ord p y.2) (X (n j) y.1) (γ • X (n j) y.1)) 0
  have bf l : BddReal (f l) := by unfold f; fun_prop
  have bF : BddReal F := by unfold F; fun_prop
  have bs := (BddReal.const 2).mul (bddReal_sum .univ bf)
  obtain ⟨u, ⟨mem, unit : |Z.pos u| ≤ 1⟩, small⟩ := point (fun z => ∫ v, F (z, v) + 2 * ∑ l, f l (z, v) ∂placesOver D p) (Z.real (ξ j)) (.integral (bF.add bs)) (by
    have o z : 0 ≤ ∫ v, F (z, v) + 2 * ∑ l, f l (z, v) ∂placesOver D p :=
      integral_nonneg fun _ => add_nonneg (le_max_right ..) (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => rampDist_nonneg ..))
    simp only [abs_of_nonneg (o _)]
    rw [Z.pos_real, ← mean_both (bF.add bs), Box.mean_add bF bs, integral_const_mul, integral_finsetSum _ fun l _ => (bf l).integrable]
    have := Finset.sum_le_card_nsmul .univ _ _ fun l _ => near l
    rw [Finset.card_fin, nsmul_eq_mul] at this
    exact (add_le_add far (mul_le_mul_of_nonneg_left (this.trans lν.le) zero_le_two)).trans_eq (by ring))
  refine (lt_of_abs_lt small).not_ge (le_of_eq_of_le (by simp) (Box.mean_mono (f := fun _ => c₀ / 32) (rel.mono fun v rel => ?_) (.const _)
    ((bF.add bs).comp measurable_prodMk_left)))
  replace main := main (u⁻¹ * Z.real (ξ j)) (by simpa [Z.pos_mul] using unit) fun ω s => by
    simpa [mul_assoc] using flat (Set.mk_mem_prod (sub (subset_tsupport _ s)) mem)
  replace parts l := parts l (u⁻¹ * Z.real (ξ j) * (T.θ (p, v) ^ r l)⁻¹) (le_of_eq_of_le (by
    rw [← abs_neg]; congr 1; simp [Z.pos_mul, T.pos_θ]; ring) unit) (by simp)
  generalize u⁻¹ * Z.real (ξ j) = z at main parts
  let y l a i := ℓ ^ n j * (S j a * (g l • M.ρ (z * (T.θ (p, v) ^ r l)⁻¹) *ᵥ x) i)
  have one l a i : |_root_.round (y l a i) - y l a i| ≤ 1 := by rw [abs_sub_comm]; exact (abs_sub_round _).trans (by norm_num)
  have cayley : M.ρ z *ᵥ x = ∑ l, g l • M.ρ (z * (T.θ (p, v) ^ r l)⁻¹) *ᵥ x := inj (funext fun ζ => by
    rw [M.val_mulVec, rel, Frame.val, dotProduct_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [← Frame.val, M.val_smul, M.val_mulVec, mul_assoc])
  replace main := main (fun a i => ∑ l, _root_.round (y l a i)) fun a i => by
    rw [one_smul, cayley, Finset.sum_apply, Finset.mul_sum, Finset.mul_sum, Int.cast_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_card_nsmul .univ (fun l => |_root_.round (y l a i) - y l a i|) 1 fun l _ => one l a i).trans_eq (by simp)
  replace parts l := parts l (fun a i => _root_.round (y l a i)) (by simpa only [Nat.cast_one] using one l)
  simp only [mul_zero, AddCircle.coe_zero, nsmul_zero] at parts
  rw [← shifted _ le] at main
  have sum := (rampDist_push_sum (R := R) (n := n j) U.finitary (fun l a i => _root_.round (y l a i)) .univ v (Δ * D.ord p v) (X (n j) z)).trans
    (Finset.sum_le_sum (g := fun l => 5 * ε + 2 * f l (z, v)) fun l _ => (rampDist_move ..).trans
      (add_le_add ((rampDist_le_l2Dist ..).trans ((d2_comm ..).trans_le (parts l))) le_rfl))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at sum
  have all : rampDist v (Δ * D.ord p v) (X (n j) z) (γ • X (n j) z) ≤ _ := (rampDist_triangle ..).trans (add_le_add sum ((rampDist_le_l2Dist ..).trans main))
  have : c₀ / 16 - rampDist v (Δ * D.ord p v) (X (n j) z) (γ • X (n j) z) ≤ F (z, v) := le_max_left ..
  linarith only [this, all, lε]

end FiniteCoverTheory.Rigid.Persist
