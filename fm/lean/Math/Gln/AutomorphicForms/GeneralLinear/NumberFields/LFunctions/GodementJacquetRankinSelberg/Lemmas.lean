import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Defs

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting
variable {F : Type} [NormedField F] {n : ℕ}

@[simp] theorem of_mul (x y : Mx n F) : of (mul x y) = of x * of y := rfl
@[simp] theorem of_one : of (one : Mx n F) = 1 := rfl
theorem mul_apply (x y : Mx n F) (i k : Fin n) : mul x y i k = ∑ l, x i l * y l k := rfl
theorem one_apply (i k : Fin n) : (one : Mx n F) i k = if i = k then 1 else 0 := Matrix.one_apply
theorem mul_assoc (x y z : Mx n F) : mul (mul x y) z = mul x (mul y z) := Matrix.mul_assoc (of x) (of y) (of z)
@[simp] theorem mul_one (x : Mx n F) : mul x one = x := Matrix.mul_one (of x)
@[simp] theorem one_mul (x : Mx n F) : mul one x = x := Matrix.one_mul (of x)
theorem mul_sub (x y z : Mx n F) : mul x (y - z) = mul x y - mul x z := Matrix.mul_sub (of x) (of y) (of z)
theorem sub_mul (x y z : Mx n F) : mul (x - y) z = mul x z - mul y z := Matrix.sub_mul (of x) (of y) (of z)
theorem mul_add (x y z : Mx n F) : mul x (y + z) = mul x y + mul x z := Matrix.mul_add (of x) (of y) (of z)
theorem add_mul (x y z : Mx n F) : mul (x + y) z = mul x z + mul y z := Matrix.add_mul (of x) (of y) (of z)
abbrev inv (x : Mx n F) : Mx n F := of.symm (of x)⁻¹
theorem mul_inv {x : Mx n F} (h : (of x).det ≠ 0) : mul x (inv x) = one := Matrix.mul_nonsing_inv (of x) h.isUnit
theorem inv_mul {x : Mx n F} (h : (of x).det ≠ 0) : mul (inv x) x = one := Matrix.nonsing_inv_mul (of x) h.isUnit
theorem det_inv (x : Mx n F) : (of (inv x)).det = (of x).det⁻¹ := by
  simp [Matrix.det_nonsing_inv]
theorem continuous_mul {X : Type} [TopologicalSpace X] {f g : X → Mx n F} (hf : Continuous f) (hg : Continuous g) : Continuous fun a => mul (f a) (g a) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  simp only [mul_apply]; fun_prop
theorem continuous_det : Continuous fun x : Mx n F => (of x).det := Continuous.matrix_det continuous_id
theorem entry_le (x : Mx n F) (i k : Fin n) : ‖x i k‖ ≤ ‖x‖ := (norm_le_pi_norm (x i) k).trans (norm_le_pi_norm x i)
theorem norm_le_iff {x : Mx n F} {r : ℝ} (h : 0 ≤ r) : ‖x‖ ≤ r ↔ ∀ i k, ‖x i k‖ ≤ r := by
  simp [pi_norm_le_iff_of_nonneg h]
theorem norm_one_le : ‖(one : Mx n F)‖ ≤ 1 := (norm_le_iff zero_le_one).2 fun i k => by rw [one_apply]; split_ifs <;> simp
theorem Unipotent.det {u : Mx n F} (h : Unipotent u) : (of u).det = 1 := by
  rw [Matrix.det_of_upperTriangular (M := of u) fun i k hk => by
    have hk' : k < i := hk
    simpa [hk'.ne'] using h i k hk'.le]
  exact Finset.prod_eq_one fun i _ => by simpa using h i i le_rfl
theorem right_right (h k : Mx n F) (W : Mx n F → ℂ) : right h (right k W) = right (mul h k) W := funext fun x => by simp [right, mul_assoc]
@[simp] theorem right_one (W : Mx n F → ℂ) : right one W = W := funext fun x => by simp [right]
theorem act_apply (ν : Mx n F →₀ ℂ) (W : Mx n F → ℂ) (x : Mx n F) : act ν W x = ν.sum fun h a => a * W (mul x h) := by
  simp [act, Finsupp.sum, right]
@[simp] theorem act_single (h : Mx n F) (a : ℂ) (W : Mx n F → ℂ) : act (Finsupp.single h a) W = a • right h W := by
  simp [act]
theorem act_add (ν ν' : Mx n F →₀ ℂ) (W : Mx n F → ℂ) : act (ν + ν') W = act ν W + act ν' W :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
theorem act_mapDomain (f : Mx n F → Mx n F) (ν : Mx n F →₀ ℂ) (W : Mx n F → ℂ) : act (ν.mapDomain f) W = ν.sum fun h a => a • right (f h) W :=
  Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
theorem of_sharp (h : Mx n F) : of (sharp h) = ((of h)⁻¹ᵀ).submatrix (fun i => -i) fun i => -i := rfl
theorem neg_bij : Function.Bijective fun i : Fin n => -i := by
  cases n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ n => exact neg_involutive.bijective
theorem sharp_mul (h k : Mx n F) : sharp (mul h k) = mul (sharp h) (sharp k) := by
  apply of.injective
  rw [of_mul, of_sharp, of_sharp, of_sharp, of_mul, Matrix.mul_inv_rev, transpose_mul]
  exact submatrix_mul _ _ _ _ _ neg_bij
theorem sharp_one : sharp (one : Mx n F) = one := by
  apply of.injective
  rw [of_sharp, of_one, inv_one, transpose_one]
  exact submatrix_one _ neg_bij.1
theorem det_sharp (h : Mx n F) : (of (sharp h)).det = (of h).det⁻¹ := by
  rw [of_sharp, ← det_inv, ← det_transpose (of (inv h))]
  exact det_submatrix_equiv_self (Equiv.ofBijective _ neg_bij) _
theorem Level.mono {t t' : ℝ} {W : Mx n F → ℂ} (h : Level t W) (ht : t' ≤ t) : Level t' W := fun k hk => h k (hk.trans ht)
theorem IsTest.continuous {Φ : Mx n F → ℂ} (h : IsTest Φ) : Continuous Φ := h.1.continuous
theorem IsTest.bounded {Φ : Mx n F → ℂ} (h : IsTest Φ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ x, Φ x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := h.2.isCompact.isBounded.exists_norm_le
  exact ⟨max 1 R, le_max_left _ _, fun x hx => (hR x (subset_tsupport _ hx)).trans (le_max_right _ _)⟩
theorem IsTest.of_bounded [ProperSpace F] {Φ : Mx n F → ℂ} (h : IsLocallyConstant Φ) {R : ℝ} (hR : ∀ x, Φ x ≠ 0 → ‖x‖ ≤ R) : IsTest Φ :=
  ⟨h, HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => by_contra fun h0 => hx (by simpa using hR x h0)⟩
def matrixTestFunctions (n : ℕ) (F : Type) [NormedField F] : Submodule ℂ (Mx n F → ℂ) where
  carrier := {Φ | IsTest Φ}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  smul_mem' a _ h := ⟨h.1.comp (a * ·), h.2.comp_left (g := (a * ·)) (mul_zero a)⟩

variable [MeasurableSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ}
theorem IsSelfDual.eq_one (H : IsSelfDual μ ψ δ) {y : F} (h : ‖y‖ ≤ ‖δ.val‖) : ψ y = 1 := by simpa using (H.ker y).2 h 1 (by simp)
theorem IsSelfDual.congr (H : IsSelfDual μ ψ δ) {x y : F} (h : ‖x - y‖ ≤ ‖δ.val‖) : ψ x = ψ y := by
  rw [← sub_add_cancel x y, AddChar.map_add_eq_mul, H.eq_one h, _root_.one_mul]
theorem IsSelfDual.locallyConstant (H : IsSelfDual μ ψ δ) : IsLocallyConstant ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [Metric.closedBall_mem_nhds x (norm_pos_iff.2 δ.ne_zero)] with y hy using H.congr (by simpa [dist_eq_norm] using hy)
theorem IsSelfDual.continuous (H : IsSelfDual μ ψ δ) : Continuous ψ := H.locallyConstant.continuous
theorem IsSelfDual.exists_small (H : IsSelfDual μ ψ δ) {ε : ℝ} (h : 0 < ε) : ∃ a : Fˣ, ‖a.val‖ < ε := by
  obtain ⟨t, ht⟩ := H.small
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h ht
  exact ⟨t ^ m, by simpa using hm⟩
theorem IsSelfDual.exists_large (H : IsSelfDual μ ψ δ) (R : ℝ) : ∃ a : Fˣ, R < ‖a.val‖ := by
  obtain ⟨a, ha⟩ := H.exists_small (inv_pos.2 (lt_max_of_lt_left one_pos : 0 < max 1 R))
  refine ⟨a⁻¹, (le_max_right 1 R).trans_lt ?_⟩
  rw [Units.val_inv_eq_inv_val, norm_inv]
  exact lt_inv_of_lt_inv₀ (norm_pos_iff.2 a.ne_zero) ha
theorem IsSelfDual.exists_ne (H : IsSelfDual μ ψ δ) : ∃ x, ψ x ≠ 1 := by
  obtain ⟨a, ha⟩ := H.exists_large ‖δ.val‖
  by_contra! h
  exact ha.not_ge ((H.ker a).1 fun _ _ => h _)
theorem Partial.mono {L L' t t' : ℝ} {W : Mx n F → ℂ} (h : Partial μ ψ L t W) (hL : L' ≤ L) (ht : t' ≤ t) : Partial μ ψ L' t' W :=
  ⟨h.int, fun u x hu h' => h.left u x hu (h'.trans hL), h.level.mono ht⟩
def partials (μ : Measure F) (ψ : AddChar F ℂ) (n : ℕ) (L t : ℝ) : Submodule ℂ (Mx n F → ℂ) where
  carrier := {W | Partial μ ψ L t W}
  zero_mem' := ⟨locallyIntegrable_zero, by simp, fun _ _ _ => rfl⟩
  add_mem' h h' := ⟨h.int.add h'.int, fun u x a b => by simp [h.left u x a b, h'.left u x a b, _root_.mul_add], fun k a x => by simp [h.level k a, h'.level k a]⟩
  smul_mem' c _ h := ⟨h.int.smul c, fun u x a b => by simp [h.left u x a b, mul_left_comm], fun k a x => by simp [h.level k a]⟩
theorem Basic.move' (H : Basic n μ ψ δ) {h : Mx n F} {t t' L : ℝ} {W : Mx n F → ℂ} (hd : (of h).det ≠ 0) (ht : 0 < t) (hb : ‖WeightedShifting.inv h‖ * t' * ‖h‖ ≤ t)
    (hW : Partial μ ψ L t W) : Partial μ ψ L t' (WeightedShifting.right h W) := by
  obtain ⟨_, h0⟩ := (H.move h t hd ht).exists
  refine ⟨(h0 L W hW).int, (h0 L W hW).left, fun k hk x => ?_⟩
  have e : mul (mul x k) h = mul (mul x h) (mul (mul (WeightedShifting.inv h) k) h) := by
    simp only [← mul_assoc]; rw [mul_assoc x h, mul_inv hd, mul_one]
  simp only [WeightedShifting.right]
  rw [e, hW.level]
  rw [← inv_mul hd, ← sub_mul]
  nth_rewrite 2 [← mul_one (WeightedShifting.inv h)]
  rw [← mul_sub]
  refine (H.norm _ _).trans (le_trans ?_ hb)
  gcongr
  exact (H.norm _ _).trans (by gcongr)
theorem Basic.moves (H : Basic n μ ψ δ) (S : Finset (Mx n F)) (f : Mx n F → Mx n F) (hd : ∀ h ∈ S, (of (f h)).det ≠ 0) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ t' in 𝓝[>] 0, ∀ L W, Partial μ ψ L t W → ∀ h ∈ S, Partial μ ψ L t' (right (f h) W) := by
  filter_upwards [(Filter.eventually_all_finset S).2 fun h hh => H.move (f h) t (hd h hh) ht] with t' h L W hW k hk using h k hk L W hW
theorem Basic.act (H : Basic n μ ψ δ) (ν : Mx n F →₀ ℂ) (f : Mx n F → Mx n F) (hd : ∀ h ∈ ν.support, (of (f h)).det ≠ 0) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ t' in 𝓝[>] 0, ∀ L W, Partial μ ψ L t W → Partial μ ψ L t' (act (ν.mapDomain f) W) := by
  filter_upwards [H.moves ν.support f hd ht] with t' h L W hW
  rw [act_mapDomain]
  exact (partials μ ψ n L t').sum_mem fun k hk => (partials μ ψ n L t').smul_mem _ (h L W hW k hk)
theorem eventually_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos

theorem map_smul' {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (c : ENNReal) (m : Measure X) {f : X → Y} (hf : Measurable f) : (c • m).map f = c • m.map f := by
  ext s hs; simp [Measure.map_apply hf hs]

variable [ProperSpace F] [BorelSpace F]
theorem IsSelfDual.haarVec (H : IsSelfDual μ ψ δ) (m : ℕ) : (vec μ m).IsAddHaarMeasure := by
  have := H.haar; unfold vec; infer_instance
theorem IsSelfDual.haarMat (H : IsSelfDual μ ψ δ) (m : ℕ) : (mat μ m).IsAddHaarMeasure := by
  have := H.haarVec m; unfold mat; exact Measure.pi.isAddHaarMeasure _
theorem IsTest.integrable_mul {Φ W : Mx n F → ℂ} (h : IsTest Φ) (hW : LocallyIntegrable W (mat μ n)) : Integrable (fun x => Φ x * W x) (mat μ n) :=
  hW.integrable_smul_left_of_hasCompactSupport h.continuous h.2
theorem Basic.left (H : Basic n μ ψ δ) {g : Mx n F} (h : ‖(of g).det‖ = 1) : MeasurePreserving (mul g) (mat μ n) (mat μ n) :=
  ⟨(continuous_mul continuous_const continuous_id).measurable, by simpa [h] using (H.lin g (by rintro e; simp [e] at h)).2.1⟩
theorem Basic.right (H : Basic n μ ψ δ) {g : Mx n F} (h : ‖(of g).det‖ = 1) : MeasurePreserving (mul · g) (mat μ n) (mat μ n) :=
  ⟨(continuous_mul continuous_id continuous_const).measurable, by simpa [h] using (H.lin g (by rintro e; simp [e] at h)).2.2⟩
def twoSided {g h : Mx n F} (hg : (of g).det ≠ 0) (hh : (of h).det ≠ 0) : Mx n F ≃ₜ Mx n F where
  toFun x := mul (mul g x) h
  invFun x := mul (mul (inv g) x) (inv h)
  left_inv x := by simp only [← mul_assoc, inv_mul hg, one_mul]; rw [mul_assoc, mul_inv hh, mul_one]
  right_inv x := by simp only [← mul_assoc, mul_inv hg, one_mul]; rw [mul_assoc, inv_mul hh, mul_one]
  continuous_toFun := continuous_mul (continuous_mul continuous_const continuous_id) continuous_const
  continuous_invFun := continuous_mul (continuous_mul continuous_const continuous_id) continuous_const
theorem IsTest.twoSided {Φ : Mx n F → ℂ} (H : IsTest Φ) {g h : Mx n F} (hg : (of g).det ≠ 0) (hh : (of h).det ≠ 0) : IsTest fun x => Φ (mul (mul g x) h) :=
  ⟨H.1.comp_continuous (WeightedShifting.twoSided hg hh).continuous, H.2.comp_homeomorph (WeightedShifting.twoSided hg hh)⟩
theorem Basic.twoSided (H : Basic n μ ψ δ) {g h : Mx n F} (hd : ‖(of g).det‖ * ‖(of h).det‖ = 1) : MeasurePreserving (fun x => mul (mul g x) h) (mat μ n) (mat μ n) := by
  have hg : (of g).det ≠ 0 := by rintro e; simp [e] at hd
  have hh : (of h).det ≠ 0 := by rintro e; simp [e] at hd
  have m1 : Measurable (mul g) := (continuous_mul continuous_const continuous_id).measurable
  have m2 : Measurable (mul · h) := (continuous_mul continuous_id continuous_const).measurable
  refine ⟨m2.comp m1, ?_⟩
  rw [show (fun x => mul (mul g x) h) = (mul · h) ∘ mul g from rfl, ← Measure.map_map m2 m1, (H.lin g hg).2.1, map_smul' _ _ m2, (H.lin h hh).2.2, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← _root_.mul_inv, hd]
  simp
theorem Basic.integral_twoSided (H : Basic n μ ψ δ) {g h : Mx n F} (hd : ‖(of g).det‖ * ‖(of h).det‖ = 1) (f : Mx n F → ℂ) :
    ∫ x, f (mul (mul g x) h) ∂mat μ n = ∫ x, f x ∂mat μ n :=
  (H.twoSided hd).integral_comp (WeightedShifting.twoSided (by rintro e; simp [e] at hd) (by rintro e; simp [e] at hd)).measurableEmbedding f

end WeightedShifting
