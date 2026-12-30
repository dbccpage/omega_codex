import Mathlib
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tate
variable {R U V W ι : Type} [NormedCommRing R] [NormedAddCommGroup U] [Module R U] [IsBoundedSMul R U]
  [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V] [NormedAddCommGroup W] [Module R W] [IsBoundedSMul R W]

variable (R) in
class IsTate : Prop where
  tate : ∃ t : Rˣ, ‖(t : R)‖ < 1 ∧ ‖(t : R)‖ * ‖(↑t⁻¹ : R)‖ ≤ 1

theorem bound [h : IsTate R] (f : V →L[R] W) : ∃ C > 0, ∀ x, ‖f x‖ ≤ C * ‖x‖ := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact ⟨1, one_pos, fun x => by simp [(Module.subsingleton R V).elim x 0]⟩
  obtain ⟨t, t1, tm⟩ := h.tate
  have t0 := t.norm_pos
  have key {V : Type} [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V] (n : ℤ) (x : V) : ‖(↑(t ^ n) : R) • x‖ = ‖(t : R)‖ ^ n * ‖x‖ := by
    have a (x : V) : ‖(t : R) • x‖ = ‖(t : R)‖ * ‖x‖ := (norm_smul_le _ _).antisymm (by
      have := norm_smul_le (↑t⁻¹ : R) ((t : R) • x)
      rw [smul_smul, t.inv_mul, one_smul] at this
      grw [this, ← mul_assoc, tm, one_mul])
    have s (n : ℤ) : ‖(↑(t ^ (n + 1)) : R) • x‖ = ‖(t : R)‖ ^ (n + 1) * ‖x‖ ↔ ‖(↑(t ^ n) : R) • x‖ = ‖(t : R)‖ ^ n * ‖x‖ := by
      rw [add_comm, zpow_one_add, Units.val_mul, mul_smul, a, zpow_one_add₀ t0.ne', mul_assoc, mul_right_inj' t0.ne']
    induction n with
    | zero => simp
    | succ n ih => exact (s n).2 ih
    | pred n ih => rwa [← s, sub_add_cancel]
  obtain ⟨e, e0, k⟩ := Metric.continuous_iff.1 f.continuous 0 1 one_pos
  refine ⟨‖(t : R)‖⁻¹ / e, by positivity, fun x => ?_⟩
  obtain rfl | hx := eq_or_ne x 0
  · simp
  obtain ⟨n, n1, n2⟩ := exists_mem_Ico_zpow (div_pos (norm_pos_iff.2 hx) e0) (one_lt_inv₀ t0 |>.2 t1)
  have := k ((↑(t ^ (n + 1)) : R) • x) (by
    rwa [dist_zero_right, key, ← lt_inv_mul_iff₀ (by positivity), ← inv_zpow, ← div_lt_iff₀ e0])
  rw [map_zero, dist_zero_right, map_smul, key, ← lt_inv_mul_iff₀ (by positivity), ← inv_zpow, zpow_add_one₀ (by positivity)] at this
  grw [this, n1]; apply le_of_eq; ring

variable (R V W) in
def finRk : AddSubgroup (V →L[R] W) := .closure {f | ∃ (l : V →L[R] R) (w : W), l.smulRight w = f}

variable (R V W) in
def cpt : AddSubgroup (V →L[R] W) where
  carrier := {f | ∀ ε : ℝ, 0 < ε → ∃ g ∈ finRk R V W, ∀ x, ‖f x - g x‖ ≤ ε * ‖x‖}
  zero_mem' ε e := ⟨0, zero_mem _, fun x => by simp; positivity⟩
  neg_mem' h ε e := (h ε e).elim fun g h => ⟨-g, neg_mem h.1, fun x => by simpa [neg_add_eq_sub, norm_sub_rev] using h.2 x⟩
  add_mem' h k ε e := by
    obtain ⟨f, f1, f2⟩ := h _ (half_pos e)
    obtain ⟨g, g1, g2⟩ := k _ (half_pos e)
    refine ⟨_, add_mem f1 g1, fun x => ?_⟩
    simpa [add_sub_add_comm, ← add_mul] using norm_add_le_of_le (f2 x) (g2 x)

theorem finRk_le_cpt : finRk R V W ≤ cpt R V W := fun f h ε e => ⟨f, h, fun x => by simp; positivity⟩

theorem finRk_comp {f : V →L[R] W} (h : f ∈ finRk R V W) (g : U →L[R] V) : f ∘L g ∈ finRk R U W := by
  induction h using AddSubgroup.closure_induction with
  | mem f h => obtain ⟨l, w, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨l ∘L g, w, rfl⟩
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | neg _ _ a => simpa

theorem comp_finRk (g : W →L[R] U) {f : V →L[R] W} (h : f ∈ finRk R V W) : g ∘L f ∈ finRk R V U := by
  induction h using AddSubgroup.closure_induction with
  | mem f h => obtain ⟨l, w, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨l, g w, by ext; simp⟩
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | neg _ _ a => simpa

theorem cpt_comp [IsTate R] {f : V →L[R] W} (h : f ∈ cpt R V W) (g : U →L[R] V) : f ∘L g ∈ cpt R U W := fun ε e => by
  obtain ⟨C, C0, b⟩ := bound g
  obtain ⟨k, k1, k2⟩ := h _ (div_pos e C0)
  exact ⟨_, finRk_comp k1 g, fun x => (k2 (g x)).trans (by grw [b, ← mul_assoc, div_mul_cancel₀ _ C0.ne'])⟩

theorem comp_cpt [IsTate R] (g : W →L[R] U) {f : V →L[R] W} (h : f ∈ cpt R V W) : g ∘L f ∈ cpt R V U := fun ε e => by
  obtain ⟨C, C0, b⟩ := bound g
  obtain ⟨k, k1, k2⟩ := h _ (div_pos e C0)
  refine ⟨_, comp_finRk g k1, fun x => show ‖g (f x) - g (k x)‖ ≤ _ from ?_⟩
  grw [← map_sub, b, k2, ← mul_assoc, mul_div_cancel₀ _ C0.ne']

theorem cpt_congr {f g : V →L[R] W} (h : f ∈ cpt R V W) (e : ∀ x, f x = g x) : g ∈ cpt R V W := ContinuousLinearMap.ext e ▸ h

omit [IsBoundedSMul R V] in
theorem neumann [CompleteSpace V] (f : V →L[R] V) {θ : ℝ} (t1 : θ < 1) (h : ∀ x, ‖f x - x‖ ≤ θ * ‖x‖) :
    ∃ g : V →L[R] V, (∀ x, f (g x) = x) ∧ ∀ x, g (f x) = x := by
  have low (x) : ‖x‖ ≤ (1 - θ)⁻¹ * ‖f x‖ := by
    rw [le_inv_mul_iff₀ (sub_pos.2 t1)]; linarith [h x, norm_le_norm_add_norm_sub (f x) x]
  have sur (y) : ∃ x, f x = y := by
    have c : ContractingWith θ.toNNReal fun x => y - (f x - x) := ⟨by simpa, .of_dist_le' fun a b => by
      rw [dist_sub_left, dist_eq_norm, dist_eq_norm, sub_sub_sub_comm, ← map_sub]; exact h _⟩
    exact ⟨_, ((sub_eq_iff_eq_add.1 c.fixedPoint_isFixedPt).trans (add_sub_cancel _ _)).symm⟩
  let e := LinearEquiv.ofBijective f.1 ⟨(injective_iff_map_eq_zero f).2 fun x e => by simpa [e] using low x, sur⟩
  exact ⟨⟨e.symm, AddMonoidHomClass.continuous_of_bound e.symm (1 - θ)⁻¹ fun x => (low _).trans_eq (by
    rw [show f (e.symm x) = x from e.apply_symm_apply x])⟩, e.apply_symm_apply, e.symm_apply_apply⟩

theorem exists_inv [CompleteSpace R] [IsUltrametricDist R] {a v b : R} (e : v * a = 1) (h : ‖v‖ * ‖b - a‖ < 1) :
    ∃ w, w * b = 1 ∧ ‖w‖ ≤ ‖v‖ := by
  have k : ‖1 - v * b‖ < 1 := by rw [norm_sub_rev, ← e, ← mul_sub]; exact (norm_mul_le _ _).trans_lt h
  obtain ⟨w, hw⟩ := (isUnit_of_mul_isUnit_right (sub_sub_cancel 1 (v * b) ▸ isUnit_one_sub_of_norm_lt_one k)).exists_left_inv
  refine ⟨w, hw, not_lt.1 fun l => ((IsUltrametricDist.norm_add_le_max v (w * (1 - v * b))).trans_lt
    (max_lt l ((norm_mul_le _ _).trans_lt (mul_lt_of_lt_one_right ((norm_nonneg _).trans_lt l) k)))).ne ?_⟩
  congr 1; linear_combination -v * hw

variable (R) in
structure Orth (b : ι → V) (w : ι → ℝ) (C : ℝ) : Prop where
  pos : ∀ i, 0 < w i
  nonneg : 0 ≤ C
  le : ∀ (c : ι →₀ R) i, ‖c i‖ * w i ≤ C * ‖c.sum fun i a => a • b i‖

variable (R) in
def clSpan (b : ι → V) : Submodule R V := (Submodule.span R (Set.range b)).topologicalClosure

variable {b : ι → V} {w : ι → ℝ} {C M : ℝ} [IsUltrametricDist W] (h : Orth R b w C)
include h

theorem Orth.bound (F : V →L[R] W) (M0 : 0 ≤ M) (k : ∀ i, ‖F (b i)‖ ≤ w i * M) {x : V} (hx : x ∈ clSpan R b) : ‖F x‖ ≤ C * ‖x‖ * M := by
  refine closure_minimal (t := {x | ‖F x‖ ≤ C * ‖x‖ * M}) (fun x hx => ?_) (isClosed_le (by fun_prop) (by fun_prop)) hx
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  have := h.nonneg
  rw [Set.mem_setOf, map_finsuppSum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  beta_reduce
  grw [map_smul, norm_smul_le, k, ← mul_assoc, h.le]

variable {P : V →L[R] V} (P1 : ∀ i, P (b i) = b i) (P2 : ∀ x, P x ∈ clSpan R b)
include P1 P2

theorem Orth.extend [CompleteSpace W] (v : ι → W) (M0 : 0 ≤ M) (k : ∀ i, ‖v i‖ ≤ w i * M) : ∃ F : V →L[R] W, ∀ i, F (b i) = v i := by
  have li : LinearIndependent R b := linearIndependent_iff.2 fun c (e : (c.sum fun i a => a • b i) = 0) => Finsupp.ext fun i =>
    norm_le_zero_iff.1 (le_of_mul_le_mul_right ((h.le c i).trans (by simp [e])) (h.pos i))
  let S := Submodule.span R (Set.range b)
  let G : S →ₗ[R] W := Finsupp.linearCombination R v ∘ₗ li.repr
  have := h.nonneg
  have hG : Continuous G := AddMonoidHomClass.continuous_of_bound G (C * M) fun x =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (f := fun i => li.repr x i • v i) (by positivity) fun i _ => by
      grw [norm_smul_le, k, ← mul_assoc, h.le, ← Finsupp.linearCombination_apply, li.linearCombination_repr, mul_right_comm]; rfl
  let j : S →L[R] clSpan R b := ⟨Submodule.inclusion S.le_topologicalClosure, continuous_subtype_val.subtype_mk _⟩
  refine ⟨ContinuousLinearMap.extend ⟨G, hG⟩ j ∘L P.codRestrict _ P2, fun i => ?_⟩
  have m : b i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  rw [ContinuousLinearMap.comp_apply, show P.codRestrict _ P2 (b i) = j ⟨_, m⟩ from Subtype.ext (P1 i), ContinuousLinearMap.extend_eq]
  · exact (congrArg (Finsupp.linearCombination R v) (li.repr_eq_single i ⟨_, m⟩ rfl)).trans (by simp)
  · exact (denseRange_inclusion_iff (s := (S : Set V)) subset_closure).2 subset_rfl
  · exact (AddMonoidHomClass.isometry_of_norm j fun _ => rfl).isUniformInducing

theorem Orth.cpt [IsTate R] [CompleteSpace R] [IsUltrametricDist R] (F : V →L[R] W)
    (k : ∀ ε > 0, ∀ᶠ i in cofinite, ‖F (b i)‖ ≤ w i * ε) : F ∘L P ∈ cpt R V W := fun ε e0 => by
  classical
  obtain ⟨N, N0, hN⟩ := Tate.bound P
  obtain ⟨e, e0, he⟩ := exists_pos_mul_lt e0 (C * N)
  have w0 := h.pos
  have := h.nonneg
  choose l hl using fun i => h.extend (W := R) P1 P2 (fun j => if i = j then 1 else 0) (div_nonneg (norm_nonneg (1 : R)) (w0 i).le) fun j => by
    have := w0 i; have := w0 j
    split_ifs with e
    · rw [e, mul_div_cancel₀ _ this.ne']
    · rw [norm_zero]; positivity
  let G := ∑ i ∈ (eventually_cofinite.1 (k e e0)).toFinset, (l i).smulRight (F (b i))
  refine ⟨G ∘L P, finRk_comp (sum_mem fun i _ => AddSubgroup.subset_closure ⟨_, _, rfl⟩) P, fun x =>
    (h.bound (F - G) e0.le (fun i => ?_) (P2 x)).trans (by grw [hN, ← he]; apply le_of_eq; ring)⟩
  have := w0 i
  simp [G, hl]
  split_ifs with c
  · simp; positivity
  · simpa using c

end ArtinSoluble.L.Blk.Tate
