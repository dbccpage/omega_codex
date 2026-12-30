import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Means
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Weyl
import Gln.AnabelianGeometry.TeichmullerForms.Theta.States.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {p : ℕ} [Fact p.Prime] {U I 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]

def Sample.diff (A : Sample U) : Sample U := (A.map (-·)).conv A

theorem Sample.avg_diff (A : Sample U) (f : U → 𝕜) : A.diff.avg f = A.avg fun b => A.avg fun a => f (a - b) := by
  simp [diff, avg_conv, neg_add_eq_sub]

variable (p) in
structure IsDiffuseFilter (l : Filter (Sample U)) : Prop where
  countable : l.IsCountablyGenerated
  tower : ∀ s ∈ l, ∃ R > 0, ∀ f g : U → ℝ, (∀ B ∈ s, (∀ i j, ‖B.pt i - B.pt j‖ ≤ R) → B.avg f ≤ B.avg g) →
    ∀ᶠ A in l, A.avg f ≤ A.avg g
  gap : ∀ M : ℝ, ∃ c < 1, ∀ δ > 0, ∀ᶠ A in l, ∀ ξ : U →L[ℚ_[p]] ℚ_[p], δ ≤ ‖ξ‖ → ‖ξ‖ ≤ M →
    ‖A.avg (character ξ.toLinearMap)‖ ≤ c
  sparseNearHyperplane : ∀ ξ : U →L[ℚ_[p]] ℚ_[p], ξ ≠ 0 → ∀ C, ∀ ε > (0 : ℝ),
    ∀ᶠ A in l, A.diff.avg (fun a => if ‖ξ a‖ ≤ C then 1 else 0) ≤ ε

section trees
variable {ι : Type} {q : ℝ}

variable (p q) in
def IsTree : ∀ J, ((Fin J → ι) → U) → Prop
  | 0, _ => True
  | J + 1, T => (∀ i, IsTree J fun k => T (Fin.cons i k)) ∧ (∀ k k', ‖T k - T k'‖ ≤ 2 * q ^ (J + 1)) ∧
    ∀ ξ : U →L[ℚ_[p]] ℚ_[p], ∃ i j, ∀ k k', ‖ξ‖ * q ^ J ≤ ‖ξ (T (Fin.cons i k) - T (Fin.cons j k'))‖

theorem IsTree.translate {J} {T : (Fin J → ι) → U} (h : IsTree p q J T) (y : U) : IsTree p q J (y + T ·) := by
  induction J with
  | zero => trivial
  | succ J ih => exact ⟨fun i => ih (h.1 i), by simpa only [add_sub_add_left_eq_sub] using h.2⟩

variable [Fintype ι]

theorem expect_cons {J} (f : (Fin (J + 1) → ι) → 𝕜) : 𝔼 k, f k = 𝔼 i, 𝔼 k, f (Fin.cons i k) :=
  (Fintype.expect_equiv (Fin.consEquiv fun _ => ι) _ f fun _ => rfl).symm.trans
    (Finset.expect_product Finset.univ Finset.univ _)

variable [Nonempty ι]

theorem expect_le_sub {f : ι → ℝ} {M δ : ℝ} (h : ∀ i, f i ≤ M) (i : ι) (hi : f i ≤ M - δ) :
    𝔼 i, f i ≤ M - δ / Fintype.card ι := by
  rw [le_sub_comm, ← Fintype.expect_const (ι := ι) M, ← Finset.expect_sub_distrib, Fintype.expect_eq_sum_div_card]
  gcongr
  exact (le_sub_comm.1 hi).trans (Finset.single_le_sum (fun i _ => sub_nonneg.2 (h i)) (Finset.mem_univ i))

theorem norm_expect_le_of_le {f : ι → ℂ} {c : ℝ} (h : ∀ i, ‖f i‖ ≤ c) : ‖𝔼 i, f i‖ ≤ c :=
  Sample.norm_avg_le ⟨ι, id⟩ h

theorem exists_norm_stdChar_add_one_le (M : ℝ) :
    ∃ δ > 0, ∀ x : ℚ_[p], 2 ≤ ‖x‖ → ‖x‖ ≤ M → ‖stdChar p x + 1‖ ≤ 2 - δ := by
  obtain ⟨δ, hδ, h⟩ := ((isCompact_closedBall (0 : ℚ_[p]) M).inter_right
    (isClosed_le (continuous_const (y := 2)) continuous_norm)).exists_forall_le' (a := 0)
    (f := fun x => 2 - ‖stdChar p x + 1‖) (Continuous.continuousOn (by fun_prop)) fun x hx => by
      have : stdChar p x ≠ 1 := fun h => by linarith [stdChar_eq_one_iff_norm_le.1 h, show 2 ≤ ‖x‖ from hx.2]
      simpa [one_add_one_eq_two] using norm_add_lt_of_not_sameRay ((not_sameRay_iff_of_norm_eq (by simp)).2 this)
  exact ⟨δ, hδ, fun x h₁ h₂ => le_sub_comm.1 (h x ⟨by simpa, h₁⟩)⟩

theorem IsTree.gap (hq : 1 < q) (M : ℝ) : ∃ c < 1, ∀ ξ : U →L[ℚ_[p]] ℚ_[p], ‖ξ‖ ≤ M → ∀ J, 2 ≤ ‖ξ‖ * q ^ J →
    ∀ T : (Fin (J + 1) → ι) → U, IsTree p q (J + 1) T → ‖𝔼 k, character ξ.toLinearMap (T k)‖ ≤ c := by
  obtain ⟨δ, hδ, h⟩ := exists_norm_stdChar_add_one_le (p := p) (2 * q * max M (2 * q))
  have : 0 < δ / Fintype.card (ι × ι) := by positivity
  refine ⟨(2 - δ / Fintype.card (ι × ι)) / 2, by linarith, fun ξ hM J => ?_⟩
  have key (J) (h₁ : ‖ξ‖ * q ^ J ≤ max M (2 * q)) (h₂ : 2 ≤ ‖ξ‖ * q ^ J) (T : (Fin (J + 1) → ι) → U)
      (hT : IsTree p q (J + 1) T) : ‖𝔼 k, character ξ.toLinearMap (T k)‖ ≤ (2 - δ / Fintype.card (ι × ι)) / 2 := by
    rw [expect_cons, Finset.expect_comm]
    refine norm_expect_le_of_le fun k => ?_
    obtain ⟨i, j, hij⟩ := hT.2.2 ξ
    set z := fun i => character ξ.toLinearMap (T (Fin.cons i k))
    have h₃ := h _ (h₂.trans (hij k k)) ((ξ.le_opNorm_of_le (hT.2.1 _ _)).trans (by rw [pow_succ]; nlinarith))
    have h₄ := (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_sub (f := fun i : ι × ι => ‖z i.1 + z i.2‖) (M := 2)
      (fun _ => (norm_add_le _ _).trans (by norm_num [z])) (i, j) (le_of_eq_of_le (by
        rw [← mul_one ‖_ + (1 : ℂ)‖, ← norm_character ξ.toLinearMap (T (Fin.cons j k)), ← norm_mul]
        simp [z, character, add_mul, ← AddChar.map_add_eq_mul]) h₃))
    rw [← Finset.univ_product_univ, Finset.expect_product] at h₄
    simp only [Finset.expect_add_distrib, Fintype.expect_const, ← two_mul, norm_mul, Complex.norm_ofNat] at h₄
    linarith
  induction J with
  | zero => exact key 0 (by simp [hM])
  | succ J ih =>
    obtain hJ | hJ := le_total 2 (‖ξ‖ * q ^ J)
    · exact fun _ T hT => by rw [expect_cons]; exact norm_expect_le_of_le fun i => ih hJ _ (hT.1 i)
    · exact key _ (le_max_of_le_right (by rw [pow_succ]; nlinarith))

theorem IsTree.expect_near_hyperplane_le (hq : 1 < q) {ξ : U →L[ℚ_[p]] ℚ_[p]} (hξ : ξ ≠ 0) (C : ℝ) (n : ℕ) :
    ∀ᶠ J in atTop, ∀ T : (Fin J → ι) → U, IsTree p q J T → ∀ b,
      𝔼 k, (if ‖ξ (T k - b)‖ ≤ C then 1 else 0) ≤ (1 - (Fintype.card ι : ℝ)⁻¹) ^ n := by
  induction n with
  | zero => exact .of_forall fun _ _ _ _ => Finset.expect_le Finset.univ_nonempty fun _ _ => by split_ifs <;> simp
  | succ n ih =>
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [ih, ((tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop
      (norm_pos_iff.2 hξ)).eventually_gt_atTop (C + C)] with J ih hJ T hT b
    obtain ⟨i, hi⟩ : ∃ i, ∀ k, ¬‖ξ (T (Fin.cons i k) - b)‖ ≤ C := by
      by_contra! h
      choose k hk using h
      obtain ⟨i, j, hij⟩ := hT.2.2 ξ
      exact (hJ.trans_le (hij (k i) (k j))).not_ge (by simpa using norm_sub_le_of_le (hk i) (hk j))
    rw [expect_cons, pow_succ, mul_one_sub]
    exact expect_le_sub (fun i => ih _ (hT.1 i) b) i (by simp only [hi]; simp)

variable (p U ι q) in
def deepTrees : Filter (Sample U) :=
  map (fun T : Σ J, {T : (Fin J → ι) → U // IsTree p q J T} => ⟨_, T.2.1⟩) (comap Sigma.fst atTop)

theorem eventually_deepTrees {P : Sample U → Prop} : (∀ᶠ A in deepTrees p U ι q, P A) ↔
    ∀ᶠ J in atTop, ∀ T : (Fin J → ι) → U, IsTree p q J T → P ⟨_, T⟩ := by
  rw [deepTrees, eventually_map, eventually_comap]
  exact eventually_congr (.of_forall fun J => ⟨fun h T hT => h ⟨J, T, hT⟩ rfl, by rintro h T rfl; exact h _ T.2.2⟩)

theorem isDiffuseFilter_deepTrees (hq : 1 < q) : IsDiffuseFilter p (deepTrees p U ι q) where
  countable := by unfold deepTrees; infer_instance
  tower s hs := by
    obtain ⟨l, hl⟩ := eventually_atTop.1 ((eventually_deepTrees (P := (· ∈ s))).1 hs)
    refine ⟨2 * q ^ (l + 1), by positivity, fun f g h => eventually_deepTrees.2 (eventually_atTop.2
      ⟨l + 1, Nat.le_induction (fun T hT => h _ (hl _ l.le_succ T hT) hT.2.1) fun J _ ih T hT => ?_⟩)⟩
    exact (expect_cons _).trans_le ((Finset.expect_le_expect fun i _ => ih _ (hT.1 i)).trans_eq
      (expect_cons fun k => g (T k)).symm)
  gap M := by
    obtain ⟨c, hc, h⟩ := IsTree.gap (p := p) (U := U) (ι := ι) hq M
    refine ⟨c, hc, fun δ hδ => ?_⟩
    rw [eventually_deepTrees, ← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop hδ).eventually_ge_atTop 2]
      with J hJ T hT ξ h₁ h₂
    exact h ξ h₂ J (hJ.trans (by gcongr)) T hT
  sparseNearHyperplane ξ hξ C ε hε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (sub_lt_self 1 (by positivity : 0 < (Fintype.card ι : ℝ)⁻¹))
    refine eventually_deepTrees.2 ((IsTree.expect_near_hyperplane_le (ι := ι) hq hξ C n).mono fun J h T hT => ?_)
    rw [Sample.avg_diff]
    exact Sample.avg_le _ fun _ => (h T hT _).trans hn.le

end trees

section existence
variable {S : Set U}

theorem exists_step_of_isDiffuse (h : IsDiffuse ℚ_[p] S) : ∃ C ≥ 0, ∀ y ∈ S, ∀ r ≥ 1, ∀ ξ : U →L[ℚ_[p]] ℚ_[p],
    ∃ z ∈ S, ‖z - y‖ ≤ C * r ∧ ‖ξ‖ * r ≤ ‖ξ (z - y)‖ := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨t, ht⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  refine ⟨|C| * (2 * ‖t‖), by positivity, fun y hy r hr ξ => ?_⟩
  obtain hξ | hξ := (norm_nonneg ξ).eq_or_lt
  · exact ⟨y, hy, by rw [sub_self, norm_zero]; positivity, by simp [← hξ]⟩
  have := mt (ξ.opNorm_le_of_shell (ε := 2 * r * ‖t‖) (by positivity) (half_pos hξ).le ht) (half_lt_self hξ).not_ge
  rw [mul_div_cancel_right₀ _ (by positivity)] at this
  push Not at this
  obtain ⟨v, h₁, h₂, h₃⟩ := this
  obtain ⟨z, hz, h₄, h₅⟩ := hC y hy ξ v (by linarith)
  exact ⟨z, hz, by nlinarith [le_abs_self C, abs_nonneg C], le_trans (by simp only [ξ.coe_coe]; nlinarith) h₅⟩

theorem le_norm_apply_sub (ξ : U →L[ℚ_[p]] ℚ_[p]) {a b a' b' : U} {r : ℝ} (ha : ‖a' - a‖ ≤ r) (hb : ‖b' - b‖ ≤ r) :
    ‖ξ (a - b)‖ ≤ ‖ξ (a' - b')‖ + ‖ξ‖ * (r + r) := by
  refine le_of_eq_of_le ?_ (norm_sub_le_of_le le_rfl (ξ.le_opNorm_of_le (norm_sub_le_of_le ha hb)))
  simp only [map_sub]
  ring_nf

variable [FiniteDimensional ℚ_[p] U]

theorem exists_branches_of_isDiffuse (h : IsDiffuse ℚ_[p] S) : ∃ (n : ℕ) (C : ℝ), ∀ y ∈ S, ∀ t : ℚ_[p], 1 ≤ ‖t‖ →
    ∃ z : Fin (n + 1) → U, (∀ i, z i ∈ S ∧ ‖z i - y‖ ≤ C * ‖t‖) ∧
      ∀ ξ : U →L[ℚ_[p]] ℚ_[p], ∃ i j, 3 * ‖ξ‖ * ‖t‖ ≤ ‖ξ (z i - z j)‖ := by
  have := FiniteDimensional.proper ℚ_[p] U
  obtain ⟨C, hC, h⟩ := exists_step_of_isDiffuse h
  let u := TopologicalSpace.denseSeq U
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : U) (C * 7)).elim_finite_subcover (fun i => Metric.ball (u i) 1)
    (fun _ => Metric.isOpen_ball) fun x _ =>
      Set.mem_iUnion.2 ((TopologicalSpace.denseRange_denseSeq U).exists_dist_lt x one_pos)
  refine ⟨s.sup id, C * 7, fun y hy t ht => ?_⟩
  have t0 : 0 < ‖t‖ := by positivity
  let B := {z ∈ S | ‖z - y‖ ≤ C * 7 * ‖t‖}
  have hB : y ∈ B := ⟨hy, by rw [sub_self, norm_zero]; positivity⟩
  have (i : ℕ) : ∃ z ∈ B, ∀ x ∈ B, ‖t⁻¹ • (x - y) - u i‖ ≤ 1 → ‖z - x‖ ≤ 2 * ‖t‖ := by
    by_cases h : ∃ z ∈ B, ‖t⁻¹ • (z - y) - u i‖ ≤ 1
    · refine h.imp fun z hz => ⟨hz.1, fun x _ hx => ?_⟩
      simpa [← smul_sub, norm_smul, inv_mul_le_iff₀' t0, one_add_one_eq_two] using norm_sub_le_of_le hz.2 hx
    · exact ⟨y, hB, fun x h₁ h₂ => (h ⟨x, h₁, h₂⟩).elim⟩
  choose z hz hz' using this
  have near (x) (hx : x ∈ B) : ∃ i : Fin (s.sup id + 1), ‖z i - x‖ ≤ 2 * ‖t‖ := by
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (@hs (t⁻¹ • (x - y)) (by simpa [norm_smul, inv_mul_le_iff₀' t0] using hx.2))
    exact ⟨⟨i, Nat.lt_succ_of_le (s.le_sup (f := id) hi)⟩, hz' i x hx (mem_ball_iff_norm.1 h).le⟩
  refine ⟨fun i => z i, fun i => hz i, fun ξ => ?_⟩
  obtain ⟨x, hx, h₁, h₂⟩ := h y hy (7 * ‖t‖) (by linarith) ξ
  obtain ⟨i, hi⟩ := near x ⟨hx, by linarith⟩
  obtain ⟨j, hj⟩ := near y hB
  exact ⟨i, j, by linarith [le_norm_apply_sub ξ hi hj]⟩

theorem exists_isDiffuseFilter (h : IsDiffuse ℚ_[p] S) :
    ∃ l, IsDiffuseFilter p l ∧ ∀ s ∈ l, ∃ A : Sample U, (∀ i, A.pt i ∈ S) ∧ ∀ y, A.map (y + ·) ∈ s := by
  obtain ⟨n, C, hC⟩ := exists_branches_of_isDiffuse h
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℚ_[p] (max 1 (C + 1))
  obtain ⟨t1, tC⟩ := max_lt_iff.1 ht
  have key (J) : ∀ y ∈ S, ∃ T : (Fin J → Fin (n + 1)) → U, IsTree p ‖t‖ J T ∧ ∀ k, T k ∈ S ∧ ‖T k - y‖ ≤ ‖t‖ ^ J := by
    induction J with
    | zero => exact fun y hy => ⟨fun _ => y, trivial, by simpa⟩
    | succ J ih =>
      intro y hy
      have h1 := one_le_pow₀ (n := J) t1.le
      obtain ⟨z, hz, hξ⟩ := hC y hy (t ^ J) (by rwa [norm_pow])
      rw [norm_pow] at hz hξ
      choose T hT hS using fun i => ih _ (hz i).1
      have near (i k) : ‖T i k - y‖ ≤ ‖t‖ ^ (J + 1) :=
        (norm_sub_le_norm_sub_add_norm_sub _ (z i) _).trans (by rw [pow_succ]; nlinarith [(hS i k).2, (hz i).2])
      refine ⟨fun k => T (k 0) (Fin.tail k), ⟨hT, fun k k' => ?_, fun ξ => ?_⟩, fun k => ⟨(hS _ _).1, near _ _⟩⟩
      · simpa [two_mul] using norm_sub_le_of_le (near (k 0) (Fin.tail k)) (near (k' 0) (Fin.tail k'))
      · obtain ⟨i, j, hij⟩ := hξ ξ
        refine ⟨i, j, fun k k' => ?_⟩
        simp only [Fin.cons_zero, Fin.tail_cons]
        linarith [le_norm_apply_sub ξ (hS i k).2 (hS j k').2]
  refine ⟨_, isDiffuseFilter_deepTrees (ι := Fin (n + 1)) t1, fun s hs => ?_⟩
  obtain ⟨J, hJ⟩ := ((eventually_deepTrees (P := (· ∈ s))).1 hs).exists
  obtain ⟨T, hT, hS⟩ := key J _ h.1.some_mem
  exact ⟨⟨_, T⟩, fun k => (hS k).1, fun y => hJ _ (hT.translate y)⟩

end existence

variable {F G : U → ℂ}

variable (p) in
def Negligible (F : U → ℂ) : Prop := ∀ l, IsDiffuseFilter p l → ∀ ε > 0, ∀ᶠ A in l, A.avg (fun y => ‖F y‖) ≤ ε

theorem negligible_zero : Negligible p fun _ : U => 0 := fun _ _ _ hε => by simp [hε.le]

theorem Negligible.add (hF : Negligible p F) (hG : Negligible p G) : Negligible p fun y => F y + G y :=
  fun l hl ε hε => by
  filter_upwards [hF l hl _ (half_pos hε), hG l hl _ (half_pos hε)] with A h₁ h₂
  exact (A.avg_mono (g := fun y => ‖F y‖ + ‖G y‖) fun _ => norm_add_le _ _).trans (by rw [A.avg_add]; linarith)

theorem Negligible.bounded_mul (hG : Negligible p G) (hF : Bounded F) : Negligible p fun y => F y * G y :=
  fun l hl ε hε => by
  obtain ⟨C, hC, hF⟩ := hF.exists_pos
  filter_upwards [hG l hl _ (div_pos hε hC)] with A h
  exact (A.avg_mono (g := fun y => C * ‖G y‖) fun _ => norm_mul_le_of_le (hF _) le_rfl).trans
    (by rwa [A.avg_const_mul, ← le_div_iff₀' hC])

theorem IsUniformLimit.negligible (h : IsUniformLimit (Negligible p) F) : Negligible p F := fun l hl ε hε => by
  obtain ⟨G, hG, h⟩ := h _ (half_pos hε)
  filter_upwards [hG l hl _ (half_pos hε)] with A hA
  exact (A.avg_mono (g := fun y => ‖G y‖ + ε / 2) fun _ => norm_le_norm_add_const_of_dist_le
    ((dist_eq_norm _ _).trans_le (h _))).trans (by rw [A.avg_add, A.avg_const]; linarith)

variable [FiniteDimensional ℚ_[p] U]

theorem Negligible.exists_norm_le (hF : Negligible p F) {S : Set U} (hS : IsDiffuse ℚ_[p] S) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S, ‖F y‖ ≤ ε := by
  obtain ⟨l, hl, h⟩ := exists_isDiffuseFilter hS
  obtain ⟨A, hA, h⟩ := h _ (hF l hl _ (half_pos hε))
  by_contra! hn
  exact (half_lt_self hε).not_ge ((A.le_avg fun i => (hn _ (hA i)).le).trans (by simpa using h 0))

theorem Negligible.tendsto (hF : Negligible p F) : Tendsto F (conull U) (𝓝 0) := by
  obtain ⟨l, hl, h⟩ := exists_isDiffuseFilter (p := p) (S := (Set.univ : Set U))
    ⟨Set.univ_nonempty, 1, fun y _ ξ v _ => ⟨v + y, by simp⟩⟩
  refine HasMean.tendsto_conull fun ε hε => (h _ (hF l hl ε hε)).imp fun A hA y => ?_
  rw [sub_zero, Real.norm_of_nonneg (A.le_avg (f := fun a => ‖F (y + a)‖) fun _ => norm_nonneg _)]
  exact hA.2 y

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
