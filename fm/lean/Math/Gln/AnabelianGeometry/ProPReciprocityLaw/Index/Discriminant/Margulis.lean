import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Discriminant
open Metric Set Filter Topology Real

variable {D : ℕ} {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] {W : Covering D Γ X}
  {L R A : ℝ} {z : ℂ} {s : ℂ → X} {f g : X → ℝ} {ν : ℕ}

theorem exists_isDisc (W : Covering D Γ X) (x : X) :
    ∃ R s, W.IsDisc (W.proj x) R s ∧ ∀ᶠ y in 𝓝 x, s (W.proj y) = y := by
  obtain ⟨e, hx, he⟩ := (W.punctures.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
    |>.isLocalHomeomorph.comp W.isCoveringMap.isLocalHomeomorph) x
  replace he (y : X) : (W.proj y).val = e y := congrFun he y
  obtain ⟨R, hR, h⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
  simp only [Covering.IsDisc, he]
  exact ⟨R, e.symm, ⟨hR, e.continuousOn_symm.mono h, fun w hw => e.right_inv (h hw)⟩,
    e.eventually_left_inverse hx⟩

def IsLogLipschitz (W : Covering D Γ X) (L : ℝ) (f : X → ℝ) : Prop :=
  ∀ ⦃z R s⦄, W.IsDisc z R s → ∀ w ∈ closedBall z (R / 2),
    f (s w) ≤ exp (L * ‖w - z‖ / R) * f (s z) ∧ f (s z) ≤ exp (L * ‖w - z‖ / R) * f (s w)

theorem abs_log_sub_le_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |log a - log b| ≤ t ↔ a ≤ exp t * b ∧ b ≤ exp t * a := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add, log_le_iff_le_exp ha,
    log_le_iff_le_exp hb, exp_add, exp_add, exp_log ha, exp_log hb]

theorem circleAverage_const_mul (c : ℝ) (u : ℂ → ℝ) (z : ℂ) (R : ℝ) :
    circleAverage (fun w => c * u w) z R = c * circleAverage u z R :=
  circleAverage_fun_smul (a := c) (f := u)

theorem circleIntegrable_comp (hs : W.IsDisc z R s) (hf : Continuous f) :
    CircleIntegrable (fun w => f (s w)) z (R / 2) :=
  (hf.comp_continuousOn (hs.2.1.mono (sphere_subset_ball (half_lt_self hs.1)))).circleIntegrable
    (half_pos hs.1).le

namespace IsLogLipschitz

theorem add_mul (hf : IsLogLipschitz W L f) (hg : IsLogLipschitz W L g) {c : ℝ} (hc : 0 ≤ c) :
    IsLogLipschitz W L fun x => f x + c * g x := fun z R s hs w hw =>
  ⟨by linarith [(hf hs w hw).1, mul_le_mul_of_nonneg_left (hg hs w hw).1 hc],
    by linarith [(hf hs w hw).2, mul_le_mul_of_nonneg_left (hg hs w hw).2 hc]⟩

theorem continuous (hf : IsLogLipschitz W L f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨R, s, hs, h⟩ := exists_isDisc W x
  have hp : Continuous fun y => (W.proj y).val := W.isCoveringMap.continuous.subtype_val
  let e (y : X) := exp (L * ‖(W.proj y).val - W.proj x‖ / R)
  have he : Tendsto e (𝓝 x) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp [e])
  have hb : ∀ᶠ y in 𝓝 x, f y ≤ e y * f x ∧ f x ≤ e y * f y := by
    filter_upwards [h, (hp.tendsto x).eventually_mem (closedBall_mem_nhds _ (half_pos hs.1))]
      with y hy hw
    simpa only [hy, h.self_of_nhds] using hf hs _ hw
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun y => (e y)⁻¹ * f x)
    (by simpa using (he.inv₀ one_ne_zero).mul_const (f x)) (by simpa using he.mul_const (f x))
    (hb.mono fun y hy => (inv_mul_le_iff₀ (exp_pos _)).2 hy.2) (hb.mono fun y hy => hy.1)

theorem le_on_sphere (hf : IsLogLipschitz W L f) (hs : W.IsDisc z R s) {w : ℂ}
    (hw : w ∈ sphere z |R / 2|) : f (s w) ≤ exp (L / 2) * f (s z) := by
  rw [abs_of_pos (half_pos hs.1)] at hw
  have hR := hs.1.ne'
  have := (hf hs w (sphere_subset_closedBall hw)).1
  rwa [mem_sphere_iff_norm.1 hw, show L * (R / 2) / R = L / 2 by field_simp] at this

end IsLogLipschitz

structure MargulisSystem (W : Covering D Γ X) (L A : ℝ) (ν : ℕ) (I : Type 1) (S : Type) where
  rank : I → ℕ
  subspace : I → S
  act : Γ → I → I
  value : I → X → ℝ
  rank_lt : ∀ i, rank i < ν
  rank_act : ∀ γ i, rank (act γ i) = rank i
  value_act : ∀ γ i x, value (act γ i) (γ • x) = value i x
  pos : ∀ i x, 0 < value i x
  bddAbove : ∀ x, BddAbove (range fun i => value i x)
  superharmonic : ∀ i z R s, W.IsDisc z R s → IsAlmostSuperharmonic L 0 (fun w => value i (s w)) z R
  proportional : ∀ i j, subspace i = subspace j → ∃ c, ∀ x, value i x = c * value j x
  supermodular : ∀ i j, rank i = rank j → subspace i ≠ subspace j → ∀ x,
    ∃ k l, A * value i x * (A * value j x) ≤ value k x * value l x

namespace MargulisSystem
variable {I : Type 1} {S : Type} (M : MargulisSystem W L A ν I S)

def sup (r : ℕ) (x : X) : ℝ := ⨆ i : {i // M.rank i = r}, M.value i x

def total (x : X) : ℝ := ∑ r ∈ Finset.range ν, M.sup r x

theorem le_sup {i : I} {r : ℕ} (h : M.rank i = r) (x : X) : M.value i x ≤ M.sup r x :=
  le_ciSup (f := fun i : {i // M.rank i = r} => M.value i x)
    ((M.bddAbove x).mono (range_subset_iff.2 fun j => mem_range_self j.val)) ⟨i, h⟩

theorem sup_le {r : ℕ} {x : X} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, M.rank i = r → M.value i x ≤ c) :
    M.sup r x ≤ c := Real.iSup_le (fun i => h i i.2) hc

theorem sup_nonneg (r : ℕ) (x : X) : 0 ≤ M.sup r x := Real.iSup_nonneg fun i => (M.pos i x).le

theorem total_nonneg (x : X) : 0 ≤ M.total x := Finset.sum_nonneg fun r _ => M.sup_nonneg r x

theorem le_total (i : I) (x : X) : M.value i x ≤ M.total x :=
  (M.le_sup rfl x).trans (Finset.single_le_sum (fun r _ => M.sup_nonneg r x)
    (Finset.mem_range.2 (M.rank_lt i)))

theorem sup_smul (r : ℕ) (γ : Γ) (x : X) : M.sup r (γ • x) = M.sup r x := by
  have h (γ : Γ) (x : X) : M.sup r x ≤ M.sup r (γ • x) :=
    M.sup_le (M.sup_nonneg _ _) fun i hi =>
      M.value_act γ i x ▸ M.le_sup ((M.rank_act γ i).trans hi) _
  exact le_antisymm (by simpa using h γ⁻¹ (γ • x)) (h γ x)

theorem total_smul (γ : Γ) (x : X) : M.total (γ • x) = M.total x := by simp [total, sup_smul]

theorem isLogLipschitz_value (i : I) : IsLogLipschitz W L (M.value i) := fun z R s hs w hw =>
  (abs_log_sub_le_iff (M.pos _ _) (M.pos _ _)).1 ((M.superharmonic i z R s hs).1 w hw)

theorem isLogLipschitz_sup (r : ℕ) : IsLogLipschitz W L (M.sup r) := fun z R s hs w hw => by
  have h {t : ℝ} {x y : X} (h : ∀ i, M.value i x ≤ exp t * M.value i y) :
      M.sup r x ≤ exp t * M.sup r y :=
    M.sup_le (mul_nonneg (exp_nonneg t) (M.sup_nonneg _ _)) fun i hi =>
      (h i).trans (mul_le_mul_of_nonneg_left (M.le_sup hi y) (exp_nonneg t))
  exact ⟨h fun i => (M.isLogLipschitz_value i hs w hw).1,
    h fun i => (M.isLogLipschitz_value i hs w hw).2⟩

theorem isLogLipschitz_total : IsLogLipschitz W L M.total := fun z R s hs w hw => by
  simp only [total, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun r _ => (M.isLogLipschitz_sup r hs w hw).1,
    Finset.sum_le_sum fun r _ => (M.isLogLipschitz_sup r hs w hw).2⟩

theorem subspace_eq (hA : 0 < A) {i j : I} {x : X} (h : M.rank i = M.rank j)
    (hi : M.total x / A < M.value i x) (hj : M.total x / A < M.value j x) :
    M.subspace i = M.subspace j := by
  by_contra hne
  obtain ⟨k, l, hkl⟩ := M.supermodular i j h hne x
  rw [div_lt_iff₀' hA] at hi hj
  exact hkl.not_gt (mul_lt_mul'' ((M.le_total k x).trans_lt hi) ((M.le_total l x).trans_lt hj)
    (M.pos _ _).le (M.pos _ _).le)

theorem circleAverage_sup_le (hA : 0 < A) (r : ℕ) (hs : W.IsDisc z R s) :
    circleAverage (fun w => M.sup r (s w)) z (R / 2) ≤
      M.sup r (s z) + exp (L / 2) * (M.total (s z) / A) := by
  set t := exp (L / 2) * (M.total (s z) / A)
  have ht : 0 ≤ t := mul_nonneg (exp_nonneg _) (div_nonneg (M.total_nonneg _) hA.le)
  have small {j : I} (hj : M.value j (s z) ≤ M.total (s z) / A) {w : ℂ}
      (hw : w ∈ sphere z |R / 2|) : M.value j (s w) ≤ t :=
    ((M.isLogLipschitz_value j).le_on_sphere hs hw).trans
      (mul_le_mul_of_nonneg_left hj (exp_nonneg _))
  have hint := circleIntegrable_comp hs (M.isLogLipschitz_sup r).continuous
  by_cases! h : ∀ i, M.rank i = r → M.value i (s z) ≤ M.total (s z) / A
  · exact le_add_of_nonneg_of_le (M.sup_nonneg _ _) (circleAverage_mono_on_of_le_circle hint
      fun w hw => M.sup_le ht fun j hj => small (h j hj) hw)
  obtain ⟨i, hr, hi⟩ := h
  set c := M.sup r (s z) / M.value i (s z)
  have hc : 0 ≤ c := div_nonneg (M.sup_nonneg _ _) (M.pos _ _).le
  have hcont := (M.isLogLipschitz_value i).continuous.const_mul c
  calc _ ≤ circleAverage (fun w => c * M.value i (s w) + t) z (R / 2) := by
        refine circleAverage_mono hint (circleIntegrable_comp hs (hcont.add_const t)) fun w hw => ?_
        have h₀ := mul_nonneg hc (M.pos i (s w)).le
        refine M.sup_le (add_nonneg h₀ ht) fun j hj => ?_
        rcases le_or_gt (M.value j (s z)) (M.total (s z) / A) with h | h
        · exact le_add_of_nonneg_of_le h₀ (small h hw)
        obtain ⟨d, hd⟩ := M.proportional j i (M.subspace_eq hA (hj.trans hr.symm) h hi)
        have hdc : d ≤ c := (le_div_iff₀ (M.pos _ _)).2 (hd _ ▸ M.le_sup hj _)
        rw [hd]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hdc (M.pos _ _).le) ht
    _ ≤ c * M.value i (s z) + t := by
        rw [circleAverage_fun_add (circleIntegrable_comp hs hcont) (circleIntegrable_const _ _ _),
          circleAverage_const, circleAverage_const_mul]
        gcongr
        simpa using (M.superharmonic i z R s hs).2
    _ = _ := by rw [div_mul_cancel₀ _ (M.pos _ _).ne']

theorem isAlmostSuperharmonic (hA : 0 < A) (r : ℕ) {K δ : ℝ} (hK : 0 ≤ K)
    (hpos : ∀ x, 0 < M.total x + K * M.sup r x) (hδ : (ν + K) * exp (L / 2) / A ≤ δ)
    (hs : W.IsDisc z R s) :
    IsAlmostSuperharmonic L δ (fun w => M.total (s w) + K * M.sup r (s w)) z R := by
  refine ⟨fun w hw => (abs_log_sub_le_iff (hpos _) (hpos _)).2
    (M.isLogLipschitz_total.add_mul (M.isLogLipschitz_sup r) hK hs w hw), ?_⟩
  have h₁ : circleAverage (fun w => M.total (s w)) z (R / 2) ≤
      M.total (s z) + ν * (exp (L / 2) * (M.total (s z) / A)) := by
    refine (circleAverage_fun_sum fun r _ =>
      circleIntegrable_comp hs (M.isLogLipschitz_sup r).continuous).trans_le ?_
    refine (Finset.sum_le_sum fun r _ => M.circleAverage_sup_le hA r hs).trans ?_
    simp [Finset.sum_add_distrib, total]
  have h₂ := mul_le_mul_of_nonneg_left (M.circleAverage_sup_le hA r hs) hK
  have h₃ := mul_le_mul_of_nonneg_right hδ (M.total_nonneg (s z))
  have h₄ := mul_nonneg (le_trans (by positivity) hδ) (mul_nonneg hK (M.sup_nonneg r (s z)))
  rw [circleAverage_fun_add (circleIntegrable_comp hs M.isLogLipschitz_total.continuous)
    (circleIntegrable_comp hs ((M.isLogLipschitz_sup r).continuous.const_mul K)),
    circleAverage_const_mul]
  linear_combination h₁ + h₂ + h₃ + h₄

theorem subspace_eq_of_isPreconnected (hA : 0 < A) {Y : Set X} (hY : IsPreconnected Y) {i j : I}
    (h : ∀ x ∈ Y, M.total x / A < M.sup (M.rank j) x) (hr : M.rank i = M.rank j) {x y : X}
    (hx : x ∈ Y) (hy : y ∈ Y) (hi : M.total x / A < M.value i x)
    (hj : M.total y / A < M.value j y) : M.subspace i = M.subspace j := by
  by_contra hne
  let U (P : S → Prop) : Set X :=
    {x | ∃ k, (M.rank k = M.rank j ∧ P (M.subspace k)) ∧ M.total x / A < M.value k x}
  have hopen (k : I) :=
    isOpen_lt (M.isLogLipschitz_total.continuous.div_const A) (M.isLogLipschitz_value k).continuous
  have hU (P : S → Prop) : IsOpen (U P) := isOpen_iff_forall_mem_open.2 fun x ⟨k, hk, hx⟩ =>
    ⟨{y | M.total y / A < M.value k y}, fun y hy => ⟨k, hk, hy⟩, hopen k, hx⟩
  have cover : Y ⊆ U (· ≠ M.subspace j) ∪ U (· = M.subspace j) := fun x hx => by
    obtain ⟨k, hk, hlt⟩ : ∃ k, M.rank k = M.rank j ∧ M.total x / A < M.value k x := by
      by_contra! hc
      exact (h x hx).not_ge (M.sup_le (div_nonneg (M.total_nonneg x) hA.le) hc)
    by_cases e : M.subspace k = M.subspace j
    exacts [.inr ⟨k, ⟨hk, e⟩, hlt⟩, .inl ⟨k, ⟨hk, e⟩, hlt⟩]
  obtain ⟨p, -, ⟨k, hk, h₁⟩, l, hl, h₂⟩ := hY _ _ (hU (· ≠ M.subspace j)) (hU (· = M.subspace j))
    cover ⟨x, hx, i, ⟨hr, hne⟩, hi⟩ ⟨y, hy, j, ⟨rfl, rfl⟩, hj⟩
  exact hk.2 ((M.subspace_eq hA (hk.1.trans hl.1.symm) h₁ h₂).trans hl.2)

end MargulisSystem

theorem exists_forall_lt_pow (c : ℝ) : ∃ C : ℕ, ∀ D : ℕ, 2 ≤ D → c < (D : ℝ) ^ C := by
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt c one_lt_two
  exact ⟨C, fun D hD => hC.trans_le (pow_le_pow_left₀ two_pos.le (mod_cast hD) C)⟩

theorem exists_subspace_act_eq (hT : ThickPartConnected) (hH : HarnackInequality) (L : ℝ) (ν : ℕ) :
    ∃ C : ℕ, ∀ {D : ℕ} {Γ X S : Type} {I : Type 1} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
      {W : Covering D Γ X} {A : ℝ} (M : MargulisSystem W L A ν I S), 2 ≤ D → (D : ℝ) ^ C ≤ A →
      ∀ x₀ ∈ W.thick, ∀ i, (∀ j, M.value j x₀ ≤ 2 * M.value i x₀) →
      ∀ γ, M.subspace (M.act γ i) = M.subspace i := by
  obtain ⟨C₀, hC₀⟩ := hH L
  obtain ⟨C₁, hC₁⟩ := exists_forall_lt_pow (max ((ν + 16 * ν) * exp (L / 2)) (16 * ν))
  refine ⟨C₀ + C₁, fun {D Γ X S I _ _ _ W A} M hD hDA x₀ hx₀ i hi γ => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 (hC₁ D hD)
  have hD₁ : (1 : ℝ) ≤ D := mod_cast by omega
  have hν : (0 : ℝ) < ν := mod_cast (M.rank_lt i).pos
  have hνA : 16 * ν < A := h₂.trans_le ((pow_le_pow_right₀ hD₁ (by omega)).trans hDA)
  have hA : 0 < A := by linarith
  have harnack (K : ℝ) (hK : 0 ≤ K) (hKν : K ≤ 16 * ν) {x y : X} (hx : x ∈ W.thick)
      (hy : y ∈ W.thick) :
      M.total x + K * M.sup (M.rank i) x ≤ 2 * (M.total y + K * M.sup (M.rank i) y) := by
    have hpos (x : X) : 0 < M.total x + K * M.sup (M.rank i) x :=
      add_pos_of_pos_of_nonneg ((M.pos i x).trans_le (M.le_total i x))
        (mul_nonneg hK (M.sup_nonneg _ _))
    have hδ : (ν + K) * exp (L / 2) / A ≤ ((D : ℝ) ^ C₀)⁻¹ := by
      rw [div_le_iff₀ hA, le_inv_mul_iff₀ (by positivity)]
      grw [hKν, h₁, ← pow_add, hDA]
    exact (hC₀ D Γ X W _ hD hpos (fun γ x => by rw [M.total_smul, M.sup_smul])
      (fun z R s hs => M.isAlmostSuperharmonic hA _ hK hpos hδ hs) x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith [inv_le_one_of_one_le₀ hD₁]) (hpos y).le)
  have hm := M.pos i x₀
  have h₀ : M.total x₀ ≤ ν * (2 * M.value i x₀) :=
    (Finset.sum_le_sum fun r _ => M.sup_le (by positivity) fun j _ => hi j).trans (by simp)
  have upper {x : X} (hx : x ∈ W.thick) : M.total x ≤ 4 * ν * M.value i x₀ := by
    linarith [harnack 0 le_rfl (by positivity) hx hx₀]
  have small {x : X} (hx : x ∈ W.thick) : M.total x / A < M.value i x₀ / 4 := by
    rw [div_lt_iff₀ hA]
    linarith [upper hx, mul_lt_mul_of_pos_right hνA hm]
  have lower {x : X} (hx : x ∈ W.thick) : M.value i x₀ / 4 ≤ M.sup (M.rank i) x := by
    refine le_of_mul_le_mul_left ?_ hν
    linarith [harnack (16 * ν) (by positivity) le_rfl hx₀ hx, upper hx, M.total_nonneg x₀,
      mul_le_mul_of_nonneg_left (M.le_sup (i := i) rfl x₀) hν.le]
  have hγ : γ • x₀ ∈ W.thick := by simpa only [Covering.thick, mem_ofPred_eq, W.proj_smul] using hx₀
  exact M.subspace_eq_of_isPreconnected hA (hT D Γ X W).2
    (fun x hx => (small hx).trans_le (lower hx)) (M.rank_act γ i) hγ hx₀
    (by linarith [small hγ, M.value_act γ i x₀]) (by linarith [small hx₀])

end MainClauses.AnabelianReciprocity.ProP.Index.Discriminant
