import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.GaussPointField
open Filter Topology Descent AnabelianReciprocityLaw.DeRham

variable {p : ℕ} [Fact p.Prime] (D : GaussPointField p)

def level (U : OpenSubgroup D.G) : Subgroup D.G := U.toSubgroup ⊓ D.res.ker

theorem geometric_le_nhds : D.geometric ≤ 𝓝 1 := inf_le_left

theorem eventually_res_eq_one : ∀ᶠ g in D.geometric, D.res g = 1 := mem_inf_of_right (mem_principal_self _)

theorem eventually_geometric {Q : D.G → Prop} : (∀ᶠ g in D.geometric, Q g) ↔ ∃ U, ∀ g ∈ D.level U, Q g := by
  rw [geometric, eventually_inf_principal]
  refine ⟨fun h => ?_, fun ⟨U, h⟩ => mem_of_superset U.mem_nhds_one fun g hg hg' => h g ⟨hg, hg'⟩⟩
  obtain ⟨s, h, hs, one⟩ := eventually_nhds_iff.1 h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs one
  exact ⟨U.1, fun g hg => h g (hU hg.1) hg.2⟩

theorem eventually_mem_level (U : OpenSubgroup D.G) : ∀ᶠ g in D.geometric, g ∈ D.level U :=
  D.eventually_geometric.2 ⟨U, fun _ => id⟩

theorem tendsto_conj (g : D.G) : Tendsto (fun h => g⁻¹ * h * g) D.geometric D.geometric :=
  .inf (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    (tendsto_principal_principal.2 fun h hh => D.res.normal_ker.conj_mem' h hh g)

theorem continuous_const_smul (g : D.G) : Continuous fun x : D.K => g • x :=
  (AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom _ D.K g) (D.norm_smul g)).continuous

theorem smul_smul_eq (g : D.G) (c : ℂ_[p]) (x : D.K) : g • c • x = act (D.res g) c • g • x := by
  rw [Algebra.smul_def, smul_mul', D.smul_algebraMap, Algebra.smul_def]

theorem smul_algebraMap_eq_self {g : D.G} (hg : D.res g = 1) (c : ℂ_[p]) :
    g • algebraMap _ D.K c = algebraMap _ _ c := by
  rw [D.smul_algebraMap, hg, act_one]

theorem kummer_mul_of_res {g : D.G} (hg : D.res g = 1) (h : D.G) : D.kummer (g * h) = D.kummer g + D.kummer h := by
  simp [D.kummer_mul, hg, cyclotomicValue]

theorem kummer_conj (g : D.G) {h : D.G} (hh : D.res h = 1) :
    D.kummer (g⁻¹ * h * g) = D.kummer h * (cyclotomicValue (D.res g))⁻¹ := by
  have := D.kummer_mul g (g⁻¹ * h * g)
  rw [show g * (g⁻¹ * h * g) = h * g by group, D.kummer_mul_of_res hh] at this
  rw [eq_mul_inv_iff_mul_eq₀ (by simp [cyclotomicValue])]
  linear_combination -this

def algebraic : Subfield D.K where
  carrier := {x | ∀ᶠ g in D.geometric, g • x = x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' h h' := by filter_upwards [h.out, h'.out] with g h h'; rw [smul_add, h, h']
  mul_mem' h h' := by filter_upwards [h.out, h'.out] with g h h'; rw [smul_mul', h, h']
  neg_mem' := by simp
  inv_mem' := by simp

theorem mem_algebraic {x : D.K} : x ∈ D.algebraic ↔ ∀ᶠ g in D.geometric, g • x = x := .rfl

theorem algebraMap_mem_algebraic (c : ℂ_[p]) : algebraMap _ D.K c ∈ D.algebraic :=
  D.eventually_res_eq_one.mono fun _ hg => D.smul_algebraMap_eq_self hg c

theorem const_mem_algebraic (c : PadicAlgCl p) : D.const c ∈ D.algebraic := D.algebraMap_mem_algebraic _

theorem t_mem_algebraic : D.t ∈ D.algebraic := D.mem_algebraic.2 (.of_forall D.smul_t)

theorem eventually_norm_smul_sub_le (x : D.K) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ g in D.geometric, ‖g • x - x‖ ≤ δ :=
  D.geometric_le_nhds <| (((D.continuous_smul x).sub (continuous_const (y := x))).norm.tendsto' 1 0
    (by simp)).eventually_le_const hδ

theorem exists_algebraic (x : D.K) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ D.algebraic, ‖x - y‖ ≤ ε := by
  obtain ⟨C, hC, ax⟩ := D.ax
  obtain ⟨U, hU⟩ := D.eventually_geometric.1 (D.eventually_norm_smul_sub_le x (div_pos hε hC))
  obtain ⟨y, hy, le⟩ := ax (D.level U) inf_le_right x _ (div_pos hε hC) hU
  exact ⟨y, D.eventually_geometric.2 ⟨U, hy⟩, le.trans_eq (mul_div_cancel₀ _ hC.ne')⟩

theorem hasImage_coboundary (x : D.K) : D.HasImage (fun g => g • x - x) 0 := ⟨x, by simp⟩

theorem hasImage_zero : D.HasImage (fun _ => 0) 0 := ⟨0, by simp⟩

variable {D} {c c' : D.G → D.K} {a w w' : D.K} {U : OpenSubgroup D.G}

namespace HasImage

theorem mem_algebraic (h : D.HasImage c w) : w ∈ D.algebraic := h.elim fun _ h => h.mono fun _ => And.left

theorem congr (h : D.HasImage c w) (eq : ∀ᶠ g in D.geometric, c g = c' g) : D.HasImage c' w :=
  h.imp fun _ h => (h.and eq).mono fun _ h => h.2 ▸ h.1

theorem add (h : D.HasImage c w) (h' : D.HasImage c' w') : D.HasImage (fun g => c g + c' g) (w + w') := by
  obtain ⟨x, h⟩ := h
  obtain ⟨x', h'⟩ := h'
  refine ⟨x + x', ?_⟩
  filter_upwards [h, h'] with g h h'
  simp only [smul_add, h.1, h'.1, true_and]
  linear_combination h.2 + h'.2

theorem mul_left (h : D.HasImage c w) (ha : a ∈ D.algebraic) : D.HasImage (fun g => a * c g) (a * w) := by
  obtain ⟨x, h⟩ := h
  refine ⟨a * x, ?_⟩
  filter_upwards [h, D.mem_algebraic.1 ha] with g h ha
  simp only [smul_mul', ha, h.1, true_and]
  rw [← mul_sub, h.2, mul_sub, mul_smul_comm]

theorem smul (h : D.HasImage c w) (a : ℂ_[p]) : D.HasImage (fun g => a • c g) (a • w) := by
  simpa only [Algebra.smul_def] using h.mul_left (D.algebraMap_mem_algebraic a)

theorem neg (h : D.HasImage c w) : D.HasImage (fun g => -c g) (-w) := by simpa using h.smul (-1)

theorem sub (h : D.HasImage c w) (h' : D.HasImage c' w') : D.HasImage (fun g => c g - c' g) (w - w') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type} {s : Finset ι} {c : ι → D.G → D.K} {w : ι → D.K} (h : ∀ i ∈ s, D.HasImage (c i) (w i)) :
    D.HasImage (fun g => ∑ i ∈ s, c i g) (∑ i ∈ s, w i) := by
  induction s using Finset.cons_induction with
  | empty => exact D.hasImage_zero
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem unique (h : D.HasImage c w) (h' : D.HasImage c w') : w = w' := by
  obtain ⟨x, h⟩ := h.sub h'
  obtain ⟨U, h⟩ := D.eventually_geometric.1 h
  obtain ⟨C, hC, tate⟩ := D.tate U
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [dist_eq_norm, ← mul_div_cancel₀ ε hC.ne']
  refine tate _ (-x) _ (div_pos hε hC) fun g hg hg' => (h g ⟨hg, hg'⟩).imp id fun h => ?_
  rw [smul_neg, show -(g • x) - -x - D.kummer g • (w - w') = 0 by linear_combination -h, norm_zero]
  positivity

theorem conj (h : D.HasImage c w) (g : D.G) :
    D.HasImage (fun h => g • c (g⁻¹ * h * g)) ((cyclotomicValue (D.res g))⁻¹ • g • w) := by
  obtain ⟨x, h⟩ := h
  refine ⟨g • x, ?_⟩
  filter_upwards [(D.tendsto_conj g).eventually h, D.eventually_res_eq_one] with k h hk
  have comm (y : D.K) : k • g • y = g • (g⁻¹ * k * g) • y := by simp only [mul_smul, smul_inv_smul]
  constructor
  · rw [D.smul_smul_eq, hk, act_one, comm, h.1]
  · rw [comm, ← smul_sub, h.2, smul_sub, D.smul_smul_eq, D.act_kummer, D.kummer_conj g hk, mul_smul]

end HasImage

variable (D) in
def HasImageOn (U : OpenSubgroup D.G) (c : D.G → D.K) (w : D.K) : Prop :=
  ∃ x : D.K, ∀ g ∈ D.level U, g • w = w ∧ g • x - x = c g - D.kummer g • w

theorem HasImageOn.hasImage (h : D.HasImageOn U c w) : D.HasImage c w :=
  h.imp fun _ h => (D.eventually_mem_level U).mono h

theorem exists_eq_coboundary (hc : ∀ g ∈ D.level U, ∀ h ∈ D.level U, c (g * h) = c g + g • c h)
    (zero : ∀ᶠ g in D.geometric, c g = 0) : ∃ x : D.K, ∀ g ∈ D.level U, g • x - x = c g := by
  obtain ⟨V, hV⟩ := D.eventually_geometric.1 zero
  have := V.toSubgroup.finiteIndex_of_finite_quotient
  let Q := D.level U ⧸ V.toSubgroup.subgroupOf (D.level U)
  have := Fintype.ofFinite Q
  refine ⟨-((Fintype.card Q : ℂ_[p])⁻¹ • ∑ q : Q, c q.out), fun g hg => ?_⟩
  have key : ∑ q : Q, (c g + g • c q.out) = ∑ q : Q, c q.out := by
    refine Fintype.sum_equiv (MulAction.toPerm (⟨g, hg⟩ : D.level U)) _ _ fun q => ?_
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (V.toSubgroup.subgroupOf (D.level U)) (⟨g, hg⟩ * q.out)
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, hv, Subgroup.coe_mul,
      hc _ (Subtype.prop _) _ v.1.2, hV v ⟨v.2, v.1.2.2⟩, smul_zero, add_zero]
    exact (hc g hg _ q.out.2).symm
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← eq_sub_iff_add_eq] at key
  rw [smul_neg, D.smul_smul_eq, map_inv₀, map_natCast, neg_sub_neg, ← smul_sub, ← key, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ_[p], Finset.card_univ, inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

theorem HasImage.hasImageOn (h : D.HasImage c w)
    (hc : ∀ g ∈ D.level U, ∀ h ∈ D.level U, c (g * h) = c g + g • c h) : D.HasImageOn U c w := by
  have fixed (g) (hg : g ∈ D.level U) : g • w = w := by
    have := (h.conj g).unique <| (h.add (D.hasImage_coboundary (c g))).congr <|
      (D.eventually_mem_level U).mono fun k hk => by
        have := hc g hg _ (mul_mem (mul_mem (inv_mem hg) hk) hg)
        rw [show g * (g⁻¹ * k * g) = k * g by group, hc k hk g hg] at this
        linear_combination this
    simpa [show D.res g = 1 from hg.2, cyclotomicValue] using this
  obtain ⟨x, h⟩ := h
  obtain ⟨y, hy⟩ := exists_eq_coboundary (U := U) (c := fun g => c g - D.kummer g • w - (g • x - x))
    (fun g hg k hk => by
      simp only [hc g hg k hk, D.kummer_mul_of_res hg.2, smul_sub, D.smul_smul_eq, D.act_kummer, fixed g hg,
        mul_smul, add_smul]
      ring)
    (h.mono fun g h => sub_eq_zero.2 h.2.symm)
  exact ⟨x + y, fun g hg => ⟨fixed g hg, by rw [smul_add]; linear_combination hy g hg⟩⟩

theorem HasImageOn.sub (h : D.HasImageOn U c w) (h' : D.HasImageOn U c' w') :
    D.HasImageOn U (fun g => c g - c' g) (w - w') := by
  obtain ⟨x, h⟩ := h
  obtain ⟨x', h'⟩ := h'
  refine ⟨x - x', fun g hg => ?_⟩
  simp only [smul_sub, (h g hg).1, (h' g hg).1, true_and]
  linear_combination (h g hg).2 - (h' g hg).2

variable (D U) in
theorem exists_norm_image_le : ∃ C > 0, ∀ c w, ∀ δ > 0, D.HasImageOn U c w → (∀ g ∈ D.level U, ‖c g‖ ≤ δ) →
    ‖w‖ ≤ C * δ := by
  obtain ⟨C, hC, tate⟩ := D.tate U
  refine ⟨C, hC, fun c w δ hδ ⟨x, h⟩ le => tate w (-x) δ hδ fun g hg hg' => (h g ⟨hg, hg'⟩).imp id fun h => ?_⟩
  rw [smul_neg, show -(g • x) - -x - D.kummer g • w = -c g by linear_combination -h, norm_neg]
  exact le g ⟨hg, hg'⟩

variable (D U) in
theorem exists_norm_primitive_le : ∃ C, ∀ c w, ∀ δ > 0, D.HasImageOn U c w → (∀ g ∈ D.level U, ‖c g‖ ≤ δ) →
    ∃ x : D.K, ‖x‖ ≤ C * δ ∧ ∀ g ∈ D.level U, g • w = w ∧ g • x - x = c g - D.kummer g • w := by
  obtain ⟨C, hC, bound⟩ := D.exists_norm_image_le U
  obtain ⟨A, -, ax⟩ := D.ax
  obtain ⟨B, hB, kummer⟩ := (isCompact_range D.continuous_kummer).isBounded.exists_pos_norm_le
  refine ⟨A * (1 + B * C), fun c w δ hδ h le => ?_⟩
  have hw := bound c w δ hδ h le
  obtain ⟨x, h⟩ := h
  obtain ⟨y, hy, near⟩ := ax (D.level U) inf_le_right x (δ + B * (C * δ)) (by positivity) fun g hg => by
    rw [(h g hg).2]
    exact norm_sub_le_of_le (le g hg)
      ((norm_smul_le _ _).trans (mul_le_mul (kummer _ ⟨g, rfl⟩) hw (norm_nonneg _) hB.le))
  exact ⟨x - y, near.trans_eq (by ring), fun g hg => by rw [smul_sub, hy g hg, sub_sub_sub_cancel_right]; exact h g hg⟩

theorem exists_hasImageOn_of_approx (S : Ideal D.K)
    (h : ∀ δ > 0, ∃ c', ∃ w ∈ S, D.HasImageOn U c' w ∧ ∀ g ∈ D.level U, ‖c' g - c g‖ ≤ δ) :
    ∃ w ∈ S, D.HasImageOn U c w := by
  choose d w mem image near using fun n : ℕ => h ((1 / 2) ^ n) (by positivity)
  have small (n g) (hg : g ∈ D.level U) : ‖d (n + 1) g - d n g‖ ≤ 2 * (1 / 2) ^ n := by
    rw [← sub_sub_sub_cancel_right _ _ (c g), two_mul]
    exact norm_sub_le_of_le ((near _ g hg).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ))
      (near n g hg)
  obtain ⟨C, -, hC⟩ := D.exists_norm_image_le U
  obtain ⟨B, hB⟩ := D.exists_norm_primitive_le U
  choose x le hx using fun n => hB _ _ _ (by positivity) ((image (n + 1)).sub (image n)) (small n)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := w) (1 / 2) (C * 2) (by norm_num)
    fun n => by
      rw [dist_eq_norm', mul_assoc]
      exact hC _ _ _ (by positivity) ((image (n + 1)).sub (image n)) (small n))
  obtain ⟨z, hz⟩ := ((summable_geometric_two.mul_left 2).mul_left B).of_norm_bounded le
  obtain ⟨y, hy⟩ := image 0
  have lim := hz.tendsto_sum_nat.const_add y
  refine ⟨v, (Submodule.closed_of_finiteDimensional S).mem_of_tendsto hv (.of_forall mem), y + z, fun g hg => ⟨?_, ?_⟩⟩
  · exact (isClosed_eq (D.continuous_const_smul g) continuous_id).mem_of_tendsto hv
      (.of_forall fun n => (image n).elim fun _ h => (h g hg).1)
  have hd : Tendsto (d · g) atTop (𝓝 (c g)) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ => norm_nonneg _) (near · g hg) summable_geometric_two.tendsto_atTop_zero
  refine tendsto_nhds_unique ((((D.continuous_const_smul g).tendsto _).comp lim).sub lim)
    ((hd.sub (hv.const_smul (D.kummer g))).congr fun n => ?_)
  induction n with
  | zero => simpa using (hy g hg).2.symm
  | succ n ih =>
    have := (hx n g hg).2
    simp only [Function.comp_apply, Finset.sum_range_succ, smul_add, smul_sub] at ih this ⊢
    linear_combination ih - this

end MainClauses.AnabelianReciprocity.ProP.Two.GaussPointField
