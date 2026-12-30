import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.Sections

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Division
open Submodule Filter
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {K Z : IntermediateField Qbar F}
  {t e : Set F} {s f g φ : F} {d j : ℕ} {C : Coordinates F d} {a z z' : Point F}

theorem chartForms_mono (h : Z ≤ K) : chartForms C Z t e s ≤ chartForms C K t e s :=
  iSup_mono fun _ => divBy_mono (forms_mono h)

section periodMap
variable (A : PeriodMap p F)

def pointIdeal (a : Point F) (s : F) : Submodule Qbar F := (chart A.tower A.t s).toSubmodule ⊓ vanishing a

def kernelForms (C : Coordinates F d) (e : Set F) (a : Point F) (s : F) : Submodule Qbar F :=
  pointIdeal A a s * chartForms C ⊤ A.t e s

def vanishingSections (a : Point F) (s : F) (w : ℕ) : Submodule Qbar F :=
  sections A.tower (A.t ^ w) ⊓ divBy (s ^ w)⁻¹ (vanishing a)

variable {A}

theorem mem_vanishingSections {w : ℕ} :
    f ∈ vanishingSections A a s w ↔ f ∈ sections A.tower (A.t ^ w) ∧ f / s ^ w ∈ vanishing a := by
  rw [div_eq_mul_inv]
  rfl

theorem sub_mem_pointIdeal (hs : a.InChart A.t s) (hg : g ∈ chart A.tower A.t s) :
    g - algebraMap Qbar F (a g) ∈ pointIdeal A a s :=
  have h := sub_mem hg (Subalgebra.algebraMap_mem _ (a g))
  ⟨h, hs.chart_le h, by rw [value_sub_algebraMap (hs.chart_le hg), sub_self]⟩

theorem fibreEquations_le (hs : a.InChart A.t s) : fibreEquations A.t s a ≤ pointIdeal A a s := by
  have ht := A.isLinearSystem.mono A.le_tower
  rw [fibreEquations, divBy_span (ht.ne_zero hs.1), span_le]
  rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
  simpa [sub_div, Algebra.smul_def, ht.ne_zero hs.1] using sub_mem_pointIdeal hs (div_mem_chart ht hs.1 hs')

theorem div_mem_kernelForms (hs : a.InChart A.t s) (hf : f ∈ A.fibreKernel C (e * A.t ^ j) a s) :
    f / s ^ j ∈ kernelForms A C e a s := by
  rw [div_eq_mul_inv, ← mem_divBy]
  refine span_le.2 ?_ hf
  rintro _ ⟨b, hb, hab, ω, k, hω, rfl⟩
  rw [mul_assoc, ← pow_add] at hω
  rw [SetLike.mem_coe, mem_divBy, show b * ω * (s ^ j)⁻¹ = b * (ω * s ^ k / s ^ (j + k)) by
    field [A.isLinearSystem.ne_zero hs.1]]
  exact mul_mem_mul ⟨hb, hs.chart_le hb, hab⟩ (div_mem_chartForms (A.isLinearSystem.mono le_top) hs.1 ⟨hω, trivial⟩)

theorem eventually_mem_mul (hS : Skoda F) (hU : Siegel.Uniqueness p (Fin A.genus)) (h : SkodaOn C ⊤ A.t) :
    ∀ᶠ w in atTop, ∀ e, IsFree ⊤ A.t e → ∀ j ≥ d + 2 + d, ∀ (a : Point F) s, a.InChart A.t s →
      ∀ f ∈ C.topForms (e * A.t ^ (j + w)), f / s ^ (j + w) ∈ kernelForms A C e a s →
        f ∈ vanishingSections A a s w * C.topForms (e * A.t ^ j) := by
  filter_upwards [eventually_chart_le_sup A hS hU, eventually_gt_atTop 0] with w hw hpos e he j hj a s hs f hf hf'
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 hpos
  have ht := A.isLinearSystem.mono A.le_tower
  have hs₀ := ht.ne_zero hs.1
  have hl : span Qbar (linearEquations A.t s a) * span Qbar (A.t ^ w) ≤ vanishingSections A a s (w + 1) := by
    refine mul_le.2 fun l hl τ hτ => ?_
    replace hτ := span_le.2 (subset_sections (ht.pow w).subset) hτ
    rw [mem_vanishingSections, mul_comm l, pow_succ, pow_succ, mul_div_mul_comm]
    exact ⟨mul_mem_sections hτ (span_le.2 (linearEquations_subset ht hs.1) hl),
      mul_mem_vanishing ((hs.pow w).div_mem hτ) (fibreEquations_le hs ((div_mem_divBy hs₀).2 hl)).2⟩
  rw [← forms_top]
  refine h.mem_mul_forms he hs.1 hj (inf_le_left.trans (sections_mono le_top le_rfl)) hl ⟨hf, trivial⟩
    (mul_le.2 (fun g hg ω hω => ?_) hf')
  obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := mem_sup.1 (hw s hs.1 a hg.1)
  have hg₂ : g₂ ∈ vanishing a := mul_le.2 (fun l hl b hb =>
    mul_comm b l ▸ mul_mem_vanishing (hs.chart_le hb) (fibreEquations_le hs hl).2) h₂
  rw [add_mul]
  refine add_mem (mul_mem_mul (mem_divBy.2 (mem_vanishingSections.2 ⟨h₁, ?_⟩)) hω) ?_
  · simpa [hs₀] using (Submodule.add_mem_iff_left _ hg₂).1 hg.2
  · have := mul_mem_mul h₂ hω
    rw [mul_assoc] at this
    refine mul_le_mul' (fun l hl' => ?_)
      (mul_le.2 fun b hb _ => mul_mem_chartForms h.isLinearSystem hs.1 (chart_mono le_top hb)) this
    rw [mem_divBy, pow_succ', ← mul_assoc]
    exact hl (mul_mem_mul hl' (subset_span (hs.pow w).1))

end periodMap

variable {T : Tower p F}

theorem skodaOn_top (T : Tower p F) (hS : Skoda F) (C : Coordinates F d) : SkodaOn C ⊤ T.t :=
  skodaOn_tower hS (fun _ => trivial) fun S hS _ => by
    obtain ⟨A, hA, -, hW, -⟩ := T.exists_periodMap (IntermediateField.fg_adjoin_of_finite hS)
    exact ⟨A.X, le_top, hW, IntermediateField.adjoin_le_iff.1 hA⟩

theorem sameCentre_sup (hz : z ∈ T.interior) (hZ : T.X ≤ Z) (hK : T.X ≤ K) (h : Point.SameCentre Z T.t z z')
    (h' : Point.SameCentre K T.t z z') : Point.SameCentre (Z ⊔ K) T.t z z' := by
  have ht := T.isLinearSystem.mono le_top
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  have key : ∀ K, T.X ≤ K → Point.SameCentre K T.t z z' → ∃ σ : F ≃ₐ[T.X] F, (∀ f ∈ K, σ f = f) ∧
      ∀ f ∈ chart ⊤ T.t s, z (σ f) = z' f := fun K hK h => by
    have := isGalois_of_le hK
    have htK := T.isLinearSystem.mono hK
    obtain ⟨σ, hσ⟩ := h.exists_map htK
    refine ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv.symm) fun f => σ.symm.commutes ⟨f, hK f.2⟩,
      fun f hf => σ.symm.commutes ⟨f, hf⟩, fun f hf => ?_⟩
    rw [(((h.inChart htK hs).sameCentre_iff ht).1 hσ.symm).2 f hf, Point.value_map, constants_algEquiv]
    rfl
  obtain ⟨σ, hσZ, hσ⟩ := key Z hZ h
  obtain ⟨τ, hτK, hτ⟩ := key K hK h'
  have hfix : ∀ σ : F ≃ₐ[T.X] F, ∀ s ∈ T.t, σ.toRingEquiv s = s :=
    fun σ s hs => σ.commutes ⟨s, T.isLinearSystem.subset hs⟩
  obtain rfl : σ = τ := mul_inv_eq_one.1 <| T.free z hz _ <|
    (Point.isFixedBy_iff ht (hfix (σ * τ⁻¹)) (by simp)).2 ⟨s, (Point.inChart_map (hfix _)).2 hs, hs, fun f hf => by
      have hf' : σ.symm f ∈ chart ⊤ T.t s := map_mem_chart ht.finite (hfix σ.symm) hs.1 hf trivial
      rw [Point.value_map, constants_algEquiv]
      exact (hτ _ hf').trans (by rw [← hσ _ hf', σ.apply_symm_apply])⟩
  have : σ.restrictScalars Qbar ∈ (Z ⊔ K).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨fun f => hσZ f f.2, fun f => hτK f f.2⟩
  exact ⟨s, hs, h.inChart (T.isLinearSystem.mono hZ) hs, fun f hf => by
    rw [← hσ f (chart_mono le_top hf), show σ f = f from this ⟨f, hf.1⟩]⟩

theorem exists_finset_over (ha : a ∈ T.interior) (hZ : Z.FG) (hXZ : T.X ≤ Z) : ∃ S : Finset (Point F),
    (∀ x ∈ S, Point.SameCentre T.tower T.t a x) ∧
      ∀ z, Point.SameCentre T.tower T.t a z → ∃ x ∈ S, Point.SameCentre (Z ⊔ T.tower) T.t z x := by
  classical
  obtain ⟨S, hS⟩ := Point.exists_finset_fibre T.isLinearSystem hZ a
  choose! x hx hxZ using fun y (h : ∃ z, Point.SameCentre T.tower T.t a z ∧ Point.SameCentre Z T.t z y) => h
  refine ⟨(S.image x).filter (Point.SameCentre T.tower T.t a), fun _ h => (Finset.mem_filter.1 h).2, fun z hz => ?_⟩
  obtain ⟨y, hy, hzy⟩ := hS z (hz.mono T.le_tower)
  exact ⟨x y, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem x hy, hx y ⟨z, hz, hzy⟩⟩,
    sameCentre_sup (T.mem_interior ha (hz.mono T.le_tower)) hXZ T.le_tower
      (hzy.trans (T.isLinearSystem.mono hXZ) (hxZ y ⟨z, hz, hzy⟩).symm)
      (hz.symm.trans (T.isLinearSystem.mono T.le_tower) (hx y ⟨z, hz, hzy⟩))⟩

structure IsFrame (T : Tower p F) (C : Coordinates F d) (e : Set F) (a : Point F) (s φ : F) : Prop where
  ne_zero : φ ≠ 0
  mem : φ ∈ T.X
  mem_poleForms : φ ∈ poleForms C T.X T.t e s (d + 1)
  div_mem : ∀ z, Point.SameCentre T.tower T.t a z → ∀ f ∈ chartForms C ⊤ T.t e s, f / φ ∈ z.stalk ⊤ T.t
  mem_kernelForms : ∀ f ∈ chartForms C ⊤ T.t e s, (∀ z, Point.SameCentre T.tower T.t a z → z (f / φ) = 0) →
    f ∈ kernelForms T.toPeriodMap C e a s

theorem IsFrame.value_eq (h : IsFrame T C e a s φ) (hK : T.X ≤ K) (hf : f ∈ chartForms C ⊤ T.t e s) (hfK : f ∈ K)
    (hz : Point.SameCentre T.tower T.t a z) (hz' : Point.SameCentre K T.t z z') : z (f / φ) = z' (f / φ) :=
  have ht := T.isLinearSystem.mono hK
  hz'.value_eq ht (Point.mem_stalk_of_mem ht (h.div_mem z hz f hf) (K.div_mem hfK (hK h.mem)))

variable (hx : ∀ i, C.x i ∈ T.X) (he : IsFree T.X T.t e) (ha : a ∈ T.interior) (hs : a.InChart T.t s)
include hx he ha hs

theorem exists_isFrame : ∃ φ, IsFrame T C e a s φ := by
  have ht := T.isLinearSystem
  have ht' := ht.mono le_top
  obtain ⟨ε, hε, hεe⟩ := he.2 a
  obtain ⟨C', hC', hCt⟩ := T.exists_isEtaleAt C hs
  have hne := mul_ne_zero (he.1.ne_zero hε) (C.jacobian_ne_zero C')
  have het : ∀ z, Point.SameCentre T.X T.t a z → C'.IsEtaleAt ⊤ T.t z := fun z hz =>
    (T.isUnramified_top (T.mem_interior ha hz)).isEtaleAt ht le_top
      ⟨hz.stalk_eq ht ▸ hC'.x_mem, hz.stalk_eq ht ▸ hC'.D_mem⟩
  have hmem : ε * C.jacobian C'.x ∈ poleForms C T.X T.t e s (d + 1) := by
    rw [mem_poleForms, mul_comm e, mul_right_comm, mul_assoc]
    exact mul_mem_forms (subset_sections he.1.subset hε) (wronskian_mem_forms ht hx hs.1 hCt)
  have hdiv : ∀ z, Point.SameCentre T.tower T.t a z → ∀ f ∈ chartForms C ⊤ T.t e s,
      f / (ε * C.jacobian C'.x) ∈ z.stalk ⊤ T.t := fun z hz f hf => by
    replace hz := hz.mono T.le_tower
    obtain ⟨j, hj⟩ := (mem_chartForms ht' hs.1).1 hf
    have hzε : z.InChart e ε := ⟨hε, fun _ h => (Point.sameCentre_iff_stalk_subset ht).1 hz (hεe _ h)⟩
    rw [← mul_div_mul_right _ _ (pow_ne_zero j (ht.ne_zero hs.1)), mul_right_comm]
    exact div_frame_mem_stalk ht' (fun _ => trivial) ((he.mul ht (ht.isFree.pow ht j)).mono le_top) (het z hz)
      (hzε.mul ((hz.inChart ht hs).pow j)) hj
  refine ⟨_, hne, mul_mem (he.1.subset hε) (C.jacobian_mem hx fun i => Point.mem_of_mem_stalk (hC'.x_mem i)),
    hmem, hdiv, fun f hf h => ?_⟩
  refine mem_mul_chartForms ht' hs.1 (fun _ hg => chart_mono le_top hg.1) (fibreEquations_le hs) hf fun z hzs hzU => ?_
  have hz : Point.SameCentre T.tower T.t a z := ⟨s, hs, hzs, fun g hg => by
    rw [eq_comm, ← sub_eq_zero, ← value_sub_algebraMap (hzs.chart_le hg)]
    exact hzU _ (sub_mem_pointIdeal hs hg)⟩
  exact ⟨⟨C', het z (hz.mono T.le_tower), hCt⟩, _, chartForms_mono le_top (poleForms_le _ hmem), _,
    hdiv z hz f hf, h z hz, (div_mul_cancel₀ _ hne).symm⟩

theorem mem_poleForms_sup (h : SkodaOn C Z T.t) (hZ : Z.FG) (hXZ : T.X ≤ Z) (hj : d + 2 ≤ j)
    (hf : f ∈ chartForms C ⊤ T.t e s) (hfZ : f ∈ Z ⊔ T.tower) :
    f ∈ poleForms C Z T.t e s j ⊔ kernelForms T.toPeriodMap C e a s := by
  have ht := T.isLinearSystem.mono T.le_tower
  obtain ⟨φ, hφ⟩ := exists_isFrame hx he ha hs
  obtain ⟨S, hS, hS'⟩ := exists_finset_over ha hZ hXZ
  have hval := fun z z' => hφ.value_eq (z := z) (z' := z') (hXZ.trans le_sup_left) hf hfZ
  obtain ⟨g, hg, hgS⟩ := Point.exists_interpolation (K := Z) S (fun z hz => (hS z hz).inChart ht hs)
    (fun z => z (f / φ)) fun z hz z' hz' hzz' => hval z z' (hS z hz) (sameCentre_sup
      (T.mem_interior ha ((hS z hz).mono T.le_tower)) hXZ T.le_tower hzz' ((hS z hz).symm.trans ht (hS z' hz')))
  have hgφ := mul_mem_chartForms h.isLinearSystem hs.1 hg (chartForms_mono hXZ (poleForms_le _ hφ.mem_poleForms))
  rw [← sub_add_cancel f (g * φ)]
  refine add_mem (mem_sup_right (hφ.mem_kernelForms _ (sub_mem hf (chartForms_mono le_top hgφ)) fun z hz => ?_))
    (sup_le_sup_left (mul_le_mul' (fibreEquations_le hs) (chartForms_mono le_top)) _
      (h.chartForms_le_sup (he.mono hXZ) hs.1 a hj hgφ))
  obtain ⟨x, hxS, hzx⟩ := hS' z hz
  have hzs := hz.inChart ht hs
  rw [sub_div, mul_div_cancel_right₀ _ hφ.ne_zero,
    z.value_sub (Point.mem_ring_of_mem_stalk (hφ.div_mem z hz f hf)) (hzs.chart_le hg), hval z x hz hzx,
    (hzx.mono le_sup_left).value_eq h.isLinearSystem (hzs.mem_stalk hg), hgS x hxS, sub_self]

theorem exists_finite_evaluations (hZ : Z.FG) (hXZ : T.X ≤ Z) (hj : d + 1 ≤ j) : ∃ P : Set (Point F × F), P.Finite ∧
    (∀ x ∈ P, x.1 ∈ T.interior ∧ x.1.IsGenerator (C.topForms (e * T.t ^ j)) x.2) ∧
    ∀ f ∈ forms C (Z ⊔ T.tower) (e * T.t ^ j), (∀ x ∈ P, x.1 (f / x.2) = 0) →
      f / s ^ j ∈ kernelForms T.toPeriodMap C e a s := by
  have ht := T.isLinearSystem
  obtain ⟨φ, hφ⟩ := exists_isFrame hx he ha hs
  obtain ⟨S, hS, hS'⟩ := exists_finset_over ha hZ hXZ
  have hreg : ∀ f ∈ C.topForms (e * T.t ^ j), f / s ^ j ∈ chartForms C ⊤ T.t e s :=
    fun f hf => div_mem_chartForms (ht.mono le_top) hs.1 ⟨hf, trivial⟩
  refine ⟨(·, φ * s ^ j) '' S, S.finite_toSet.image _, ?_,
    fun f hf h => hφ.mem_kernelForms _ (hreg f hf.1) fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨T.mem_interior ha ((hS z hz).mono T.le_tower), (poleForms_mono ht hs.1 hj hφ.mem_poleForms).1,
      mul_ne_zero hφ.ne_zero (pow_ne_zero j (ht.ne_zero hs.1)), fun f hf => ?_⟩
    simpa only [div_mul_eq_div_div_swap] using Point.mem_ring_of_mem_stalk (hφ.div_mem z (hS z hz) _ (hreg f hf))
  · obtain ⟨x, hxS, hzx⟩ := hS' z hz
    have hle : T.X ≤ Z ⊔ T.tower := hXZ.trans le_sup_left
    rw [hφ.value_eq hle (hreg f hf.1) (div_mem hf.2 (pow_mem (hle (ht.subset hs.1)) j)) hz hzx,
      ← div_mul_eq_div_div_swap]
    exact h _ ⟨x, hxS, rfl⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Division
