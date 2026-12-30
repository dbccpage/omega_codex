import Gln.AnabelianGeometry.TeichmullerForms.Theta.Span.Cover
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Periods
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Span
open Filter Topology Transfer Set ComplexConjugate Hecke.Periods
open Hecke (ComplexPoint ThetaInputs)
open scoped Pointwise InnerProductSpace

theorem norm_minor_sq_le_area {S : Type} [Fintype S] (w v : EuclideanSpace ℂ S) (i j : S) :
    ‖w i * v j - w j * v i‖ ^ 2 ≤ area w v := by
  have e : ∑ q : S × S, ‖w q.1 * v q.2 - w q.2 * v q.1‖ ^ 2 = area w v + area v w := by
    apply Complex.ofReal_injective
    simp only [area, mul_pow, EuclideanSpace.norm_sq_eq]
    push_cast
    simp only [← Complex.mul_conj', PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul, map_sub, Complex.conj_conj,
      Finset.sum_mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    congr! 2; ring
  rw [show area v w = area w v by rw [area, area, norm_inner_symm, mul_comm]] at e
  rcases eq_or_ne i j with rfl | h
  · have : 0 ≤ area w v + area w v := by rw [← e]; positivity
    simpa using this
  have := Finset.add_le_sum (f := fun q : S × S => ‖w q.1 * v q.2 - w q.2 * v q.1‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (i, j)) (Finset.mem_univ (j, i)) (by simp [h])
  rw [e, norm_sub_rev (w j * v i)] at this
  linarith

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ} {A : PeriodMap p F}
  {K : IntermediateField Qbar F} {s f g : F} {k l : ℕ}

theorem div_mem_chart_top (hf : f ∈ sections K (A.t ^ k)) (hs : s ∈ A.t) : f / s ^ k ∈ chart ⊤ A.t s :=
  (mem_sections_pow (isLinearSystem_top A)).1 (mem_sections_of_le hf trivial) s hs

theorem map_div_pow (σ : F ≃ₐ[A.X] F) (hs : s ∈ A.t) : σ (f / s ^ k) = σ f / s ^ k := by
  rw [map_div₀, map_pow, show σ s = s from σ.commutes ⟨s, A.isLinearSystem.subset hs⟩]

theorem map_mem_sections (σ : F ≃ₐ[A.X] F) (hf : f ∈ sections K (A.t ^ k)) : σ f ∈ sections ⊤ (A.t ^ k) :=
  (mem_sections_pow (isLinearSystem_top A)).2 fun _ hs =>
    map_div_pow σ hs ▸ (ComplexPoint.map_mem_chart_iff A.isLinearSystem σ hs).2 (div_mem_chart_top hf hs)

variable (ι A) in
structure Frame where
  point : ComplexPoint ι ⊤ A.t
  unit : F
  inChart : point.InChart unit
  le_two : ∀ s ∈ A.t, ‖point (s / unit)‖ ≤ 2

namespace Frame
variable (x : Frame ι A)

def value (k : ℕ) (f : F) : ℂ := x.point (f / x.unit ^ k)

def base : ComplexPoint ι A.X A.t := (ComplexPoint.exists_projection A.isLinearSystem le_top).choose x.point

theorem liesOver : x.point.LiesOver x.base := (ComplexPoint.exists_projection A.isLinearSystem le_top).choose_spec _

theorem unit_ne_zero : x.unit ≠ 0 := A.isLinearSystem.ne_zero x.inChart.1

theorem div_mem (hf : f ∈ sections K (A.t ^ k)) : f / x.unit ^ k ∈ x.point.ring :=
  x.inChart.2 (div_mem_chart_top hf x.inChart.1)

theorem value_mul (hf : f ∈ sections K (A.t ^ k)) (hg : g ∈ sections K (A.t ^ l)) :
    x.value (k + l) (f * g) = x.value k f * x.value l g := by
  rw [value, pow_add, mul_div_mul_comm]; exact x.point.value_mul _ (x.div_mem hf) _ (x.div_mem hg)

theorem value_mul_unit_pow : x.value k (f * x.unit ^ k) = x.point f := by simp [value, x.unit_ne_zero]

theorem value_mul_pow (hs : s ∈ A.t) (hf : f ∈ x.point.ring) :
    x.value k (f * s ^ k) = x.point (s / x.unit) ^ k * x.point f := by
  have := x.inChart.div_mem (isLinearSystem_top A) hs
  rw [value, mul_div_assoc, ← div_pow, x.point.value_mul _ hf _ (pow_mem this k), x.point.value_pow this, mul_comm]

def conjugate (σ : F ≃ₐ[A.X] F) : Frame ι A where
  point := x.point.conj A.isLinearSystem σ
  unit := x.unit
  inChart := x.inChart.conj _ σ
  le_two s hs := le_of_eq_of_le (congrArg (‖x.point ·‖)
    (σ.commutes ⟨_, _root_.div_mem (A.isLinearSystem.subset hs) (A.isLinearSystem.subset x.inChart.1)⟩)) (x.le_two s hs)

theorem value_conjugate (σ : F ≃ₐ[A.X] F) : (x.conjugate σ).value k f = x.value k (σ f) :=
  congrArg x.point (map_div_pow σ x.inChart.1)

theorem exists_transition (y : Frame ι A) (h : x.base = y.base) : ∃ (κ : ℂ) (σ : F ≃ₐ[A.X] F),
    ∀ k, ∀ f ∈ sections ⊤ (A.t ^ k), x.value k f = κ ^ k * y.value k (σ f) := by
  obtain ⟨σ, e⟩ := y.liesOver.exists_conj A.isLinearSystem (h ▸ x.liesOver)
  refine ⟨x.point (y.unit / x.unit), σ, fun k f hf => ?_⟩
  have := x.value_mul_pow (k := k) (f := f / y.unit ^ k) y.inChart.1 (e ▸ (y.conjugate σ).div_mem hf)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ y.unit_ne_zero)] at this
  rw [this, ← value_conjugate, e]; rfl

variable (ι)

theorem isCompact_range {α : Type} {f : α → F} (hf : ∀ a, f a ∈ sections K (A.t ^ k)) :
    IsCompact (range fun (x : Frame ι A) a => x.value k (f a)) := by
  have ht := isLinearSystem_top A
  have := ComplexPoint.compactSpace (ι := ι) ht
  have closed (s) (hs : s ∈ A.t) :
      IsClosed {x : ComplexPoint ι ⊤ A.t | x.InChart s ∧ ∀ s' ∈ A.t, ‖x (s' / s)‖ ≤ 2} := by
    refine isClosed_iff_frequently.2 fun x hx => ?_
    obtain ⟨s₀, h₀⟩ := x.exists_inChart
    have h₁ : ‖x (s / s₀)‖ * 2 ∈ Ici 1 := isClosed_Ici.mem_of_frequently_of_tendsto
      (f := fun y : ComplexPoint ι ⊤ A.t => ‖y (s / s₀)‖ * 2) ((hx.and_eventually (h₀.eventually ht)).mono fun y h => by
        grw [mem_Ici, ← h.1.2 s₀ h₀.1, ← norm_mul, ← y.value_mul _ (h.2.div_mem ht hs) _ (h.1.1.div_mem ht h₀.1)]
        simp [ht.ne_zero hs, ht.ne_zero h₀.1])
      ((ComplexPoint.continuousAt_value (h₀.div_mem ht hs)).norm.mul_const 2)
    have h₂ := (h₀.inChart_iff ht).2 ⟨hs, fun e => by norm_num [e] at h₁⟩
    exact ⟨h₂, fun s' hs' => isClosed_Iic.mem_of_frequently_of_tendsto (hx.mono fun y h => h.2 s' hs')
      (ComplexPoint.continuousAt_value (h₂.div_mem ht hs')).norm⟩
  convert ht.finite.isCompact_biUnion fun s hs => (closed s hs).isCompact.image_of_continuousOn
    (f := fun x a => x (f a / s ^ k)) (continuousOn_pi.2 fun a x hx =>
      (ComplexPoint.continuousAt_value (hx.1.2 (div_mem_chart_top (hf a) hs))).continuousWithinAt) using 1
  exact Subset.antisymm (range_subset_iff.2 fun x => mem_biUnion x.inChart.1 ⟨x.point, ⟨x.inChart, x.le_two⟩, rfl⟩)
    (iUnion₂_subset fun s _ => image_subset_iff.2 fun x hx => ⟨⟨x, s, hx.1, hx.2⟩, rfl⟩)

theorem exists_bound (hf : f ∈ sections K (A.t ^ k)) : ∃ B, ∀ x : Frame ι A, ‖x.value k f‖ ≤ B :=
  ((isCompact_range ι fun _ : Unit => hf).exists_bound_of_continuousOn (continuous_apply ()).continuousOn).imp
    fun _ h x => h _ ⟨x, rfl⟩

variable (A) in
theorem exists_of_point (z : Point F) :
    ∃ x : Frame ι A, z.InChart A.t x.unit ∧ ∀ f ∈ chart ⊤ A.t x.unit, x.point f = ι (z f) := by
  have ht := isLinearSystem_top A
  obtain ⟨s, hs, hle⟩ := ht.exists_inChart_le_one (NumberField.place ι) z
  obtain ⟨x, ⟨hx, e⟩, -⟩ := ComplexPoint.existsUnique_of_hom (ι := ι) ht hs.1
    (ι.comp (z.eval _ hs.chart_le).toRingHom) (by simp)
  exact ⟨⟨x, s, hx, fun s' hs' => (congrArg norm (e ⟨_, div_mem_chart ht hs.1 hs'⟩)).trans_le
    ((hle s' hs').trans one_le_two)⟩, hs, fun f hf => e ⟨f, hf⟩⟩

theorem mem_span_of_values {B : Set F} (hB : B ⊆ sections K (A.t ^ k)) (hf : f ∈ sections K (A.t ^ k))
    (h : (fun x : Frame ι A => x.value k f) ∈ Submodule.span ℂ ((fun b (x : Frame ι A) => x.value k b) '' B)) :
    f ∈ Submodule.span Qbar B := by
  let _ := ι.toAlgebra
  obtain ⟨P, hP⟩ := Module.Projective.exists_dual_eq_one Qbar (one_ne_zero' ℂ)
  obtain ⟨T, hT, c, e⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).1 h
  suffices f - ∑ b : T, P (c b) • b.1 = 0 from
    sub_eq_zero.1 this ▸ Submodule.sum_smul_mem _ _ fun b _ => Submodule.subset_span (hT b.2)
  by_contra hne
  obtain ⟨z, hz⟩ := Point.exists_general (A.isLinearSystem.finite.image fun s => (f - ∑ b : T, P (c b) • b.1) / s ^ k)
  obtain ⟨x, hx, ex⟩ := exists_of_point ι A z
  refine (hz _ ⟨_, hx.1, rfl⟩).2 (div_ne_zero hne (pow_ne_zero _ x.unit_ne_zero)) ?_
  have hv {b} (hb : b ∈ sections K (A.t ^ k)) (c : ℂ) : P (c * x.value k b) = P c * z (b / x.unit ^ k) := by
    rw [value, ex _ (div_mem_chart_top hb hx.1), mul_comm, mul_comm (P c)]; exact P.map_smul _ c
  have hr (b : T) (_ : b ∈ Finset.univ) := z.smul_mem (P (c b)) ((hx.pow k).div_mem (hB (hT b.2)))
  have := hv hf 1
  simp only [one_mul, hP, ← congrFun e x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    fun b : T => hv (hB (hT b.2))] at this
  simp only [sub_div, Finset.sum_div, smul_div_assoc]
  rw [z.value_sub ((hx.pow k).div_mem hf) (sum_mem hr), z.value_sum _ hr]
  simp only [z.value_smul, this, sub_self]

end Frame

def IsSheet (c : Patch (Frame.base (ι := ι) (A := A))) : Prop :=
  ∀ k, ∀ f ∈ sections A.tower (A.t ^ k), AnalyticOnNhd ℂ (fun z => (c.lift z).value k f) c.chart.target

theorem exists_sheet (H : ThetaInputs p) (x : ComplexPoint ι A.X A.t) :
    ∃ c : Patch (Frame.base (ι := ι) (A := A)), x ∈ c.chart.source ∧ IsSheet c ∧ ∃ s, ∃ a : Fin c.dim → F,
      (∀ i, a i * s ∈ A.t) ∧ ∀ z ∈ c.chart.target, (c.lift z).unit = s ∧ ∀ i, (c.lift z).point (a i) = z i := by
  have ht := A.isLinearSystem
  obtain ⟨s, hs, hx, hle⟩ := x.exists_inChart_le_one ht
  have := A.smooth s hs
  obtain ⟨m, a, Φ, ha, hΦ, hinv⟩ := hx.exists_coordinates ht
    (ht.finite.preimage ((mul_left_injective₀ (ht.ne_zero hs)).comp Subtype.val_injective).injOn) (A.unramified s hs)
  obtain ⟨x', hx'⟩ := x.exists_liesOver ht le_top
  obtain ⟨τ, u, hτ⟩ := exists_isPeriod x'
  obtain ⟨ℓ, T, hℓ, -⟩ := hτ.exists_isMarkedLift H hx'
  have hc := hΦ.isAnalyticAt.self_of_nhds.continuousAt.tendsto
  rw [hΦ.left_inv.self_of_nhds] at hc
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 <| hinv.and <| hΦ.isAnalyticAt.and <| hc.eventually <|
    hℓ.eventually.and <| (hx.eventually ht).and <| hΦ.left_inv.eventually_nhds.and <|
      ht.finite.eventually_all.2 fun s' hs' => (ComplexPoint.continuousAt_value
        (hx.div_mem ht hs')).norm.tendsto.eventually_le_const ((hle s' hs').trans_lt one_lt_two)
  choose h₁ h₂ h₃ h₄ h₅ h₆ using hU
  have hover (z hz) := (h₃ z hz).self_of_nhds.2.1
  have hlift (z) (hz : z ∈ U) : ∃ y : Frame ι A, y.point = ℓ (Φ z) ∧ y.unit = s :=
    ⟨⟨_, s, ((h₃ z hz).inChart (h₄ z hz)).self_of_nhds,
      fun s' hs' => (hover z hz _ ((h₄ z hz).div_mem ht hs')).2 ▸ h₆ z hz s' hs'⟩, rfl, rfl⟩
  have := (hlift _ hxU).nonempty
  choose! lift e₁ e₂ using hlift
  have hcont (z) (hz : z ∈ U) : ContinuousAt (fun (y : ComplexPoint ι A.X A.t) i => y (a i)) (Φ z) :=
    continuousAt_pi.2 fun i => ComplexPoint.continuousAt_value ((h₄ z hz).2 (a i).2)
  have hmem (z) (hz : z ∈ U) : (fun i => Φ z (a i)) ∈ U := by rwa [funext (h₁ z hz)]
  refine ⟨⟨m,
    { toFun := fun y i => y (a i), invFun := Φ, source := Φ '' U, target := U, open_target := hUo
      map_source' := forall_mem_image.2 hmem
      map_target' := fun _ => mem_image_of_mem Φ
      left_inv' := forall_mem_image.2 fun z hz => (h₅ z hz).self_of_nhds
      right_inv' := fun z hz => funext (h₁ z hz)
      open_source := isOpen_iff_eventually.2 (forall_mem_image.2 fun z hz =>
        (((hcont z hz).eventually_mem (hUo.mem_nhds (hmem z hz))).and (h₅ z hz)).mono fun _ h => ⟨_, h⟩)
      continuousOn_toFun := continuousOn_of_forall_continuousAt (forall_mem_image.2 hcont)
      continuousOn_invFun := fun z hz => (h₂ z hz).continuousAt.continuousWithinAt },
    lift, fun z hz => (lift z).liesOver.unique ht (e₁ z hz ▸ hover z hz)⟩, ⟨_, hxU, hΦ.left_inv.self_of_nhds⟩,
    fun k f hf z hz => ?_, s, (a ·), ha, fun z hz => ⟨e₂ z hz, fun i => ?_⟩⟩
  · refine ((h₃ z hz).analyticAt_value H (h₂ z hz) (h₄ z hz) (div_mem_chart_top hf hs) fun σ hσ => ?_).congr
      ((hUo.eventually_mem hz).mono fun z hz => by simp only [Frame.value, e₁ z hz, e₂ z hz])
    rw [map_div_pow σ hs, A.mem_tower_iff_fixed.1 (mem_of_mem_sections hf) σ hσ]
  · dsimp only
    rw [e₁ z hz, (hover z hz _ ((h₄ z hz).2 (a i).2)).2, h₁ z hz]

variable (ι A) in
theorem exists_projectiveEmbedding (H : ThetaInputs p) : ∃ a > 0, ∃ (S : Finset F) (c : _),
    (S : Set F) ⊆ sections A.X (A.t ^ a) ∧ (∀ x, IsSheet (c x)) ∧
      IsProjectiveEmbedding c fun x : Frame ι A => (.toLp 2 fun f => x.value a f : EuclideanSpace ℂ S) := by
  have ht := A.isLinearSystem
  choose c hc hsheet unit coord hcoord hlift using exists_sheet (ι := ι) (A := A) H
  choose! T hT using fun s (hs : s ∈ A.t) => chart_fg ht hs A.fg
  have hfin (s) := (T s).finite_toSet.union (ht.finite.image (· / s))
  obtain ⟨a, ha, hsec⟩ := ((eventually_gt_atTop 0).and (ht.finite.eventually_all.2 fun s hs =>
    (hfin s).eventually_all.2 fun f hf => eventually_mul_pow_mem_sections (f := f) ht hs
      (hf.elim (fun h => hT s hs ▸ Algebra.subset_adjoin h) fun ⟨_, h, e⟩ => e ▸ div_mem_chart ht hs h))).exists
  obtain ⟨S, eS⟩ := (ht.finite.biUnion fun s _ => (hfin s).image (· * s ^ a)).exists_finset_coe
  have hS : (S : Set F) ⊆ sections A.X (A.t ^ a) := eS ▸ iUnion₂_subset fun s hs => image_subset_iff.2 (hsec s hs)
  have mem (x : Frame ι A) (f) (hf : f ∈ T x.unit ∨ f * x.unit ∈ A.t) : f * x.unit ^ a ∈ S :=
    eS.ge (mem_biUnion x.inChart.1 ⟨f, hf.imp_right fun h => ⟨_, h, mul_div_cancel_right₀ _ x.unit_ne_zero⟩, rfl⟩)
  have one (x : Frame ι A) := mem x 1 (.inr (by simpa using x.inChart.1))
  refine ⟨a, ha, S, c, hS, hsheet, hc, fun x => le_trans ?_ (PiLp.norm_apply_le _ ⟨_, one x⟩), ?_,
    fun x y => ⟨fun h => ?_, fun ⟨κ, h⟩ => ?_⟩, fun x => ?_, fun x z hz z' hz' => ?_⟩
  · simp only [x.value_mul_unit_pow, ComplexPoint.value_one, norm_one, le_rfl]
  · exact ((Frame.isCompact_range ι fun f : S => hS f.2).exists_bound_of_continuousOn
      (PiLp.continuous_toLp 2 _).continuousOn).imp fun _ h x => h _ ⟨x, rfl⟩
  · obtain ⟨κ, σ, e⟩ := x.exists_transition y h
    exact ⟨κ ^ a, PiLp.ext fun f => (e a f (mem_sections_of_le (hS f.2) trivial)).trans
      (congrArg (κ ^ a * y.value a ·) (σ.commutes ⟨f, mem_of_mem_sections (hS f.2)⟩))⟩
  · have e {f} (hf : f * x.unit ^ a ∈ S) (hy : f ∈ y.point.ring) :
        x.point f = κ * y.point (x.unit / y.unit) ^ a * y.point f := by
      rw [mul_assoc, ← y.value_mul_pow x.inChart.1 hy, ← x.value_mul_unit_pow (k := a)]
      exact congrArg (· ⟨_, hf⟩) h
    have e₁ := e (one x) (one_mem _)
    simp only [ComplexPoint.value_one, mul_one] at e₁
    have hx := (x.liesOver.inChart_congr ht le_top).1 x.inChart
    have hy := (y.liesOver.inChart_congr ht le_top).1
      ((y.inChart.inChart_iff (isLinearSystem_top A)).2 ⟨hx.1, fun h => by simp [h, ha.ne'] at e₁⟩)
    refine hx.eq ht hy fun f hf => ?_
    have rx := (hT _ hx.1).le.trans hx.2
    have ry := (hT _ hx.1).le.trans hy.2
    rw [← hT _ hx.1] at hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      have := y.liesOver f (ry (Algebra.subset_adjoin hf))
      rw [← (x.liesOver f (rx (Algebra.subset_adjoin hf))).2, e (mem x f (.inl hf)) this.1, ← e₁, one_mul, this.2]
    | algebraMap c => simp only [ComplexPoint.value_algebraMap]
    | add f g hf hg h₁ h₂ => rw [x.base.value_add _ (rx hf) _ (rx hg), y.base.value_add _ (ry hf) _ (ry hg), h₁, h₂]
    | mul f g hf hg h₁ h₂ => rw [x.base.value_mul _ (rx hf) _ (rx hg), y.base.value_mul _ (ry hf) _ (ry hg), h₁, h₂]
  · exact (EuclideanSpace.equiv S ℂ).symm.toContinuousLinearMap.comp_analyticOnNhd
      (.pi fun f => hsheet x a f (sections_mono A.le_tower subset_rfl (hS f.2)))
  · obtain ⟨u₁, v₁⟩ := hlift x z hz
    obtain ⟨u₂, v₂⟩ := hlift x z' hz'
    generalize (c x).lift z = y, (c x).lift z' = y' at u₁ v₁ u₂ v₂
    refine (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans (norm_minor_sq_le_area _ _ ⟨_, one y⟩ ⟨_, one y⟩))).1
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le (le_of_eq_of_le ?_
        (norm_minor_sq_le_area _ _ ⟨_, one y⟩ ⟨_, mem y (coord x i) (.inr (u₁ ▸ hcoord x i))⟩)))
    simp only [y.value_mul_unit_pow]
    simp only [u₁.trans u₂.symm, y'.value_mul_unit_pow]
    simp [v₁, v₂]

end MainClauses.AnabelianReciprocity.Forms.Theta.Span
