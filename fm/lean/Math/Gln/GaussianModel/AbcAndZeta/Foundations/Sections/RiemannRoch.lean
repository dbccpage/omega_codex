import Gln.ForMathlib.CatZeroCone.Gradient
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.LocalDegree

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone EuclideanCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

open Subbundle BundleFiltration

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {ι : Type} [Fintype ι]

namespace ParabolicStructure

variable (D : ParabolicStructure M ι)

noncomputable def degree (ξ : BundleFiltration M) : ℝ :=
  ∑ v, ξ.localDegree (D.markedPoint v) (D.weightedFlag v) - ξ.degree

variable {ξ : BundleFiltration M} {x : Subbundle M}

theorem degree_smul (t : ℝ≥0) : D.degree (t • ξ) = t * D.degree ξ := by
  simp [degree, localDegree, BusemannPairing.smul_left, ξ.degree_smul, ← Finset.mul_sum, mul_sub]

theorem degree_indicator : D.degree (indicator x) =
    ∑ v, localDegree (D.markedPoint v) (D.weightedFlag v) (indicator x) - x.quotientDegree := by
  simp [degree, BundleFiltration.degree, lovasz_indicator]

theorem degree_eq_lovasz (finite : ξ.IsFinite) :
    D.degree ξ = lovasz (D.degree <| indicator ·) ξ := by
  obtain ⟨S, c, eq_sum⟩ := finite.exists_lovasz_eq_sum
  rw [degree, BundleFiltration.degree]
  simp [degree_indicator, localDegree_eq_lovasz _ _ finite, eq_sum, sub_mul, Finset.sum_mul,
    Finset.sum_comm (s := S)]

variable (x) in
theorem eventually_isSaturatedAt_inf :
    ∀ᶠ s in cofinite, IsSaturatedAt (x.sections ⊓ D.sections) s :=
  D.eventually_isSaturatedAt_sections.mono fun s => (x.isSaturatedAt_sections s).inf

section FiniteDegree

variable (hx : x ∈ finiteDegree M)
include hx

theorem tendsto_sub_dim_inf_sections :
    Tendsto (fun e : ℕ => e * val x - dim (x.sections e ⊓ D.sections e)) atTop
      (𝓝 (D.totalJumpBound * val x - D.degree (indicator x))) := by
  classical
  let S (v) := parabolicSectionsAt (D.markedPoint v) (D.weightedFlag v) (D.jumpBound v)
  let cost (v) :=
    D.jumpBound v * val x - localDegree (D.markedPoint v) (D.weightedFlag v) (indicator x)
  suffices ∀ T : Finset ι, Tendsto (fun e : ℕ => e * val x - dim ((x.sections ⊓ T.inf S) e)) atTop
      (𝓝 (x.quotientDegree + ∑ v ∈ T, cost v)) by
    have total : x.quotientDegree + ∑ v, cost v =
        D.totalJumpBound * val x - D.degree (indicator x) := by
      simp [cost, degree_indicator, totalJumpBound, Finset.sum_mul]
      ring
    simpa [Finset.inf_univ_eq_iInf, total] using! this .univ
  intro T
  induction T using Finset.induction with
  | empty => simpa using! tendsto_sectionDeficit hx
  | insert w T new ih =>
    set c := x.sections ⊓ T.inf S
    have saturated {t} (off : ∀ v ∈ T, D.markedPoint v ≠ t) : IsSaturatedAt c t :=
      (x.isSaturatedAt_sections t).inf <| T.inf_induction (p := (IsSaturatedAt · t))
        (fun _ => Sub.comap_top _) (fun _ h _ => h.inf)
        fun v hv => isSaturatedAt_parabolicSectionsAt (off v hv)
    have here := saturated fun v hv => D.markedPoint.injective.ne (ne_of_mem_of_not_mem hv new)
    have generic : ∀ᶠ t in cofinite, IsSaturatedAt c t :=
      (Set.finite_range D.markedPoint).eventually_cofinite_notMem.mono fun _ off =>
        saturated fun v _ eq => off ⟨v, eq⟩
    rw [Finset.inf_insert, inf_comm (S w), ← inf_assoc, Finset.sum_insert new, add_comm (cost w),
      ← add_assoc]
    exact tendsto_sub_dim_inf_parabolicSectionsAt (D.hasIntegerJumps w) inf_le_left ih here generic

theorem tendsto_inner_indicator_sub_degree :
    letI gap (e) := val (x ⊓ span (D.sections e)) - val (span (x.sections e ⊓ D.sections e))
    Tendsto (∑ j ∈ .range ·, gap (j + 1)) atTop
      (𝓝 (⟪indicator x, D.harderNarasimhanFiltration⟫ - D.degree (indicator x))) := by
  set h := D.harderNarasimhanFiltration
  set ρ := D.totalJumpBound
  let u (j : ℕ) := span ((x.sections ⊓ D.sections) (j + 1))
  let y (j : ℕ) := h.step (ρ - j)
  have spans : Tendsto (∑ j ∈ .range ·, (val x - val (u j))) atTop
      (𝓝 (ρ * val x - D.degree (indicator x))) := by
    simpa [-Pi.inf_apply, u, ← dim_eq_sum_val_span (D.eventually_isSaturatedAt_inf x)] using!
      D.tendsto_sub_dim_inf_sections hx
  have meets : Tendsto (∑ j ∈ .range ·, (val x - val (x ⊓ y j))) atTop
      (𝓝 (ρ * val x - ⟪indicator x, h⟫)) := by
    have integral : h.HasIntegerJumps ρ := D.hasIntegerJumps_harderNarasimhanFiltration
    have top (j) (le : j ≥ 2 * ρ) : val x - val (x ⊓ y j) = 0 := by
      simp [y, integral.isBounded.top (ρ - j) (by rify at le; linarith)]
    refine tendsto_atTop_of_eventually_const fun e le =>
      (Finset.eventually_constant_sum top le).trans ?_
    simp [y, inner_indicator_eq_lovasz_val_inf, integral.lovasz_eq_sum,
      CompleteMetricLattice.val_bot]
    ring
  have step (j) : y j = span (D.sections (j + 1)) := D.step_harderNarasimhanFiltration j
  simpa [u, step] using spans.sub meets

theorem degree_indicator_le_inner :
    D.degree (indicator x) ≤ ⟪indicator x, D.harderNarasimhanFiltration⟫ := by
  have span_le (e) : span (x.sections e ⊓ D.sections e) ≤ x ⊓ span (D.sections e) :=
    le_inf ((gc_span_sections _).l_le inf_le_left) (span_mono inf_le_right)
  exact sub_nonneg.1 <| ge_of_tendsto' (D.tendsto_inner_indicator_sub_degree hx) fun _ =>
    Finset.sum_nonneg fun _ _ => sub_nonneg.2 (val_mono (span_le _))

end FiniteDegree

theorem degree_indicator_span_sections (n : ℕ) :
    D.degree (indicator (span (D.sections n))) =
      ⟪indicator (span (D.sections n)), D.harderNarasimhanFiltration⟫ := by
  set x := span (D.sections n)
  have le_span (e) := calc x ⊓ span (D.sections e)
    _ = span (D.sections (min n e)) := D.monotone_span_sections.map_inf .. |>.symm
    _ ≤ span ((x.sections ⊓ D.sections) (min n e)) := span_mono <| le_inf
        ((gc_span_sections _).le_u (D.monotone_span_sections (min_le_left ..))) le_rfl
    _ ≤ span (x.sections e ⊓ D.sections e) :=
        monotone_span (D.eventually_isSaturatedAt_inf x) (min_le_right ..)
  refine (D.degree_indicator_le_inner span_mem).antisymm (sub_nonpos.1 ?_)
  exact le_of_tendsto' (D.tendsto_inner_indicator_sub_degree span_mem) fun _ =>
    Finset.sum_nonpos fun _ _ => sub_nonpos.2 (val_mono (le_span _))

theorem isGradientOn_harderNarasimhanFiltration :
    IsGradientOn {ξ | ξ.HasFiniteDegreeSteps} D.degree D.harderNarasimhanFiltration := by
  set h := D.harderNarasimhanFiltration
  have integral := D.hasIntegerJumps_harderNarasimhanFiltration
  have step (a) : D.degree (indicator (h.step a)) = ⟪indicator (h.step a), h⟫ :=
    D.degree_indicator_span_sections _
  have bot : D.degree (indicator ⊥) = ⟪indicator ⊥, h⟫ :=
    integral.isBounded.bot _ (lt_add_one _) ▸ step _
  have top : D.degree (indicator ⊤) = ⟪indicator ⊤, h⟫ := integral.isBounded.top _ le_rfl ▸ step _
  refine ⟨⟨integral.isFinite, fun _ => span_mem⟩, fun ξ hξ => ?bound, ?attained⟩
  case bound =>
    rw [D.degree_eq_lovasz hξ.isFinite, inner_comm, inner_eq_lovasz]
    exact hξ.isFinite.lovasz_mono bot top fun a => D.degree_indicator_le_inner (hξ.stepsIn a)
  case attained =>
    rw [D.degree_eq_lovasz integral.isFinite, ← inner_self, inner_eq_lovasz]
    exact integral.isFinite.lovasz_mono bot.symm top.symm fun a => (step a).ge

theorem harderNarasimhanAt_withBounds {c : ι → ℕ} (le : ∀ v, D.jumpBound v ≤ c v) (s) :
    (D.withBounds le).harderNarasimhanAt s = D.harderNarasimhanAt s :=
  congrArg _ (D.isGradientOn_harderNarasimhanFiltration.unique
    (D.withBounds le).isGradientOn_harderNarasimhanFiltration)

theorem norm_harderNarasimhanFiltration_le :
    ‖D.harderNarasimhanFiltration‖ ≤ ∑ v, ‖D.weightedFlag v‖ := by
  have sq_le : ‖D.harderNarasimhanFiltration‖ ^ 2 ≤ (∑ v,
    ‖D.weightedFlag v‖) * ‖D.harderNarasimhanFiltration‖ := by
    grw [D.isGradientOn_harderNarasimhanFiltration.norm_sq_le, degree, ← degree_nonneg, sub_zero,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    grw [localDegree, le_of_abs_le (BusemannPairing.abs_pair_le ..),
      RealFiltration.norm_map, one_mul]
  have nonneg : 0 ≤ ∑ v, ‖D.weightedFlag v‖ :=
    Finset.sum_nonneg fun _ _ => EuclideanCone.norm_nonneg _
  nlinarith

end ParabolicStructure

end ParabolicBundle
