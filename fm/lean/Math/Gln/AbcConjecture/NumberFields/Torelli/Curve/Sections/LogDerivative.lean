import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Filter
open scoped Topology InnerProductSpace ComplexConjugate Real ContDiff

namespace SectionQuotientsAlongCurve

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W}

private lemma chartCoeff_zero_zero (S : Surf) (a : S.C → ℂ) (P : S.C) (z : ℂ) :
    S.rd 0 0 a P z = a (S.loc P z) := by
  simp [Surf.rd, Surf.pull]

omit [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
private lemma ne_zero_of_hol_ne_zero {n : ℕ} {s : W → ℂ} {w : W} (h : hol n s w ≠ 0) : s w ≠ 0 :=
  right_ne_zero_of_mul h

private lemma analyticAt_hol_comp [UptoLogSec] {n : ℕ} {s : W → ℂ} (a : Hol n s) (e : W)
    {f : ℂ → W} {z : ℂ} (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun u => hol n s (f u - e)) z :=
  AnalyticAt.comp (g := hol n s) (f := fun u => f u - e)
    (osgood isOpen_univ a.differentiableOn (f z - e) (Set.mem_univ _)) (hf.sub analyticAt_const)

private lemma eventually_hol_ne_zero [UptoLogSec] [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ}
    {s : W → ℂ} {e : W} {Z : Multiset c.C} (a : Hol n s) (hZ : c.Zeros n s e Z) (P : c.C) :
    ∀ᶠ z in 𝓝[≠] c.pt P, hol n s (c.lf P z - e) ≠ 0 := by
  rcases (analyticAt_hol_comp a e (c.an P)).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · have hP := hZ P
    rw [analyticOrderAt_eq_top.mpr h0] at hP
    exact absurd hP.symm (ENat.natCast_ne_top _)
  · exact h0

private lemma eventually_hol_ne_zero_of_not_mem [UptoLogSec] [DiscreteTopology Λ] {c : Curve Λ}
    {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (a : Hol n s) (hZ : c.Zeros n s e Z) {P : c.C}
    (hP : P ∉ Z) : ∀ᶠ z in 𝓝 (c.pt P), hol n s (c.lf P z - e) ≠ 0 := by
  have ha := analyticAt_hol_comp a e (c.an P)
  have h0 : analyticOrderAt (fun z => hol n s (c.lf P z - e)) (c.pt P) = 0 := by
    classical
    rw [hZ P]
    simp [Multiset.count_eq_zero.mpr hP]
  exact ha.continuousAt.eventually_ne (ha.analyticOrderAt_eq_zero.mp h0)

private lemma correctedLogDeriv_lift [UptoLogSec] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} (h : Level Λ n s)
    (v : W) (P : c.C) {z : ℂ} (hl : c.lf P z - c.x (c.loc P z) ∈ Λ) (hz : s (c.lf P z - e) ≠ 0) :
    logNormSqDeriv n s v (c.x (c.loc P z) - e) = logNormSqDeriv n s v (c.lf P z - e) := by
  have heq : c.lf P z - e = (c.x (c.loc P z) - e) + (c.lf P z - c.x (c.loc P z)) := by abel
  have hn := h.norm_add hl (c.x (c.loc P z) - e)
  rw [← heq] at hn
  have hz' : s (c.x (c.loc P z) - e) ≠ 0 := by
    rw [← norm_ne_zero_iff, ← hn]
    exact norm_ne_zero_iff.mpr hz
  rw [heq, h.correctedLogDeriv_add_lattice hl v hz']

private lemma chartCoeff_correctedLogDeriv [UptoLogSec] [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W}
    {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) (v : W) (P : c.C) :
    c.rd 0 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P =ᶠ[𝓝[≠] (c.pt P)]
      fun z => logNormSqDeriv n s v (c.lf P z - e) := by
  filter_upwards [nhdsWithin_le_nhds (c.glue P), eventually_hol_ne_zero h.2.1 hZ P] with z hl hz
  rw [chartCoeff_zero_zero]
  exact correctedLogDeriv_lift h v P hl (ne_zero_of_hol_ne_zero hz)

private lemma analyticAt_dlog [UptoLogSec] {n : ℕ} {s : W → ℂ} (a : Hol n s) (v e : W) {f : ℂ → W}
    {z : ℂ} (hf : AnalyticAt ℂ f z) (hz : hol n s (f z - e) ≠ 0) :
    AnalyticAt ℂ (fun u => fderiv ℂ (hol n s) (f u - e) v / hol n s (f u - e)) z := by
  have hd : AnalyticAt ℂ (fun w => fderiv ℂ (hol n s) w v) (f z - e) :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp
      ((osgood isOpen_univ a.differentiableOn).fderiv (f z - e) (Set.mem_univ _))
  exact (AnalyticAt.comp (g := fun w => fderiv ℂ (hol n s) w v) (f := fun u => f u - e) hd
    (hf.sub analyticAt_const)).div (analyticAt_hol_comp a e hf) hz

private lemma contDiffAt_inner_comp (v e : W) {f : ℂ → W} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    ContDiffAt ℝ ∞ (fun u => ⟪f u - e, v⟫_ℂ) z :=
  (((hf.sub analyticAt_const).contDiffAt).restrict_scalars ℝ).inner ℂ contDiffAt_const

private lemma contDiffAt_correctedLogDeriv [UptoLogSec] {n : ℕ} {s : W → ℂ} (a : Hol n s) (v e : W)
    {f : ℂ → W} {z : ℂ} (hf : AnalyticAt ℂ f z) (hz : hol n s (f z - e) ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => logNormSqDeriv n s v (f u - e)) z :=
  ((analyticAt_dlog a v e hf hz).contDiffAt.restrict_scalars ℝ).sub
    (contDiffAt_const.mul (contDiffAt_inner_comp v e hf))

private lemma dzBar_correctedLogDeriv [UptoLogSec] {n : ℕ} {s : W → ℂ} (a : Hol n s) (v e : W) {f : ℂ → W}
    {z : ℂ} (hf : AnalyticAt ℂ f z) (hz : hol n s (f z - e) ≠ 0) :
    dzBar (fun u => logNormSqDeriv n s v (f u - e)) z = -π * n * conj ⟪v, deriv f z⟫_ℂ := by
  have hA := analyticAt_dlog a v e hf hz
  have hB := contDiffAt_inner_comp v e hf
  have hg : HasDerivAt (fun u => ⟪v, f u - e⟫_ℂ) ⟪v, deriv f z⟫_ℂ z := by
    have := (innerSL ℂ v).hasFDerivAt.comp_hasDerivAt z (hf.differentiableAt.hasDerivAt.sub_const e)
    simp only [innerSL_apply_apply, Function.comp_def] at this
    exact this
  have hconj : (fun u => ⟪f u - e, v⟫_ℂ) = fun u => conj ⟪v, f u - e⟫_ℂ :=
    funext fun u => (inner_conj_symm _ _).symm
  change dzBar (fun u => fderiv ℂ (hol n s) (f u - e) v / hol n s (f u - e) -
    (π * n : ℂ) * ⟪f u - e, v⟫_ℂ) z = _
  rw [dzBar_sub (hA.differentiableAt.restrictScalars ℝ)
      ((contDiffAt_const.mul hB).differentiableAt (by simp)),
    dzBar_eq_zero_of_holomorphic hA.differentiableAt, dzBar_const_mul, hconj, dzBar_conj,
    dz_eq_deriv_of_holomorphic hg.differentiableAt, hg.deriv]
  ring

private lemma smooth_correctedLogDeriv [UptoLogSec] [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ}
    {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) (v : W) {P : c.C}
    (hP : P ∉ Z) :
    c.SmoothAt 0 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P ∧
      c.delBar₂ 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P = -π * n * conj (c.form v P) := by
  have hne := eventually_hol_ne_zero_of_not_mem h.2.1 hZ hP
  have hev : c.rd 0 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P =ᶠ[𝓝 (c.pt P)]
      fun z => logNormSqDeriv n s v (c.lf P z - e) := by
    filter_upwards [c.glue P, hne] with z hl hz
    rw [chartCoeff_zero_zero]
    exact correctedLogDeriv_lift h v P hl (ne_zero_of_hol_ne_zero hz)
  refine ⟨?_, ?_⟩
  · filter_upwards [hev.eventually_nhds, (c.an P).eventually_analyticAt, hne] with z hz han hnz
    exact (contDiffAt_correctedLogDeriv h.2.1 v e han hnz).congr_of_eventuallyEq hz
  · change dzBar (c.rd 0 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P) (c.pt P) = _
    rw [dzBar_congr hev, dzBar_correctedLogDeriv h.2.1 v e (c.an P) hne.self_of_nhds]
    rfl

omit [FiniteDimensional ℂ W] in
private lemma div_add_of_sec {n : ℕ} {χ s s' : W → ℂ} (h : Sec Λ n χ s) (h' : Sec Λ n χ s')
    (e : W) {l : W} (hl : l ∈ Λ) (y : W) :
    s (y + l - e) / s' (y + l - e) = s (y - e) / s' (y - e) := by
  have hχ : χ l ≠ 0 := by
    rw [← norm_ne_zero_iff, (h l hl).1]
    exact one_ne_zero
  rw [show y + l - e = (y - e) + l by abel, (h l hl).2, (h' l hl).2,
    mul_div_mul_left _ _ (mul_ne_zero hχ (exp_ne_zero _))]

omit [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
private lemma div_eq_hol_div (n : ℕ) (s s' : W → ℂ) (w : W) :
    s w / s' w = hol n s w / hol n s' w := by
  simp only [hol]
  rw [mul_div_mul_left _ _ (exp_ne_zero _)]

private lemma isDiv_div [UptoLogSec] [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ}
    {e : W} {Z Z' : Multiset c.C} {χ s' : W → ℂ} (h : Sec Λ n χ s) (h' : Sec Λ n χ s')
    (a : Hol n s) (a' : Hol n s') (hZ : c.Zeros n s e Z) (hZ' : c.Zeros n s' e Z') :
    c.IsDiv 0 (fun P => s (c.x P - e) / s' (c.x P - e)) (divisorOfMultiset Z - divisorOfMultiset Z') := by
  have hper : ∀ l ∈ Λ, ∀ y, (fun y => s (y - e) / s' (y - e)) (y + l) =
      (fun y => s (y - e) / s' (y - e)) y := fun l hl y => div_add_of_sec h h' e hl y
  have hev : ∀ P, c.rd 0 0 (fun P => s (c.x P - e) / s' (c.x P - e)) P =ᶠ[𝓝 (c.pt P)]
      fun z => hol n s (c.lf P z - e) / hol n s' (c.lf P z - e) := by
    intro P
    filter_upwards [c.curve_chartCoeff_periodic (f := fun y => s (y - e) / s' (y - e)) hper P] with z hz
    rw [hz]
    exact div_eq_hol_div n s s' _
  have hG := fun P => analyticAt_hol_comp a e (c.an P)
  have hG' := fun P => analyticAt_hol_comp a' e (c.an P)
  refine ⟨fun P => ((hG P).meromorphicAt.div (hG' P).meromorphicAt).congr
    ((hev P).filter_mono nhdsWithin_le_nhds).symm, fun P => ?_⟩
  change meromorphicOrderAt (c.rd 0 0 (fun P => s (c.x P - e) / s' (c.x P - e)) P) (c.pt P) = _
  rw [meromorphicOrderAt_congr ((hev P).filter_mono nhdsWithin_le_nhds)]
  simp only [div_eq_mul_inv]
  rw [fun_meromorphicOrderAt_mul (f := fun z => hol n s (c.lf P z - e))
      (g := fun z => (hol n s' (c.lf P z - e))⁻¹) (hG P).meromorphicAt (hG' P).meromorphicAt.inv,
    fun_meromorphicOrderAt_inv (f := fun z => hol n s' (c.lf P z - e)), (hG P).meromorphicOrderAt_eq, (hG' P).meromorphicOrderAt_eq,
    hZ P, hZ' P, Finsupp.sub_apply, multisetDivisor_apply, multisetDivisor_apply]
  simp only [ENat.map_natCast]
  push_cast
  rw [sub_eq_add_neg]

end SectionQuotientsAlongCurve

theorem logDerivFunctionLemmas_holds : LogDerivFunctionLemmasOfLogNorm := by
  intro _
  exact ⟨fun h hZ v P => ⟨SectionQuotientsAlongCurve.chartCoeff_correctedLogDeriv h hZ v P, fun hP => SectionQuotientsAlongCurve.smooth_correctedLogDeriv h hZ v hP⟩,
    fun h h' a a' hZ hZ' => SectionQuotientsAlongCurve.isDiv_div h h' a a' hZ hZ'⟩

end AbcNumberFields.Torelli
