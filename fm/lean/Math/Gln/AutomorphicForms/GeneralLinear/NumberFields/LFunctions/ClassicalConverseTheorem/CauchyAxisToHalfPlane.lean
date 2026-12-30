import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.AxisEquation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Statement

open NumberField Filter Complex CongruenceSubgroup MeasureTheory Topology Asymptotics
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Rapid IsSmooth along)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Cauchy
variable {F G : ℂ → ℂ} {μ : ℂ}

lemma nh {z : ℂ} (hz : 0 < z.im) : {z : ℂ | 0 < z.im} ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
lemma along_congr (h : ∀ z : ℂ, 0 < z.im → F z = G z) (v : ℂ) {z : ℂ} (hz : 0 < z.im) : along v F z = along v G z := by
  rw [along, along, Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (nh hz) h)]
lemma along_comm (h : IsSmooth F) (v w z : ℂ) (hz : 0 < z.im) : along v (along w F) z = along w (along v F) z := by
  have c : ContDiffAt ℝ 2 F z := (h.contDiffAt (nh hz)).of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ _)
  have a (v w : ℂ) : along v (along w F) z = fderiv ℝ (fderiv ℝ F) z v w := by
    have := ((Maass.Automorphic.Series.hasFDerivAt_fderiv c).clm_apply (hasFDerivAt_const w z)).fderiv
    unfold along; rw [this]; simp
  rw [a, a, (c.isSymmSndFDerivAt (by simp)).eq]

def IsLaplaceEigenfunction (μ : ℂ) (F : ℂ → ℂ) : Prop := IsSmooth F ∧ ∀ y > (0 : ℝ), ∀ x : ℝ,
  along 1 (along 1 F) (x + y * I) + along I (along I F) (x + y * I) = -μ / y ^ 2 * F (x + y * I)
def Z (F : ℂ → ℂ) : Prop := ∀ y > (0 : ℝ), F ((0 : ℝ) + y * I) = 0

lemma IsLaplaceEigenfunction.step (h : IsLaplaceEigenfunction μ F) : IsLaplaceEigenfunction μ (along 1 F) := by
  refine ⟨h.1.along 1, fun y hy x => ?_⟩
  have i : 0 < (x + y * I).im := by simpa using hy
  have a := ((((h.1.along 1).along 1).re hy x).fun_add (((h.1.along I).along I).re hy x))
  simp only [h.2 y hy] at a
  rw [← a.unique ((h.1.re hy x).const_mul _), along_comm (h.1.along I) 1 I _ i, along_congr (along_comm h.1 1 I) I i]
lemma Z.im (h : IsSmooth F) (z : Z F) : Z (along I F) := fun y hy =>
  (h.im hy 0).unique ((hasDerivAt_const y 0).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hy) z))
lemma Z.iter (j : ℕ) : ∀ {F}, IsLaplaceEigenfunction μ F → Z F → Z (along 1 F) → Z ((along 1)^[j] F) := by
  induction j with
  | zero => exact fun _ h _ => h
  | succ j ih =>
    refine fun h a b => ih h.step b fun y hy => ?_
    simpa only [(a.im h.1).im (h.1.along I) y hy, a y hy, add_zero, mul_zero] using h.2 y hy 0
lemma iter_deriv {y : ℝ} (hy : 0 < y) (j : ℕ) : ∀ {F}, IsSmooth F →
    iteratedDeriv j (fun x : ℝ => F (x + y * I)) = fun x : ℝ => (along 1)^[j] F (x + y * I) := by
  induction j with
  | zero => exact fun _ => iteratedDeriv_zero
  | succ j ih =>
    intro F h
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (h.along 1)]
    congr 1; funext x; exact (h.re hy x).deriv
lemma unique (h : IsLaplaceEigenfunction μ F) (a : Z F) (b : Z (along 1 F)) {y : ℝ} (hy : 0 < y) (c : ∀ x, AnalyticAt ℝ (fun x : ℝ => F (x + y * I)) x) (x : ℝ) :
    F (x + y * I) = 0 := by
  refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun x _ => c x) isPreconnected_univ (Set.mem_univ 0) ?_ (Set.mem_univ x)
  refine analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (c 0)).2 fun j _ => ?_)
  rw [iter_deriv hy j h.1]; exact a.iter j h b y hy

lemma hol (h : DifferentiableOn ℂ F {z | 0 < z.im}) (a : ∀ y > (0 : ℝ), F (y * I) = 0) {z : ℂ} (hz : 0 < z.im) : F z = 0 := by
  refine (h.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (z₀ := I) (by simp) ?_ hz
  have t : Tendsto (fun y : ℝ => y * I) (𝓝[>] 1) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)), eventually_mem_nhdsWithin.mono fun y hy e => ?_⟩
    exact ne_of_gt hy (by simpa using congrArg Complex.im e)
  exact t.frequently (Filter.Eventually.frequently (eventually_mem_nhdsWithin.mono fun y hy => a y (one_pos.trans hy)))

def fr {Q : ℝ} (hQ : 0 < Q) : GL (Fin 2) ℝ := .mkOfDetNeZero !![0, -1; Q, 0] (by simpa using hQ.ne')
lemma fr_det {Q : ℝ} (hQ : 0 < Q) : 0 < (fr hQ).det.val := by simpa [fr] using hQ
lemma fr_smul {Q : ℝ} (hQ : 0 < Q) (z : ℍ) : fr hQ • z = ofComplex (-1 / (Q * z)) := by
  rw [← ofComplex_apply (fr hQ • z), coe_smul_of_det_pos (fr_det hQ)]
  simp [num, denom, fr]

lemma par {κ : ArchimedeanType} (D : Datum κ) (n : ℕ) : D.c (-n) = (if κ.k = 0 then (-1) ^ D.e else 0) * D.c n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Datum.c]
  · simp only [Datum.c, Int.natAbs_neg, ite_eq_left (Int.natCast_pos.2 hn), ite_eq_right (show ¬0 < -(n : ℤ) by omega)]; ring

end Cauchy
open Axis GeneralLinearForms.ClassicalNewforms.Cauchy
theorem s_cauchy (h1 : ∀ κ, St_space κ) (h2 : ∀ κ, St_bessel κ) (h23 : ForAllData St_series) (h24 : ForAllData St_invert) : ForAllData St_cauchy := by
  intro κ D z
  obtain ⟨hc, hs, -, ha⟩ := h23 κ D
  have E : St_invert D := h24 κ D
  have hJ := ((h1 κ).2.2.2.1 D.f (dg (-1) 1) (by simp)).2.1 hs
  rw [funext (act_J κ D.f)] at hJ
  have hp := par D
  have hQ := D.pos
  have he := D.parity
  unfold St_invert at E
  generalize D.f = f, D.c = c, D.Q = Q, D.e = e, D.ε = ε at *
  refine sub_eq_zero.1 (show dif κ f Q (ε / sign κ e 1) z = 0 from ?_)
  have hδ : conj (if κ.k = 0 then (-1 : ℂ) ^ e else 0) = if κ.k = 0 then (-1) ^ e else 0 := by split_ifs <;> simp
  have V : ∀ y > (0 : ℝ), dif κ f Q (ε / sign κ e 1) (ofComplex (y * I)) = 0 := fun y hy => by
    have := dif_value (ξ := ε / sign κ e 1) (h2 κ) hc hp hδ hQ hy
    refine (mul_eq_zero.1 (this.trans ?_)).resolve_left (zpow_ne_zero _ (ofReal_ne_zero.2 (by positivity)))
    obtain rfl | ⟨rfl, k⟩ := he
    · have := zpow_ne_zero κ.k I_ne_zero
      rw [E y hy, sign]; field_simp; simp
    · simp [k]
  rw [← ofComplex_apply z]
  cases κ with
  | hol w =>
    refine hol (F := dif _ f Q _ ∘ ofComplex) (mdifferentiable_iff.1 (.sub ?_ (.mul ?_ hJ))) V z.im_pos
    · simp only [← fr_smul hQ]
      exact MDifferentiable.comp hs (mdifferentiable_smul (fr_det hQ))
    · simp only [ArchimedeanType.k, ← Nat.cast_succ, zpow_natCast]
      exact mdifferentiable_const.mul ((mdifferentiable_const.mul mdifferentiable_coe).pow _)
  | maass t =>
    have H : HasEigenvalue (1 / 4 + (t : ℂ) ^ 2) (dif (.maass t) f Q (ε / sign (.maass t) e 1)) := by
      convert (HasEigenvalue.comp_gl hs (fr_det hQ)).sub (HasEigenvalue.smul hJ (ε / sign (.maass t) e 1)) using 1
      funext z; simp [dif, fr_smul, ArchimedeanType.k]
    rw [← Complex.re_add_im z]
    refine unique (μ := 1 / 4 + (t : ℂ) ^ 2) (F := dif _ f Q _ ∘ ofComplex) ⟨H.isSmooth, fun y hy x => ?_⟩ (fun y hy => by simpa using V y hy) (fun y hy => ?_) z.im_pos (fun x => ?_) _
    · rw [H.equation hy, Maass.Automorphic.Series.comp_ofComplex_eq _ hy]
    · refine ((H.isSmooth.re hy 0).unique (dif_slope (h2 _) hc hp hδ hQ hy rfl (HasEigenvalue.isSmooth hs))).trans ?_
      obtain rfl | ⟨rfl, -⟩ := he
      · simp [ArchimedeanType.k]
      · rw [E y hy]; simp [sign, ArchimedeanType.k, div_neg]
    · simp only [Function.comp, dif_eq z.im_pos, ArchimedeanType.k, zpow_zero]
      exact (ha _ z.im_pos x).2.sub (analyticAt_const.mul ((conjCLE.analyticAt _).comp ((ha _ z.im_pos (-x)).1.comp analyticAt_id.neg)))

end GeneralLinearForms.ClassicalNewforms
