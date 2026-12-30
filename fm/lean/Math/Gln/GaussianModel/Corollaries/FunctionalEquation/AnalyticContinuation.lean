import Gln.GaussianModel.Corollaries.Basic
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.StandardLFunction

noncomputable section

namespace ModelCorollaries.Statement

open Filter Topology Complex ComplexConjugate
open GaussianFoundations.Ideles (Place pnorm)
open AutomorphicGLn.Converse.Automorphy (recip)

variable {E : Type} [Field E] [NumberField E] {α β : Place E → Multiset ℂ} {S : Finset (Place E)} {N q : ℕ} {μ : Multiset ℂ} {f g ξ : ℂ → ℂ} {s : ℂ}

namespace Equation

abbrev right : Filter ℂ := comap re atTop

theorem eventually_right (x : ℝ) : ∀ᶠ s in right, x < s.re := (eventually_gt_atTop x).comap re

theorem eq_of_right (a : ∀ s : ℂ, 0 < s.re → MeromorphicAt f s) (b : Meromorphic g) (h : f =ᶠ[right] g) (pos : 0 < s.re) : f =ᶠ[𝓝[≠] s] g := by
  obtain ⟨x, big, h⟩ := ((atTop_basis' (0 : ℝ)).comap re).eventually_iff.1 h
  have m : MeromorphicOn (f - g) {s | 0 < s.re} := fun s l => (a s l).sub (b s)
  refine (meromorphicOrderAt_eq_top_iff.1 (m.meromorphicOrderAt_eq_top_of_isPreconnected (convex_halfSpace_re_gt 0).isPreconnected
    (x := ((x + 1 : ℝ) : ℂ)) (by exact (by positivity : 0 < x + 1)) pos (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds ?_)))).mono fun _ => sub_eq_zero.1
  filter_upwards [(continuous_re.tendsto (x + 1 : ℝ)).eventually_const_le (lt_add_one x)] with z l using sub_eq_zero.2 (h l)

theorem pnorm_ne (v : Place E) : (pnorm v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (GaussianFoundations.Ideles.one_lt_pnorm v).ne_bot

theorem norm_cpow (v : Place E) (s : ℂ) : ‖(pnorm v : ℂ) ^ (-s)‖ = ((pnorm v : ℝ) ^ s.re)⁻¹ := by
  rw [cpow_neg, norm_inv, norm_natCast_cpow_of_pos (GaussianFoundations.Ideles.one_lt_pnorm v).pos]

theorem differentiable_factor (v : Place E) (b : Multiset ℂ) : Differentiable ℂ fun s => (factor v b s)⁻¹ := by
  simp only [factor, Multiset.prod_map_inv, inv_inv]
  exact AutomorphicGLn.Converse.Automorphy.differentiable_prod (fun z => ((differentiable_neg.const_cpow (.inl (pnorm_ne v))).const_mul z).const_sub 1) _

theorem norm_term {v : Place E} {z : ℂ} (h : ‖z‖ < (pnorm v : ℝ) ^ s.re) : ‖z * (pnorm v : ℂ) ^ (-s)‖ < 1 := by
  rwa [norm_mul, norm_cpow, mul_inv_lt_iff₀ ((norm_nonneg z).trans_lt h), one_mul]

theorem factor_ne {v : Place E} {b : Multiset ℂ} (h : ∀ z ∈ b, ‖z‖ < (pnorm v : ℝ) ^ s.re) : factor v b s ≠ 0 :=
  Multiset.prod_ne_zero fun m => have ⟨z, m, e⟩ := Multiset.mem_map.1 m; inv_ne_zero (isUnit_one_sub_of_norm_lt_one (norm_term (h z m))).ne_zero e

theorem eventually_factor (v : Place E) (b : Multiset ℂ) : ∀ᶠ s in right, factor v b s ≠ 0 :=
  (b.finite_toSet.eventually_all.2 fun z _ => ((tendsto_rpow_atTop_of_base_gt_one _ (GaussianFoundations.Ideles.one_lt_pnorm' v)).eventually_gt_atTop ‖z‖).comap re).mono
    fun _ => factor_ne

theorem eventually_recip (pos : 0 < q) (μ : Multiset ℂ) : ∀ᶠ s in right, recip q μ s ≠ 0 := by
  filter_upwards [μ.finite_toSet.eventually_all.2 fun m _ => eventually_right (-m.re)] with s h
  simpa [recip, pos.ne'] using fun m k => Gammaℝ_ne_zero_of_re_pos (s := s + m) (neg_lt_iff_pos_add.1 (h m k))

theorem exists_ratio (h : InHalfPlane S α f) (good : ∀ v ∉ S, ∀ z ∈ α v, ‖z‖ ≤ 1) (e : ∀ᶠ v in cofinite, β v = α v) (c : IsCompleted N β μ q ξ) :
    ∃ A : ℂ → ℂ, Meromorphic A ∧ ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ A s ∧ f =ᶠ[𝓝[≠] s] A * ξ := by
  classical
  let γ v := if v ∈ S then 0 else α v
  have ne v {s : ℂ} (l : 0 < s.re) : factor v (γ v) s ≠ 0 := factor_ne fun z m => by
    by_cases o : v ∈ S <;> simp only [γ, o, ite_true, ite_false, Multiset.notMem_zero] at m
    exact (good v o z m).trans_lt (Real.one_lt_rpow (GaussianFoundations.Ideles.one_lt_pnorm' v) l)
  obtain ⟨T, same⟩ : ∃ T : Finset (Place E), ∀ v ∉ T, β v = γ v :=
    ⟨S ∪ (eventually_cofinite.1 e).toFinset, fun v o => by simp at o; simp [γ, o]⟩
  have a : Differentiable ℂ fun s => recip q μ s * ∏ v ∈ T, (factor v (β v) s)⁻¹ :=
    (AutomorphicGLn.Converse.Automorphy.differentiable_recip c.pos).fun_mul (.fun_finsetProd fun v _ => differentiable_factor v _)
  have b : Differentiable ℂ fun s => ∏ v ∈ T, (factor v (γ v) s)⁻¹ := .fun_finsetProd fun v _ => differentiable_factor v _
  have m s := (a.analyticAt s).meromorphicAt.div (b.analyticAt s).meromorphicAt
  refine ⟨_, m, fun s l => ⟨(a.analyticAt s).div (b.analyticAt s) (Finset.prod_ne_zero_iff.2 fun v _ => inv_ne_zero (ne v l)),
    eq_of_right h.meromorphic (fun s => (m s).mul (c.meromorphic s)) ?_ l⟩⟩
  filter_upwards [eventually_right 2, eventually_recip c.pos μ, T.eventually_all.2 fun v _ => eventually_factor v (β v)] with s l r far
  have all : HasProd (fun v => factor v (γ v) s) (f s) :=
    ((hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S}) (f := fun v => factor v (α v) s)).1 (h.hasProd s (by linarith))).congr_fun fun v => by
      by_cases o : v ∈ S <;> simp [γ, o, factor]
  have few : HasProd (fun v => factor v (β v) s / factor v (γ v) s) _ :=
    hasProd_prod_of_ne_finset_one (s := T) fun v o => by rw [same v o, div_self (ne v (by linarith))]
  have far := Finset.prod_ne_zero_iff.2 far
  have near := (Finset.prod_ne_zero_iff (s := T)).2 fun v _ => ne v (two_pos.trans l)
  rw [Pi.mul_apply, Pi.div_apply, c.eq s l, ((few.mul all).congr_fun fun v => (div_mul_cancel₀ _ (ne v (two_pos.trans l))).symm).tprod_eq,
    ← inv_inv (_ ^ _ * _ : ℂ), ← recip, Finset.prod_inv_distrib, Finset.prod_inv_distrib, Finset.prod_div_distrib]
  field_simp

end Equation

variable (h : InHalfPlane S α f) (good : ∀ v ∉ S, ∀ z ∈ α v, ‖z‖ ≤ 1)
include h good

theorem InHalfPlane.continues (e : HasEquation α) : ∃ g, Meromorphic g ∧ InHalfPlane S α g ∧ meromorphicOrderAt g 1 = meromorphicOrderAt f 1 := by
  obtain ⟨N, β, μ, q, ξ, e, c⟩ := e
  obtain ⟨A, m, k⟩ := Equation.exists_ratio h good e c
  have normal s := meromorphicNFOn_toMeromorphicNFOn (A * ξ) _ (Set.mem_univ s)
  have near s l := ((m.mul c.meromorphic).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ s)).trans (k s l).2.symm
  have same s l n := ((normal s).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (h.analytic s l n).meromorphicNFAt).1 (near s l)
  exact ⟨_, fun s => (normal s).meromorphicAt, ⟨fun s l => (same s (one_pos.trans l) l.ne').eq_of_nhds ▸ h.hasProd s l, fun s _ => (normal s).meromorphicAt,
    fun s l n => (h.analytic s l n).congr (same s l n).symm, fun s l => meromorphicOrderAt_congr (near s l) ▸ h.zeros s l⟩,
    meromorphicOrderAt_congr (near 1 one_pos)⟩

theorem InHalfPlane.completed (e : ∀ᶠ v in cofinite, β v = α v) (c : IsCompleted N β μ q ξ) (s : ℂ) : 0 < meromorphicOrderAt ξ s → s.re = 1 / 2 := fun zero => by
  obtain ⟨A, m, k⟩ := Equation.exists_ratio h good e c
  have half s (l : 0 < s.re) (zero : 0 < meromorphicOrderAt ξ s) := h.zeros s l <| by
    rw [meromorphicOrderAt_congr (k s l).2, meromorphicOrderAt_mul (m s) (c.meromorphic s)]
    exact zero.trans_le (le_add_of_nonneg_left (k s l).1.meromorphicOrderAt_nonneg)
  obtain l | l := lt_or_ge 0 s.re
  · exact half s l zero
  obtain ⟨ε, equation⟩ := c.equation
  have : 1 - s.re = 1 / 2 := half (1 - conj s) (sub_pos.2 (l.trans_lt one_pos)) (by rwa [AutomorphicGLn.Converse.Automorphy.order_reflect c.meromorphic equation])
  linarith

end ModelCorollaries.Statement
