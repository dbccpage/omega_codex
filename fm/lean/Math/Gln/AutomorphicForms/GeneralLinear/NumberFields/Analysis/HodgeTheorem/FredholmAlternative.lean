import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.KahlerSteps
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Group.Tannery

open Filter Topology UniformSpace ComplexConjugate
open scoped InnerProductSpace

noncomputable section
namespace GeneralLinearForms.KahlerHodge
namespace Fredholm
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Q : Module.End ℂ V}

theorem ker_pow (hQ : Q.IsSymmetric) {n : V} : ∀ k, (Q ^ (k + 1)) n = 0 → Q n = 0
  | 0, h => by simpa using h
  | k + 1, h => ker_pow hQ k <| by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    rw [pow_succ', Module.End.mul_apply] at h
    nth_rw 1 [pow_succ']
    rw [Module.End.mul_apply, hQ, h, inner_zero_right]

theorem weak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {a : ℕ → H} (h : ∀ k, ‖a k‖ ≤ 1) : IsClosed {v | Tendsto (fun k => ⟪a k, v⟫_ℂ) atTop (𝓝 0)} := by
  have : Equicontinuous fun k v => ⟪a k, v⟫_ℂ :=
    (LipschitzWith.uniformEquicontinuous (fun k v => ⟪a k, v⟫_ℂ) 1 fun k => (innerSL ℂ (a k)).lipschitzWith.weaken (by simpa [← NNReal.coe_le_coe] using h k)).equicontinuous
  exact this.isClosed_setOfPred_tendsto continuous_const

structure Data (Q : Module.End ℂ V) {J : Type} (w : J → V) (t : J → ℝ) (R : ℕ) : Prop where
  symm : Q.IsSymmetric
  one (i) : 1 ≤ t i
  sum : Summable fun i => (t i ^ R)⁻¹
  tight (a b) : HasSum (fun i => ⟪a, w i⟫_ℂ * ⟪w i, b⟫_ℂ) ⟪a, b⟫_ℂ
  rapid (c : J → ℂ) : (∀ r : ℕ, ∃ C, ∀ i, t i ^ r * ‖c i‖ ≤ C) → ∃ u, ∀ a, HasSum (fun i => ⟪a, w i⟫_ℂ * c i) ⟪a, u⟫_ℂ
  ell (r : ℕ) : ∃ C, ∀ i, ∃ b b', ‖b‖ ≤ C ∧ ‖b'‖ ≤ C ∧ (t i : ℂ) ^ r • w i = (Q ^ r) b + b'

variable {J : Type} {w : J → V} {t : J → ℝ} {R : ℕ} (D : Data Q w t R)
include D

theorem Data.bdd : ∃ C, ∀ i, ‖w i‖ ≤ C := by
  obtain ⟨C, h⟩ := D.ell 0
  refine ⟨C + C, fun i => ?_⟩
  obtain ⟨b, b', p, q, e⟩ := h i
  simp only [pow_zero, one_smul, Module.End.one_apply] at e
  exact e ▸ norm_add_le_of_le p q

theorem Data.bound (k : ℕ) : ∃ C, ∀ (u : Completion V) (f : V), (∀ a, ⟪((Q ^ R) a : Completion V), u⟫_ℂ = ⟪a, f⟫_ℂ) → ∀ i,
    t i ^ (R + k) * ‖⟪(w i : Completion V), u⟫_ℂ‖ ≤ C * (‖(Q ^ k) f‖ + ‖u‖) := by
  obtain ⟨C, h⟩ := D.ell (R + k)
  refine ⟨C, fun u f hu i => ?_⟩
  obtain ⟨b, b', p, q, e⟩ := h i
  have := congrArg (fun v : V => ‖⟪(v : Completion V), u⟫_ℂ‖) e
  simp only [Completion.coe_smul, Completion.coe_add, inner_smul_left, inner_add_left, norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (D.one i))] at this
  rw [this, pow_add, Module.End.mul_apply, hu, D.symm.pow k, mul_add]
  refine norm_add_le_of_le ((norm_inner_le_norm _ _).trans (by gcongr)) ((norm_inner_le_norm _ _).trans ?_)
  rw [Completion.norm_coe]
  gcongr

theorem Data.coef : ∃ C, ∀ a i, ‖⟪w i, a⟫_ℂ‖ ≤ C * (‖(Q ^ R) a‖ + ‖a‖) * (t i ^ R)⁻¹ := by
  obtain ⟨C, h⟩ := D.bound 0
  refine ⟨C, fun a i => ?_⟩
  have := h a ((Q ^ R) a) (fun b => by rw [Completion.inner_coe, D.symm.pow R]) i
  rw [le_mul_inv_iff₀ (pow_pos (one_pos.trans_le (D.one i)) _), mul_comm]
  simpa using this

omit D in
theorem ext' {u v : Completion V} (h : ∀ a : V, ⟪(a : Completion V), u⟫_ℂ = ⟪(a : Completion V), v⟫_ℂ) : u = v :=
  Completion.denseRange_coe.eq_of_inner_right ℂ h

theorem Data.parseval (a : V) (u : Completion V) : HasSum (fun i => ⟪a, w i⟫_ℂ * ⟪(w i : Completion V), u⟫_ℂ) ⟪(a : Completion V), u⟫_ℂ := by
  obtain ⟨B, hB⟩ := D.bdd
  obtain ⟨C, hC⟩ := D.coef
  obtain ⟨s, hs⟩ : Summable fun i => ⟪w i, a⟫_ℂ • (w i : Completion V) :=
    .of_norm_bounded ((D.sum.mul_left (C * (‖(Q ^ R) a‖ + ‖a‖))).mul_right B) fun i => by
      rw [norm_smul, Completion.norm_coe]
      exact mul_le_mul (hC a i) (hB i) (norm_nonneg _) ((norm_nonneg _).trans (hC a i))
  obtain rfl : s = a := ext' fun b => ((innerSL ℂ (b : Completion V)).hasSum hs).unique (by simpa [mul_comm] using D.tight b a)
  simpa using ((innerSL ℂ u).hasSum hs).star

theorem Data.regular {u : Completion V} {f : V} (h : ∀ a, ⟪((Q ^ R) a : Completion V), u⟫_ℂ = ⟪a, f⟫_ℂ) : ∃ v : V, u = v ∧ (Q ^ R) v = f := by
  obtain ⟨v, hv⟩ := D.rapid (fun i => ⟪(w i : Completion V), u⟫_ℂ) fun k => by
    obtain ⟨C, hC⟩ := D.bound k
    refine ⟨_, fun i => le_trans ?_ (hC u f h i)⟩
    gcongr
    · exact D.one i
    · omega
  obtain rfl : u = v := ext' fun a => by rw [Completion.inner_coe]; exact (D.parseval a u).unique (hv a)
  exact ⟨v, rfl, ext_inner_left ℂ fun a => by rw [← h, Completion.inner_coe, D.symm.pow R]⟩

variable (Q R) in
def A : V →ₗ[ℂ] Completion V := (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap ∘ₗ (Q ^ R)

omit D in
theorem A_apply (a) : A Q R a = ((Q ^ R) a : V) := rfl

theorem Data.split (a : V) : ∃ n f : V, a = n + f ∧ (Q ^ R) n = 0 ∧ (n : Completion V) ∈ (A Q R).rangeᗮ ∧ (f : Completion V) ∈ (A Q R).rangeᗮᗮ := by
  obtain ⟨n, hn, f, hf, e⟩ := (A Q R).rangeᗮ.exists_add_mem_mem_orthogonal (a : Completion V)
  obtain ⟨n, rfl, h⟩ := D.regular (u := n) (f := 0) fun b => by rw [inner_zero_right]; exact hn _ ⟨b, rfl⟩
  exact ⟨n, a - n, by abel, h, hn, by rwa [Completion.coe_sub, e, add_sub_cancel_left]⟩

theorem Data.gap : ∃ C, ∀ a : V, (a : Completion V) ∈ (A Q R).rangeᗮᗮ → ‖a‖ ≤ C * ‖(Q ^ R) a‖ := by
  by_contra! H
  have (k : ℕ) : ∃ a : V, (a : Completion V) ∈ (A Q R).rangeᗮᗮ ∧ ‖a‖ = 1 ∧ ‖(Q ^ R) a‖ ≤ 1 / (k + 1) := by
    obtain ⟨a, m, h⟩ := H (k + 1)
    have p : 0 < ‖a‖ := lt_of_le_of_lt (by positivity) h
    refine ⟨(‖a‖ : ℂ)⁻¹ • a, by rw [Completion.coe_smul]; exact Submodule.smul_mem _ _ m, by simp [norm_smul, p.ne'], ?_⟩
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ p, mul_one_div, le_div_iff₀' (by positivity)]
    exact h.le
  choose a m one small using this
  have lim : Tendsto (fun k => (Q ^ R) (a k)) atTop (𝓝 0) := squeeze_zero_norm small tendsto_one_div_add_atTop_nhds_zero_nat
  have wk (v : V) : Tendsto (fun k => ⟪a k, v⟫_ℂ) atTop (𝓝 0) := by
    obtain ⟨n, f, rfl, -, hn, hf⟩ := D.split v
    rw [Submodule.orthogonal_orthogonal_eq_closure] at hf
    have := closure_minimal (s := (A Q R).range) ?_ (weak (a := fun k => (a k : Completion V)) fun k => by simp [one]) hf
    · refine Tendsto.congr (fun k => ?_) this
      rw [inner_add_right, ← Completion.inner_coe (a k) n, Submodule.inner_left_of_mem_orthogonal hn (m k), zero_add, Completion.inner_coe]
    · rintro _ ⟨b, rfl⟩
      simpa [A_apply, D.symm.pow R _] using lim.inner (𝕜 := ℂ) (tendsto_const_nhds (x := b))
  obtain ⟨B, hB⟩ := D.bdd
  obtain ⟨C, hC⟩ := D.coef
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun k i => ⟪a k, w i⟫_ℂ * ⟪w i, a k⟫_ℂ) (g := fun _ => 0)
    ((D.sum.mul_left (|C| * 2)).mul_left B) (fun i => by simpa using (wk (w i)).mul (wk (w i)).star) (.of_forall fun k i => by
      rw [norm_mul]
      refine mul_le_mul ((norm_inner_le_norm _ _).trans (by simpa [one] using hB i)) ((hC _ i).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans (hB i))
      have := (D.one i).trans' zero_le_one
      have : 1 / (k + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; simp
      gcongr
      · exact le_abs_self C
      · linarith [small k, one k])
  simp [(D.tight _ _).tsum_eq, one] at this

theorem Data.solve {f : V} (hf : (f : Completion V) ∈ (A Q R).rangeᗮᗮ) : ∃ v, (Q ^ R) v = f := by
  obtain ⟨C, hC⟩ := D.gap
  have bd (a) : ‖⟪f, a⟫_ℂ‖ ≤ ‖f‖ * C * ‖A Q R a‖ := by
    obtain ⟨n, b, rfl, e, hn, hb⟩ := D.split a
    rw [inner_add_right, ← Completion.inner_coe f n, Submodule.inner_left_of_mem_orthogonal hn hf, zero_add, A_apply, map_add, e, zero_add, Completion.norm_coe, mul_assoc]
    exact (norm_inner_le_norm _ _).trans (by gcongr; exact hC b hb)
  obtain ⟨ψ, hψ⟩ : (innerSL ℂ f).toLinearMap ∈ (A Q R).dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro a ha
    simpa [LinearMap.mem_ker.1 ha] using bd a
  have e (a) : ψ (A Q R a) = ⟪f, a⟫_ℂ := LinearMap.congr_fun hψ a
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (A Q R).range ((ψ ∘ₗ (A Q R).range.subtype).mkContinuous (‖f‖ * C) (by rintro ⟨_, a, rfl⟩; simpa [e] using bd a))
  obtain ⟨v, -, hv⟩ := D.regular (u := (InnerProductSpace.toDual ℂ _).symm g) (f := f) fun a => by
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply, ← inner_conj_symm a, ← e]
    exact congrArg _ (hg ⟨_, a, rfl⟩)
  exact ⟨v, hv⟩
end Fredholm
open Fredholm

theorem s_fredholm : St_fredholm := by
  rintro V _ _ Q hQ ⟨J, w, t, one, ⟨r, hr⟩, tight, rapid, ell⟩ a
  have D : Data Q w t (r + 1) := ⟨hQ, one, hr.of_nonneg_of_le (fun i => by have := one i; positivity) fun i => by
    have := one i
    gcongr
    omega, tight, rapid, fun k => by
      obtain ⟨C, h⟩ := ell k
      refine ⟨√C, fun i => ?_⟩
      obtain ⟨b, b', p, q, e⟩ := h i
      exact ⟨b, b', Real.le_sqrt_of_sq_le (by simpa using p), Real.le_sqrt_of_sq_le (by simpa using q), e⟩⟩
  obtain ⟨n, f, rfl, e, -, hf⟩ := D.split a
  obtain ⟨v, rfl⟩ := D.solve hf
  exact ⟨n, (Q ^ r) v, ker_pow hQ r e, by rw [pow_succ', Module.End.mul_apply]⟩

end GeneralLinearForms.KahlerHodge
