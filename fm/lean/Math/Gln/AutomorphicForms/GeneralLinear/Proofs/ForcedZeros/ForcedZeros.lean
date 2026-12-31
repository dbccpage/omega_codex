import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.EulerFactorRules
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.TensorCommutativity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

theorem core (hq : NumberFieldPlaces.St_q1) (hpatch : RankinSelbergIntegrals.St_patch) (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (c d : Form k) (α α' : ℂ)
    (h : ∃ S₀ : Finset (Pl k), ∀ S ⊇ S₀, ∀ a b, v ∈ S → Par c S a → Par d S b → ∃ u σ₀ : ℝ, 1 ≤ σ₀ ∧ ∀ R : ℝ, 1 < R →
      ∃ B, Good (S.erase v) (ModifiedEulerFactor v (α * α') fun w => ten (a w) (b w)) (1 + u * I) σ₀ R B True) :
    ∃ S₀ : Finset (Pl k), ∀ S ⊇ S₀, ∀ a b, v ∈ S → Par c S a → Par d S b →
      ∃ u' : ℝ, ∀ (H : ℂ → ℂ) (u : ℝ), DifferentiableOn ℂ H {s | 0 < s.re} → IsEuler S (fun w => eulerFactorPolynomial (ten (a w) (b w))) (fun s => H s / (s - 1 - u * I)) →
      ∀ s : ℂ, 0 < s.re → s ≠ 1 + u' * I → α * α' * qs v s = 1 → H s = 0 := by
  obtain ⟨S₀, hS₀⟩ := h
  refine ⟨S₀, fun S hS a b hv hPa hPb => ?_⟩
  obtain ⟨u, σ₀, hσ, hG⟩ := hS₀ S hS a b hv hPa hPb
  obtain ⟨H', hd', hprod, -, -⟩ := hpatch k (S.erase v) _ (1 + u * I) σ₀ True (by simp) hσ hG
  refine ⟨u, fun H u₂ hd hE s hs hne hz => ?_⟩
  have api := EulerFactorRules.main hq k
  set z : ℂ := α * α' with hzdef
  set E : Pl k → ℂ → ℂ := ModifiedEulerFactor v z fun w => ten (a w) (b w) with hEdef
  have hE1 : IsEuler S E (fun s => H s / (s - 1 - u₂ * I)) := api.congr S _ _ _ _ (fun w hw => by
    have : w ≠ v := fun h => hw (h ▸ hv)
    funext Y; simp only [hEdef, ModifiedEulerFactor, if_neg this]) (fun _ _ => rfl) hE
  have hE2 := api.less (S.erase v) S E _ (Finset.erase_subset v S) hE1
  have hsd : S \ S.erase v = {v} := by
    ext w; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; by_contra h; exact h2 ⟨h, h1⟩
    · rintro rfl; exact ⟨hv, fun h => h.1 rfl⟩
  have hq2 := (hq k).1 v
  have hq0 : (0 : ℝ) < q v := by linarith
  have hqc : (q v : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hqsd : Differentiable ℂ (qs v) := by
    unfold qs; exact (differentiable_id.neg).const_cpow (Or.inl hqc)
  have hnq : ∀ s : ℂ, ‖qs v s‖ = q v ^ (-s.re) := fun s => by
    unfold qs; rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
  set T : ℝ := max (max 2 σ₀) (Real.log (‖z‖ + 1) / Real.log (q v)) with hT
  have hlog : 0 < Real.log (q v) := Real.log_pos (by linarith)
  have hfar : ∀ s : ℂ, T < s.re → H s * (s - (1 + u * I)) = (1 - z * qs v s) * H' s * (s - 1 - u₂ * I) := by
    intro s hs
    have h2 : 2 < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
    have h3 : σ₀ < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
    have h4 : Real.log (‖z‖ + 1) / Real.log (q v) < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have e := (hprod s h3).unique (hE2 s h2)
    rw [hsd] at e
    beta_reduce at e
    rw [Finset.prod_singleton] at e
    have hEv : E v (qs v s) = 1 - z * qs v s := by simp only [hEdef, ModifiedEulerFactor, if_pos]
    rw [hEv] at e
    have hn : ‖z * qs v s‖ < 1 := by
      rw [norm_mul, hnq, Real.rpow_neg hq0.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hq0 _)]
      have : ‖z‖ + 1 < q v ^ s.re := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < ‖z‖ + 1), Real.rpow_def_of_pos hq0]
        apply Real.exp_lt_exp.2
        rwa [div_lt_iff₀ hlog, mul_comm] at h4
      linarith
    have h5 : 1 - z * qs v s ≠ 0 := fun h => by
      have : z * qs v s = 1 := (sub_eq_zero.1 h).symm
      rw [this, norm_one] at hn; exact lt_irrefl _ hn
    have h6 : s - (1 + u * I) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h7 : s - 1 - u₂ * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [div_eq_iff h6] at e
    rw [e]
    have e3 : (1 - z * qs v s) * (H s / (s - 1 - u₂ * I) * (1 - z * qs v s)⁻¹ * (s - (1 + u * I))) * (s - 1 - u₂ * I) =
        H s * (s - (1 + u * I)) * ((1 - z * qs v s) * (1 - z * qs v s)⁻¹) * ((s - 1 - u₂ * I) * (s - 1 - u₂ * I)⁻¹) := by ring
    rw [e3, mul_inv_cancel₀ h5, mul_inv_cancel₀ h7, mul_one, mul_one]
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA1 : AnalyticOnNhd ℂ (fun s => H s * (s - (1 + u * I))) {s : ℂ | 0 < s.re} :=
    (hd.mul (differentiable_id.sub_const _).differentiableOn).analyticOnNhd hopen
  have hA2 : AnalyticOnNhd ℂ (fun s => (1 - z * qs v s) * H' s * (s - 1 - u₂ * I)) {s : ℂ | 0 < s.re} :=
    ((((differentiable_const _).sub ((differentiable_const _).mul hqsd)).differentiableOn.mul hd').mul
      ((differentiable_id.sub_const _).sub_const _).differentiableOn).analyticOnNhd hopen
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) ((le_max_left (2 : ℝ) σ₀).trans (le_max_left _ _))
  have hz0 : ((T + 1 : ℝ) : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp; linarith
  have hev : (fun s => H s * (s - (1 + u * I))) =ᶠ[𝓝 ((T + 1 : ℝ) : ℂ)] fun s => (1 - z * qs v s) * H' s * (s - 1 - u₂ * I) := by
    have : {s : ℂ | T < s.re} ∈ 𝓝 ((T + 1 : ℝ) : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact Filter.eventually_of_mem this hfar
  have hall := hA1.eqOn_of_preconnected_of_eventuallyEq hA2 (convex_halfSpace_re_gt 0).isPreconnected hz0 hev hs
  simp only at hall
  rw [hz, sub_self, zero_mul, zero_mul] at hall
  rcases mul_eq_zero.1 hall with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) hne

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_patch → WhittakerExponentBound.St_r1 → ForcedZeros.ForcedZerosRankAtLeastTwo → ForcedZeros.St_z2 := by
  intro hq hpatch hr1 h2 k _ _ _ _ v c d α α' hR hR'
  have hc := c.pos
  have hd := d.pos
  by_cases h11 : c.n = 1 ∧ d.n = 1
  · refine ⟨∅, fun S _ a b _ _ _ => ⟨0, fun H u _ _ s hs _ hz => ?_⟩⟩
    exfalso
    have a1 := hr1 k v c α h11.1 hR
    have a2 := hr1 k v d α' h11.2 hR'
    have hq2 := (hq k).1 v
    have hq0 : 0 < q v := by linarith
    have hlog : 0 < Real.log (q v) := Real.log_pos (by linarith)
    have hα : α ≠ 0 := hR.1
    have hα' : α' ≠ 0 := hR'.1
    have hn := congrArg norm hz
    have hnq : ‖qs v s‖ = q v ^ (-s.re) := by unfold qs; rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
    rw [norm_mul, norm_mul, hnq, norm_one] at hn
    have hl := congrArg Real.log hn
    rw [Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hα) (norm_ne_zero_iff.2 hα')) (Real.rpow_pos_of_pos hq0 _).ne',
      Real.log_mul (norm_ne_zero_iff.2 hα) (norm_ne_zero_iff.2 hα'), Real.log_rpow hq0, Real.log_one] at hl
    unfold ht at a1 a2
    rw [div_le_iff₀ hlog, zero_mul] at a1 a2
    nlinarith
  · refine core hq hpatch k v c d α α' ?_
    rcases Nat.lt_or_ge c.n d.n with h | h
    · obtain ⟨S₀, hS₀⟩ := h2 k v d c α' α ⟨h.le, by omega⟩ hR' hR
      refine ⟨S₀, fun S hS a b hv hPa hPb => ?_⟩
      have := hS₀ S hS b a hv hPb hPa
      rw [mul_comm α' α] at this
      simpa only [ForcedZeroTensorCommutativity.tensor_comm₅] using this
    · exact h2 k v c d α α' ⟨h, by omega⟩ hR hR'

end GeneralLinearForms.Proofs₂.ForcedZeroTheorem
