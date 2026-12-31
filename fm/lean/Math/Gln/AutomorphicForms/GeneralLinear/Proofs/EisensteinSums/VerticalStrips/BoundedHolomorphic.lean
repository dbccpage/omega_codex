import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.BlockTriangularOrbits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.VerticalStripInterpolation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums

def IsBoundedHolomorphicOnStrip (R : ℝ) (H : ℂ → ℂ) : Prop := DiffContOnCl ℂ H {z | |z.re| < R} ∧ ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖H z‖ ≤ B

variable {R : ℝ}
theorem IsBoundedHolomorphicOnStrip.of {H : ℂ → ℂ} (h : Differentiable ℂ H) (hb : ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖H z‖ ≤ B) : IsBoundedHolomorphicOnStrip R H := ⟨h.diffContOnCl, hb⟩
theorem IsBoundedHolomorphicOnStrip.const (c : ℂ) : IsBoundedHolomorphicOnStrip R fun _ => c := IsBoundedHolomorphicOnStrip.of (differentiable_const c) ⟨‖c‖, fun _ _ => le_rfl⟩
theorem IsBoundedHolomorphicOnStrip.add {H H' : ℂ → ℂ} (h : IsBoundedHolomorphicOnStrip R H) (h' : IsBoundedHolomorphicOnStrip R H') : IsBoundedHolomorphicOnStrip R fun z => H z + H' z := by
  obtain ⟨B, hB⟩ := h.2
  obtain ⟨B', hB'⟩ := h'.2
  exact ⟨h.1.add h'.1, B + B', fun z hz => (norm_add_le _ _).trans (add_le_add (hB z hz) (hB' z hz))⟩
theorem IsBoundedHolomorphicOnStrip.sub {H H' : ℂ → ℂ} (h : IsBoundedHolomorphicOnStrip R H) (h' : IsBoundedHolomorphicOnStrip R H') : IsBoundedHolomorphicOnStrip R fun z => H z - H' z := by
  obtain ⟨B, hB⟩ := h.2
  obtain ⟨B', hB'⟩ := h'.2
  exact ⟨h.1.sub h'.1, B + B', fun z hz => (norm_sub_le _ _).trans (add_le_add (hB z hz) (hB' z hz))⟩
theorem IsBoundedHolomorphicOnStrip.mul {H H' : ℂ → ℂ} (h : IsBoundedHolomorphicOnStrip R H) (h' : IsBoundedHolomorphicOnStrip R H') : IsBoundedHolomorphicOnStrip R fun z => H z * H' z := by
  obtain ⟨B, hB⟩ := h.2
  obtain ⟨B', hB'⟩ := h'.2
  refine ⟨h.1.smul h'.1, B * B', fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB z hz) (hB' z hz) (norm_nonneg _) ((norm_nonneg _).trans (hB z hz))
theorem IsBoundedHolomorphicOnStrip.pow {H : ℂ → ℂ} (h : IsBoundedHolomorphicOnStrip R H) (n : ℕ) : IsBoundedHolomorphicOnStrip R fun z => H z ^ n := by
  induction n with
  | zero => simpa using IsBoundedHolomorphicOnStrip.const (R := R) 1
  | succ n ih => simpa [pow_succ] using ih.mul h
theorem IsBoundedHolomorphicOnStrip.sum {X : Type} (s : Finset X) (H : X → ℂ → ℂ) (h : ∀ x ∈ s, IsBoundedHolomorphicOnStrip R (H x)) : IsBoundedHolomorphicOnStrip R fun z => ∑ x ∈ s, H x z := by
  induction s using Finset.induction_on with
  | empty => simpa using IsBoundedHolomorphicOnStrip.const (R := R) 0
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem bd3 (h3 : St_3l) (hR : 0 < R) {H : ℂ → ℂ} (h : IsBoundedHolomorphicOnStrip R H) (C : ℝ) (hl : ∀ z : ℂ, |z.re| = R → ‖H z‖ ≤ C) : ∀ z : ℂ, |z.re| ≤ R → ‖H z‖ ≤ C := by
  obtain ⟨B, hB⟩ := h.2
  exact h3 H R C hR h.1 ⟨B, fun z hz => hB z hz.le⟩ hl
theorem eq0 (h3 : St_3l) (hR : 0 < R) {H : ℂ → ℂ} (h : IsBoundedHolomorphicOnStrip R H) (hl : ∀ z : ℂ, |z.re| = R → H z = 0) : H 0 = 0 := by
  have := bd3 h3 hR h 0 (fun z hz => by rw [hl z hz, norm_zero]) 0 (by simpa using hR.le)
  exact norm_le_zero_iff.1 this

theorem stripBounded_cpow (q : ℝ) (hq : 1 ≤ q) : IsBoundedHolomorphicOnStrip R fun z => (q : ℂ) ^ z := by
  have h0 : 0 < q := lt_of_lt_of_le one_pos hq
  refine IsBoundedHolomorphicOnStrip.of (differentiable_id.const_cpow (Or.inl (by exact_mod_cast h0.ne'))) ⟨q ^ R, fun z hz => ?_⟩
  rw [Complex.norm_cpow_eq_rpow_re_of_pos h0]
  exact Real.rpow_le_rpow_of_exponent_le hq (le_of_abs_le hz)
theorem stripBounded_exp (e : ℝ) : IsBoundedHolomorphicOnStrip R fun z => exp (-z * e) := by
  refine IsBoundedHolomorphicOnStrip.of (by fun_prop) ⟨Real.exp (R * |e|), fun z hz => ?_⟩
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have : (-z * (e : ℂ)).re = -z.re * e := by simp
  rw [this]
  calc -z.re * e ≤ |-z.re * e| := le_abs_self _
    _ = |z.re| * |e| := by rw [abs_mul, abs_neg]
    _ ≤ R * |e| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
theorem SG_esymm_add_map_mul_cpow (q : ℝ) (hq : 1 ≤ q) (A B : Multiset ℂ) (j : ℕ) : IsBoundedHolomorphicOnStrip R fun z => (A + B.map (· * (q : ℂ) ^ z)).esymm j := by
  simp only [GeneralLinearForms.Proofs₂.SectionSatakeParameters.esymm_add, GeneralLinearForms.Proofs₂.SectionSatakeParameters.esymm_sc]
  exact IsBoundedHolomorphicOnStrip.sum _ _ fun p _ => (IsBoundedHolomorphicOnStrip.const _).mul (((stripBounded_cpow q hq).pow _).mul (IsBoundedHolomorphicOnStrip.const _))

end GeneralLinearForms.Proofs₂.VerticalStripInterpolation
