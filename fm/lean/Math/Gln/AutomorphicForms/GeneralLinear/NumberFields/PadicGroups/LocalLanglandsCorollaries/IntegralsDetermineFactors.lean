import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.ZetaIntegralIdeal

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct NNReal

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace DeterminedLc
variable {n m : ℕ} {μ : Measure (kv v)} {ψ : AddChar (kv v) ℂ} {δ ϖ : (kv v)ˣ} {β β' γ γ' : Multiset ℂ} {P P' : ℂ → ℂ} {π : Irr v n}
omit [AdeleTopologyProperties K] in
theorem measure (h : WeightedShifting.IsSelfDual μ ψ δ) (c : (kv v)ˣ) : WeightedShifting.IsSelfDual (NNReal.sqrt ‖c.val‖₊ • μ) (ψ.mulShift c.val) (δ / c) := by
  have := h.haar
  have c0 := norm_pos_iff.2 c.ne_zero
  refine ⟨Measure.IsAddHaarMeasure.nnreal_smul _ (by simp), h.small, fun x => h.norm _, fun y => ?_, fun b => ?_⟩
  · simp only [AddChar.mulShift_apply, mul_left_comm c.val, h.ker, Units.val_div_eq_div_val, norm_div, norm_mul, le_div_iff₀' c0]
  · rw [measureReal_nnreal_smul_apply, h.ball, Units.val_div_eq_div_val, norm_div, Real.sqrt_div' _ c0.le, Real.coe_sqrt, coe_nnnorm, div_div_eq_mul_div, mul_div_assoc', mul_comm]
omit [AdeleTopologyProperties K] in
theorem vanish {S : Set (ℂ → ℂ)} (h : Submodule.span ℂ S = laurent v) (s : ℂ) : ∃ F ∈ S, F s ≠ 0 := by
  by_contra! k
  exact one_ne_zero (α := ℂ) (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : ℂ => ℂ) s)) |>.2 k (h.ge Pairs.Locality.one_mem) :)
theorem roots_le {C : Set (GLv v n → ℂ)} (h : quotients μ β C = laurent v) (h' : ∀ Φ ∈ TsF (kv v) n, ∀ c ∈ C, ∃ F, IsZeta μ β' Φ c F) (z : 0 ∉ β) : β ≤ β' := by
  have La := s_laurent K v
  have : ∀ F ∈ quotients μ β C, ∃ F' ∈ laurent v, ∀ s, eulerFactorPolynomial β' (qs v s) * F s = F' s * eulerFactorPolynomial β (qs v s) := fun F hF => by
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨Φ, b, c, d, r⟩ := hF
      obtain ⟨F', r'⟩ := h' Φ b c d
      exact ⟨F', r'.1, fun s => (congrFun (StandardLc.unique (StandardLc.more r β') (add_comm β β' ▸ StandardLc.more r' β)) s).trans (mul_comm _ _)⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add F G _ _ a b =>
      obtain ⟨⟨F', a, a'⟩, G', b, b'⟩ := And.intro a b
      exact ⟨_, add_mem a b, fun s => by simp [mul_add, add_mul, a', b']⟩
    | smul c F _ a =>
      obtain ⟨F', a, a'⟩ := a
      exact ⟨_, Submodule.smul_mem _ c a, fun s => by simp [mul_left_comm, mul_assoc, a']⟩
  obtain ⟨F, m, e⟩ := this 1 (h.ge Pairs.Locality.one_mem)
  exact La.dvd β β' z F m (by simpa using e)
theorem both_le (S : WeightedShifting.IsSelfDual μ ψ δ) (h : π.StandardFactors μ ψ β β' P) (h' : π.StandardFactors μ ψ γ γ' P') (z : 0 ∉ β) (z' : 0 ∉ β') : β ≤ γ ∧ β' ≤ γ' := by
  refine ⟨roots_le h.2.1 (fun Φ b c d => (h'.1 Φ b c d).imp fun _ ⟨_, e, _⟩ => e) z, roots_le h.2.2 (fun Φ b c d => ?_) z'⟩
  obtain ⟨i, e⟩ := (WeightedShifting.testFunctions_of_basic WeightedShifting.s_basic _ μ ψ δ n S π.pos).inversion (fun x => Φ (-x)) ⟨b.1.comp_continuous continuous_neg, b.2.comp_homeomorph (Homeomorph.neg _)⟩
  obtain ⟨_, F, -, k, -⟩ := h'.1 _ i _ d
  refine ⟨F, ?_⟩
  have : fourier μ ψ (WeightedShifting.transform μ ψ fun x => Φ (-x)) = Φ := funext fun x => (e x).trans (congrArg Φ (neg_neg x))
  simpa only [this, inv_inv] using k
theorem standard (S : WeightedShifting.IsSelfDual μ ψ δ) (z : 0 ∉ β + β' + γ + γ') (h : π.StandardFactors μ ψ β β' P) (h' : π.StandardFactors μ ψ γ γ' P') : β = γ ∧ β' = γ' ∧ P = P' := by
  simp only [Multiset.mem_add, not_or] at z
  obtain ⟨b, b'⟩ := both_le S h h' z.1.1.1 z.1.1.2
  obtain ⟨c, c'⟩ := both_le S h' h z.1.2 z.2
  obtain ⟨rfl, rfl⟩ := And.intro (b.antisymm c) (b'.antisymm c')
  refine ⟨rfl, rfl, funext fun s => ?_⟩
  obtain ⟨G, ⟨Φ, i, f, j, r⟩, k⟩ := vanish h.2.1 s
  obtain ⟨_, _, r1, r2, x⟩ := h.1 Φ i f j
  obtain ⟨_, _, r1', r2', x'⟩ := h'.1 Φ i f j
  rw [StandardLc.unique r1 r, StandardLc.unique r2 r2'] at x
  rw [StandardLc.unique r1' r] at x'
  exact mul_right_cancel₀ k ((x s).symm.trans (x' s))
theorem rankin {le : m ≤ n} {σ : Irr v m} (z : 0 ∉ β + β') (h : π.Rankin μ ψ ϖ le σ β P) (h' : π.Rankin μ ψ ϖ le σ β' P') : β = β' ∧ P = P' := by
  simp only [Multiset.mem_add, not_or] at z
  have u {β} {A : GLv v m → ℂ} {F F'} (h : Pairs.IsRatio μ ϖ n β A F) (h' : Pairs.IsRatio μ ϖ n β A F') : F = F' :=
    (s_laurent K v).same 0 _ h.1 _ h'.1 fun s hs => (h.2.2 s hs).trans (h'.2.2 s hs).symm
  obtain ⟨⟨e, c, h⟩, e', c', h'⟩ := And.intro h h'
  have := σ.nontrivial
  obtain rfl : e = e' := smul_left_injective ℂ one_ne_zero (c.symm.trans c')
  obtain rfl : β = β' := le_antisymm (Pairs.Locality.roots_le h h' z.1) (Pairs.Locality.roots_le h' h z.2)
  have e0 : e ≠ 0 := fun i => ((Group.isUnit (-1)).map σ.ρ).ne_zero (by rw [c, i, zero_smul])
  refine ⟨rfl, funext fun s => ?_⟩
  obtain ⟨G, ⟨d, hd, r⟩, k⟩ := vanish h.left s
  obtain ⟨_, _, r1, r2, x⟩ := h.equation d hd
  obtain ⟨_, _, r1', r2', x'⟩ := h'.equation d hd
  rw [u r1 r, u r2 r2'] at x
  rw [u r1' r] at x'
  exact mul_left_cancel₀ (pow_ne_zero _ e0) (mul_right_cancel₀ k ((x s).symm.trans (x' s)))
end DeterminedLc

end GeneralLinearForms.LocalBijection
