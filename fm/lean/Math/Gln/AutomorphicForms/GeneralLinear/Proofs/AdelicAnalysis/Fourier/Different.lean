import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicFourierDifferent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem tr_mix (x : k) : Algebra.trace ℝ (EE k) (mixedEmbedding k x) = ((Algebra.trace ℚ k x : ℚ) : ℝ) := by
  rw [Algebra.trace_eq_matrix_trace (mixedEmbedding.latticeBasis k), Algebra.trace_eq_matrix_trace (integralBasis k)]
  simp only [Matrix.trace, diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mixedEmbedding.latticeBasis_apply, ← map_mul,
    mixedEmbedding.latticeBasis_repr_apply]
  push_cast
  rfl

theorem den : ∃ a : 𝓞 k, a ≠ 0 ∧ ∀ ξ : k, (∀ o : 𝓞 k, ∃ n : ℤ, Algebra.trace ℚ k (ξ * o) = n) → ∃ b : 𝓞 k, (b : k) = a * ξ := by
  obtain ⟨a, ha, h⟩ := (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 k)) k)).2
  refine ⟨a, nonZeroDivisors.ne_zero ha, fun ξ hξ => ?_⟩
  have hm : ξ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 k)) k) := by
    rw [FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal (nonZeroDivisors (𝓞 k)) k) ≠ 0)]
    intro c hc
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hc
    obtain ⟨n, hn⟩ := hξ o
    exact ⟨n, by rw [Algebra.traceForm_apply]; exact hn.symm⟩
  obtain ⟨b, hb⟩ := h ξ hm
  exact ⟨b, by rw [Algebra.smul_def] at hb; exact hb⟩

theorem integralAdele_neg {x : Ad k} (h : IsIntegralAdele₂ x) : IsIntegralAdele₂ (-x) := fun v => by rw [map_neg, norm_neg]; exact h v
theorem integralAdele_mul₃ {x y : Ad k} (h : IsIntegralAdele₂ x) (h' : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x * y) := fun v => by
  rw [map_mul, norm_mul]; exact mul_le_one₀ (h v) (norm_nonneg _) (h' v)

theorem mul_ev (hb : AdeleComponentProperties k) (v : Pl k) (d : Ad k) (z : v.adicCompletion k) : d * ev v z = ev v (pv v d * z) := by
  refine hb.ext _ _ ?_ fun w => ?_
  · rw [map_mul, (hb.ev v z).1, (hb.ev v _).1, mul_zero]
  · by_cases h : w = v
    · subst h; rw [map_mul, (hb.ev w z).2.1, (hb.ev w _).2.1]
    · rw [map_mul, (hb.ev v z).2.2 w h, (hb.ev v _).2.2 w h, mul_zero]

theorem key (hb : AdeleComponentProperties k) (hs : ∀ x : Ad k, ∃! ξ : k, algebraMap k _ ξ + x ∈ D0 k)
    (hp : (∀ x y : Ad k, psi (x + y) = psi x * psi y) ∧ (∀ ξ : k, psi (algebraMap k (Ad k) ξ) = 1) ∧
      ∀ x : Ad k, IsIntegralAdele₂ x → psi x = ee (pinf x))
    {a : 𝓞 k} (ha : ∀ ξ : k, (∀ o : 𝓞 k, ∃ n : ℤ, Algebra.trace ℚ k (ξ * o) = n) → ∃ b : 𝓞 k, (b : k) = a * ξ)
    (v : Pl k) (z : v.adicCompletion k) (hz : ∀ x, ‖x‖ ≤ 1 → psi (ev v (z * x)) = 1) :
    ‖algebraMap k (v.adicCompletion k) a * z‖ ≤ 1 := by
  obtain ⟨ξ, hξ, -⟩ := hs (-(ev v z))
  have h1 : IsIntegralAdele₂ (algebraMap k (Ad k) ξ + -(ev v z)) := hξ.2
  have hO : ∀ o : 𝓞 k, IsIntegralAdele₂ (algebraMap k (Ad k) o) := fun o => ((hb.alg o).2.2).2 ⟨o, rfl⟩
  have hO' : ∀ o : 𝓞 k, ‖algebraMap k (v.adicCompletion k) o‖ ≤ 1 := fun o => by
    have := hO o v; rwa [(hb.alg o).2.1 v] at this
  obtain ⟨b, hb'⟩ := ha ξ fun o => by
    have e1 := hz _ (hO' o)
    have e2 : ev v (z * algebraMap k _ (o : k)) =
        -((algebraMap k (Ad k) ξ + -(ev v z)) * algebraMap k (Ad k) o) + algebraMap k (Ad k) (ξ * o) := by
      have := mul_ev hb v (algebraMap k (Ad k) o) z
      rw [(hb.alg o).2.1 v] at this
      rw [mul_comm z, ← this, map_mul]; ring
    rw [e2, hp.1, hp.2.1, mul_one, hp.2.2 _ (integralAdele_neg (integralAdele_mul₃ h1 (hO o)))] at e1
    have e3 : pinf (-((algebraMap k (Ad k) ξ + -(ev v z)) * algebraMap k (Ad k) o)) = - mixedEmbedding k (ξ * o) := by
      simp only [map_neg, map_mul, map_add, (hb.alg _).1, (hb.ev v z).1, neg_zero, add_zero]
    rw [e3, ee, map_neg, tr_mix, Complex.exp_eq_one_iff] at e1
    obtain ⟨n, hn⟩ := e1
    refine ⟨-n, ?_⟩
    have h0 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h2 : ((Algebra.trace ℚ k (ξ * o) : ℚ) : ℂ) = ((-n : ℤ) : ℂ) := by
      apply mul_left_cancel₀ h0
      push_cast at hn ⊢
      linear_combination -hn
    exact_mod_cast h2
  have h3 := h1 v
  rw [map_add, map_neg, (hb.alg ξ).2.1 v, (hb.ev v z).2.1] at h3
  have e : algebraMap k (v.adicCompletion k) a * z = algebraMap k (v.adicCompletion k) b +
      -(algebraMap k (v.adicCompletion k) a * (algebraMap k (v.adicCompletion k) ξ + -z)) := by
    rw [hb', map_mul]; ring
  rw [e]
  refine (((hb.nrm v _).2.2 _).2).trans (max_le (hO' b) ?_)
  rw [norm_neg, norm_mul]
  exact mul_le_one₀ (hO' a) (norm_nonneg _) h3

theorem gen (hb : AdeleComponentProperties k) (v : Pl k) (C : v.adicCompletion k → Prop) (h1 : C 1) {c : v.adicCompletion k} (hc : c ≠ 0)
    (hC : ∀ z, C z → ‖c * z‖ ≤ 1) : ∃ z0, C z0 ∧ ∀ z, C z → ‖z‖ ≤ ‖z0‖ := by
  have hv : ∀ x : v.adicCompletion k, x ≠ 0 → Valued.v x = WithZero.exp (Valued.v x).log := fun x hx =>
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm
  obtain ⟨j0, ⟨z0, hz0, hj0⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun j => ∃ z, C z ∧ Valued.v z = WithZero.exp j)
    ⟨-(Valued.v c).log, fun j ⟨z, hz, hj⟩ => by
      have := hC z hz
      rw [← norm_one (α := v.adicCompletion k), ((hb.nrm v _).2.2 _).1, map_mul, map_one, hj, hv c hc, ← WithZero.exp_add,
        ← WithZero.exp_zero, WithZero.exp_le_exp] at this
      linarith⟩ ⟨0, 1, h1, by rw [map_one, WithZero.exp_zero]⟩
  refine ⟨z0, hz0, fun z hz => ?_⟩
  by_cases h : z = 0
  · rw [h, norm_zero]; exact norm_nonneg _
  · rw [((hb.nrm v _).2.2 _).1, hj0, hv z h, WithZero.exp_le_exp]
    exact hmax _ ⟨z, hz, hv z h⟩

theorem main : NumberFieldPlaces.St_q1 → St_bas → St_sa → St_psi → St_dif := by
  intro _ hB hS hP k _ _
  have hb := hB k
  obtain ⟨a, ha0, ha⟩ := den (k := k)
  have hp := hP k
  have hk := fun v z => key hb (hS k).1 ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2⟩ ha v z
  have hav : ∀ v : Pl k, algebraMap k (v.adicCompletion k) a ≠ 0 := fun v => by
    rw [map_ne_zero]; exact_mod_cast ha0
  have h1 : ∀ v : Pl k, ∀ x : v.adicCompletion k, ‖x‖ ≤ 1 → psi (ev v ((1 : v.adicCompletion k) * x)) = 1 := fun v x hx => by
    rw [one_mul, hp.2.2.2.2, (hb.ev v x).1, ee, map_zero]; · simp
    intro w
    by_cases h : w = v
    · subst h; rw [(hb.ev w x).2.1]; exact hx
    · rw [(hb.ev v x).2.2 w h, norm_zero]; exact zero_le_one
  choose z hzC hzm using fun v => gen hb v (fun z => ∀ x, ‖x‖ ≤ 1 → psi (ev v (z * x)) = 1) (h1 v) (hav v) (hk v)
  have hz1 : ∀ v, 1 ≤ ‖z v‖ := fun v => by simpa using hzm v 1 (h1 v)
  have hz0 : ∀ v, z v ≠ 0 := fun v h => by have := hz1 v; rw [h, norm_zero] at this; linarith
  have hae : ∀ᶠ v in cofinite, ‖z v‖ ≤ 1 := by
    filter_upwards [hb.ae (algebraMap k _ (a : k)⁻¹)] with v hv
    rw [(hb.alg _).2.1 v, map_inv₀, norm_inv] at hv
    have h2 := hk v (z v) (hzC v)
    rw [norm_mul] at h2
    have hpos : 0 < ‖algebraMap k (v.adicCompletion k) a‖ := norm_pos_iff.2 (hav v)
    have h3 : 1 ≤ ‖algebraMap k (v.adicCompletion k) a‖ := (inv_le_one₀ hpos).1 hv
    nlinarith [norm_nonneg (z v)]
  obtain ⟨d, hd1, hd2⟩ := hb.ex 1 z hae
  obtain ⟨d', hd1', hd2'⟩ := hb.ex 1 (fun v => (z v)⁻¹) (Eventually.of_forall fun v => by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hz1 v))
  have hdd : d * d' = 1 := hb.ext _ _ (by simp [hd1, hd1']) (fun v => by simp [hd2, hd2', hz0 v])
  refine ⟨⟨d, d', hdd, by rw [mul_comm]; exact hdd⟩, hd1, fun v => ?_, fun v y => ?_⟩
  · show ‖pv v d'‖ ≤ 1
    rw [hd2', norm_inv]; exact inv_le_one_of_one_le₀ (hz1 v)
  · show (∀ x, ‖x‖ ≤ 1 → psi (d * ev v (y * x)) = 1) ↔ ‖y‖ ≤ 1
    simp only [mul_ev hb, hd2, ← mul_assoc]
    constructor
    · intro h
      have := hzm v _ h
      rw [norm_mul] at this
      have hpos : 0 < ‖z v‖ := norm_pos_iff.2 (hz0 v)
      nlinarith
    · intro hy x hx
      rw [mul_assoc]
      refine hzC v _ ?_
      rw [norm_mul]; exact mul_le_one₀ hy (norm_nonneg _) hx

end GeneralLinearForms.Proofs₂.AdelicFourierDifferent
