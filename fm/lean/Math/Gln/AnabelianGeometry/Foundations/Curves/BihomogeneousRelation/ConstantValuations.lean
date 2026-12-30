import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.FiniteSupport

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]

theorem hPlace_valuation_algebraMap_le_one (P : HPlace k K₁) (a : k) : P.1.valuation (algebraMap k K₁ a) ≤ 1 :=
  (P.1.valuation_le_one_iff _).2 (P.2.1 a)

theorem hPlace_valuation_algebraMap_eq_one (P : HPlace k K₁) {a : k} (ha : a ≠ 0) :
    P.1.valuation (algebraMap k K₁ a) = 1 := by
  apply le_antisymm (hPlace_valuation_algebraMap_le_one P a)
  have h1 := hPlace_valuation_algebraMap_le_one P a⁻¹
  have h2 : P.1.valuation (algebraMap k K₁ a) * P.1.valuation (algebraMap k K₁ a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  calc (1 : ValuationSubring.ValueGroup P.1) = _ := h2.symm
    _ ≤ _ := mul_le_of_le_one_right' h1

theorem valuation_eval_constants_le {σ : Type} [Fintype σ] (P : HPlace k K₁) (x : σ → k)
    (p : MvPolynomial σ K₁) {g : ValuationSubring.ValueGroup P.1}
    (hp : ∀ d, P.1.valuation (p.coeff d) ≤ g) :
    P.1.valuation (MvPolynomial.eval (fun i => algebraMap k K₁ (x i)) p) ≤ g := by
  rw [MvPolynomial.eval_eq']
  apply Valuation.map_sum_le
  intro d _
  rw [map_mul]
  refine (mul_le_of_le_one_right' ?_).trans (hp d)
  rw [map_prod]
  apply Finset.prod_le_one'
  intro i _
  rw [map_pow]
  exact pow_le_one' (hPlace_valuation_algebraMap_le_one P (x i)) _

theorem valuation_eval_constants_lt {σ : Type} [Fintype σ] (P : HPlace k K₁) (x : σ → k)
    (p : MvPolynomial σ K₁) {g : ValuationSubring.ValueGroup P.1} (hg : g ≠ 0)
    (hp : ∀ d, P.1.valuation (p.coeff d) < g) :
    P.1.valuation (MvPolynomial.eval (fun i => algebraMap k K₁ (x i)) p) < g := by
  rw [MvPolynomial.eval_eq']
  apply Valuation.map_sum_lt _ hg
  intro d _
  rw [map_mul]
  refine (mul_le_of_le_one_right' ?_).trans_lt (hp d)
  rw [map_prod]
  apply Finset.prod_le_one'
  intro i _
  rw [map_pow]
  exact pow_le_one' (hPlace_valuation_algebraMap_le_one P (x i)) _

theorem eval_algebraMap_map_eq_algebraMap_eval {σ : Type} (x : σ → k) (hb : MvPolynomial σ k) :
    MvPolynomial.eval (fun i => algebraMap k K₁ (x i)) (MvPolynomial.map (algebraMap k K₁) hb) =
      algebraMap k K₁ (MvPolynomial.eval x hb) := by
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  have := MvPolynomial.aeval_algebraMap_apply (R := k) (A := k) (B := K₁) x hb
  rw [← MvPolynomial.coe_aeval_eq_eval]
  exact this

theorem valuation_eval_sub_eval_reduction_lt_one {σ : Type} [Fintype σ] (P : HPlace k K₁) (x : σ → k)
    (h : MvPolynomial σ K₁) (hb : MvPolynomial σ k) (hr : ∀ d, VValAt P (h.coeff d) (hb.coeff d)) :
    P.1.valuation (MvPolynomial.eval (fun i => algebraMap k K₁ (x i)) h -
      algebraMap k K₁ (MvPolynomial.eval x hb)) < 1 := by
  rw [← eval_algebraMap_map_eq_algebraMap_eval, ← map_sub]
  apply valuation_eval_constants_lt P x _ one_ne_zero
  intro d
  rw [CompatibilityTheory.MvPolynomial.coeff_sub, CompatibilityTheory.MvPolynomial.coeff_map]
  exact hr d

theorem finite_places_coeff_not_integral {σ : Type} [IsAlgClosed k] (hF : IsFunField k K₁) (p : MvPolynomial σ K₁) :
    {P : HPlace k K₁ | ¬ ∀ d, P.1.valuation (p.coeff d) ≤ 1}.Finite := by
  classical
  refine (p.support.finite_toSet.biUnion fun d hd =>
    PadicSections.Y.finite_places_valuation_ne_one_of_algClosed hF (MvPolynomial.mem_support_iff.1 (Finset.mem_coe.1 hd))).subset ?_
  intro P hP
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hP
  obtain ⟨d, hd⟩ := hP
  have h0 : p.coeff d ≠ 0 := fun h => by
    rw [h, map_zero] at hd
    exact not_lt.2 zero_le hd
  simp only [Set.mem_iUnion]
  exact ⟨d, Finset.mem_coe.2 (MvPolynomial.mem_support_iff.2 h0), hd.ne'⟩

end G
end PadicSections

end
