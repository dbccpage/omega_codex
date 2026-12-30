import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.IdeleRepresentative
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem rel_one_divisor_eq_and_sub_mem (d : AD l ka K) (hpi : ∀ V, B.IsUnif V (d.pi V : K)) {D D' : B.HDiv ka K}
    {ξ ξ' : B.HPlace ka K → K} (h : Rel d 1 D ξ D' ξ') : D = D' ∧ ξ - ξ' ∈ PadicSections.K.RrA D := by
  have hV : ∀ V : B.HPlace ka K, D V = D' V ∧
      V.1.valuation (ξ V - ξ' V) ≤ V.1.valuation (d.pi V : K) ^ (-(D V)) := by
    intro V
    obtain ⟨c, hc⟩ := h V
    set π : K := (d.pi V : K) with hπ
    have h0 : π ≠ 0 := Units.ne_zero _
    have hv0 : V.1.valuation π ≠ 0 := by simp [h0]
    have key : ((c : K)) • (ballTriangularMatrixInv d D' ξ' V * 1 * ballTriangularMatrix d D ξ V) =
        !![(c : K) * (π ^ (D' V) * π ^ (-(D V))), (c : K) * (π ^ (D' V) * (ξ V - ξ' V));
          0, (c : K)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ballTriangularMatrix, ballTriangularMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, ← hπ] <;> ring
    rw [key] at hc
    have h11 : V.1.valuation (c : K) ≤ 1 := (V.1.valuation_le_one_iff _).2 (hc.1 1 1)
    have h00 : V.1.valuation ((c : K) * (π ^ (D' V) * π ^ (-(D V)))) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (hc.1 0 0)
    have h01 : V.1.valuation ((c : K) * (π ^ (D' V) * (ξ V - ξ' V))) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (hc.1 0 1)
    have hdet := hc.2
    simp only [Matrix.det_fin_two_of, mul_zero, sub_zero, map_mul] at hdet
    have hw : V.1.valuation (c : K) = 1 := by
      apply le_antisymm h11
      have e : V.1.valuation (c : K) * (V.1.valuation (π ^ (D' V)) *
          V.1.valuation (π ^ (-(D V)))) ≤ 1 := by simpa [map_mul] using h00
      calc (1 : _) = V.1.valuation (c : K) * (V.1.valuation (π ^ (D' V)) *
            V.1.valuation (π ^ (-(D V)))) * V.1.valuation (c : K) := hdet.symm
        _ ≤ 1 * V.1.valuation (c : K) := by gcongr
        _ = _ := one_mul _
    rw [hw, one_mul, mul_one, map_zpow₀, map_zpow₀, ← zpow_add₀ hv0] at hdet
    have hD : D' V + -(D V) = 0 := by
      have := zpow_right_injective₀ (zero_lt_iff.2 hv0) (ne_of_lt (hpi V).1)
        (hdet.trans (zpow_zero _).symm)
      exact this
    refine ⟨by omega, ?_⟩
    rw [map_mul, map_mul, hw, one_mul, map_zpow₀] at h01
    have e2 : V.1.valuation (ξ V - ξ' V) =
        V.1.valuation π ^ (-(D' V)) * (V.1.valuation π ^ (D' V) * V.1.valuation (ξ V - ξ' V)) := by
      rw [← mul_assoc, ← zpow_add₀ hv0, neg_add_cancel, zpow_zero, one_mul]
    rw [e2, show D V = D' V by omega]
    calc V.1.valuation π ^ (-(D' V)) * (V.1.valuation π ^ (D' V) * V.1.valuation (ξ V - ξ' V))
        ≤ V.1.valuation π ^ (-(D' V)) * 1 := by gcongr
      _ = _ := mul_one _
  refine ⟨Finsupp.ext fun V => (hV V).1, fun V t ht => ?_⟩
  rw [valuation_eq_of_isUnif₁₅ ht (hpi V)]
  exact (hV V).2

end FunctionFieldLFunctionRoots
end G
end PadicSections
