import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzeroToPoints

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem pointsOfEvaluatedDet_holds : PointsOfEvaluatedDet := by
  intro hpb k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd b c gb a hD u ah hc z val hzB hzu hdet
    f hf w hw
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨c0, μ, hfμ⟩ := hD.2.2.2.2.1 f hf
  have hroot : ∀ x : k, ∃ y : k, y ^ p = x := fun x => IsAlgClosed.exists_pow_nat_eq x hp0
  choose rt hrt using hroot
  set lam : Fin g × Fin (p - 1) → k := fun r => rt (μ r) with hlam
  let s0 : Fin p := ⟨0, hp0⟩
  let e : Fin p → k := fun s => if s = s0 then rt c0 else 0
  let W : Fin p → F := fun s => algebraMap k F (e s) + ∑ r, algebraMap k F (lam r) * u r s
  have hWp : ∀ s, W s ^ p = algebraMap k F (if s = s0 then c0 else 0) +
      ∑ r, algebraMap k F (μ r) * u r s ^ p := by
    intro s
    simp only [W, add_pow_char, sum_pow_char, mul_pow, ← map_pow, e, lam, hrt]
    congr 2
    split_ifs <;> simp [hrt, zero_pow hp.ne_zero]
  have hW : IsPBasisExpansion p t f W := by
    unfold IsPBasisExpansion
    simp only [hWp, add_mul, Finset.sum_add_distrib]
    rw [hfμ]
    congr 1
    · rw [Finset.sum_eq_single s0 (fun s _ hs => by simp [hs]) (by simp)]
      simp [s0]
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show gb r = _ from hc.1 r, Algebra.smul_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
  have hwW : w = W := (hpb k F p hF t htd f).unique hw hW
  subst hwW
  have hmax : ∀ j x, x ∈ (z j).max ↔ (z j).1.valuation x < 1 := fun _ _ => Iff.rfl
  refine ⟨fun s j => ?_, fun hall => ?_⟩
  · rw [ValuationSubring.valuation_le_one_iff]
    exact add_mem ((z j).2.1 _) (sum_mem fun r _ => mul_mem ((z j).2.1 _)
      ((ValuationSubring.valuation_le_one_iff _ _).1 (hzu r j s).1))
  have key : ∀ (j : Fin g) (s : Fin (p - 1)), ∑ r, lam r * val r j (FinPredSucc s) = 0 := by
    intro j s
    by_contra hS
    have hs' : FinPredSucc s ≠ s0 := by
      intro h
      have := congrArg Fin.val h
      simp [FinPredSucc, s0] at this
    have h1 : W (FinPredSucc s) ∈ (z j).max := (hmax j _).2 (hall j (FinPredSucc s) (by simp [FinPredSucc]))
    have h2 : W (FinPredSucc s) - algebraMap k F (∑ r, lam r * val r j (FinPredSucc s)) ∈ (z j).max := by
      have : W (FinPredSucc s) - algebraMap k F (∑ r, lam r * val r j (FinPredSucc s)) =
          ∑ r, lam r • (u r (FinPredSucc s) - algebraMap k F (val r j (FinPredSucc s))) := by
        simp only [W, e, if_neg hs', map_zero, zero_add, map_sum, map_mul, ← Finset.sum_sub_distrib,
          Algebra.smul_def, mul_sub]
      rw [this]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ((hzu r j _).2)
    have h3 := Submodule.sub_mem _ h1 h2
    rw [sub_sub_cancel, hmax] at h3
    set S := ∑ r, lam r * val r j (FinPredSucc s)
    have hinv : (z j).1.valuation (algebraMap k F S⁻¹) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 ((z j).2.1 _)
    have hone : (z j).1.valuation (algebraMap k F S * algebraMap k F S⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hS, map_one, map_one]
    rw [map_mul] at hone
    exact absurd hone (ne_of_lt ((mul_le_of_le_one_right' hinv).trans_lt h3))
  have hv : Matrix.vecMul lam (Matrix.of fun (r js : Fin g × Fin (p - 1)) => val r js.1 (FinPredSucc js.2)) = 0 := by
    funext js
    simpa [Matrix.vecMul, dotProduct] using key js.1 js.2
  have hl0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  have hμ : μ = 0 := by
    funext r
    rw [← hrt (μ r)]
    have := congrFun hl0 r
    simp only [lam, Pi.zero_apply] at this
    simp [this, zero_pow hp.ne_zero]
  exact ⟨c0, by rw [hfμ, hμ]; simp⟩

end G
end PadicSections

end
