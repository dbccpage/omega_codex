import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.NormBounds.IntertwiningDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation
namespace AbsoluteGrothendieck.SenOperatorTraceBound.Ba
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SenOperatorTraceBound
  Filter Topology
noncomputable section

theorem derivativeNaturality_holds (p : ℕ) [Fact p.Prime] : DerivativeNaturalityBoundedMap p := by
  intro I J _ H H1 H2 V V' Th Θ L C hHo h1 h2 hL hTh hV hD hD' u hu j
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [tsum_empty]
  have hC : 0 ≤ C := (norm_nonneg _).trans (hL j (Classical.choice hI))
  have key : ∀ x w, tendstoZeroCofinite p x → hasSenDerivAt p H1 V x w →
      ∑ j', Θ j j' * boundedMatrixOperator p L x j' = boundedMatrixOperator p L (infiniteMatrixMulVec p Th x) j := by
    intro x w hx hd
    have e1 := hD.1 x w hx hd
    have e2 := hD'.1 _ _ (tendsto_cofinite_zero_of_finite p _) (Lop_diff hL hHo h2 hV hx hd)
    rw [← e1, e2]
    exact (tsum_fintype _).symm
  let D : (I → ℂ_[p]) → ℂ_[p] := fun x =>
    ∑ j', Θ j j' * boundedMatrixOperator p L x j' - boundedMatrixOperator p L (infiniteMatrixMulVec p Th x) j
  have hDominant_add : ∀ x y, tendstoZeroCofinite p x → tendstoZeroCofinite p y → D (x + y) = D x + D y := by
    intro x y hx hy
    simp only [D, boundedMatrixOperator_add hL hx hy, op_app_add hTh hx hy,
      boundedMatrixOperator_add hL (op_app_c0 hTh hx).1 (op_app_c0 hTh hy).1, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have hDsmul : ∀ (a : ℂ_[p]) x, D (a • x) = a * D x := by
    intro a x
    simp only [D, boundedMatrixOperator_smul, op_app_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hD0 : D 0 = 0 := by
    have := hDsmul 0 0
    rwa [zero_mul, zero_smul] at this
  have hDsum : ∀ (k : ℕ) (a : Fin k → ℂ_[p]) (uu : Fin k → I → ℂ_[p]), (∀ l, tendstoZeroCofinite p (uu l)) →
      ∀ s : Finset (Fin k), D (∑ l ∈ s, a l • uu l) = ∑ l ∈ s, a l * D (uu l) := by
    intro k a uu hc s
    induction s using Finset.induction_on with
    | empty => simpa using hD0
    | insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.sum_insert hl,
        hDominant_add _ _ (op_c0_smul _ (hc l)) (op_c0_sum s fun l _ => op_c0_smul _ (hc l)),
        hDsmul, ih]
  have hN0 : 0 ≤ matrixSupNorm Th := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
  set K : ℝ := C * ∑ j', ‖Θ j j'‖ + C * matrixSupNorm Th with hK
  have hK0 : 0 ≤ K := add_nonneg (mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (mul_nonneg hC hN0)
  have hDle : ∀ x, tendstoZeroCofinite p x → ‖D x‖ ≤ K * vectorSupNorm p x := by
    intro x hx
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖∑ j', Θ j j' * boundedMatrixOperator p L x j'‖ ≤ C * (∑ j', ‖Θ j j'‖) * vectorSupNorm p x := by
      refine (norm_sum_le _ _).trans ?_
      rw [mul_comm C, mul_assoc, Finset.sum_mul]
      refine Finset.sum_le_sum fun j' _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_boundedMatrixOperator_le hL hC hx j') (norm_nonneg _)
    have h2 : ‖boundedMatrixOperator p L (infiniteMatrixMulVec p Th x) j‖ ≤ C * matrixSupNorm Th * vectorSupNorm p x := by
      have hc := op_app_c0 hTh hx
      refine (norm_boundedMatrixOperator_le hL hC hc.1 j).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hc.2 hC
    calc _ ≤ C * (∑ j', ‖Θ j j'‖) * vectorSupNorm p x + C * matrixSupNorm Th * vectorSupNorm p x :=
          add_le_add h1 h2
      _ = K * vectorSupNorm p x := by rw [hK]; ring
  have hsmall : ∀ ε : ℝ, 0 < ε → ‖D u‖ ≤ K * ε := by
    intro ε hε
    obtain ⟨k, a, uu, huu, hlt⟩ := hD.2 u hu ε hε
    have hsC : tendstoZeroCofinite p (∑ l, a l • uu l) :=
      op_c0_sum _ fun l _ => op_c0_smul _ (huu l).1
    have hs0 : D (∑ l, a l • uu l) = 0 := by
      rw [hDsum k a uu (fun l => (huu l).1)]
      refine Finset.sum_eq_zero fun l _ => ?_
      obtain ⟨w', hw'⟩ := (huu l).2
      have := key _ _ (huu l).1 hw'
      simp only [D, this, sub_self, mul_zero]
    have e : D u = D ((u - ∑ l, a l • uu l) + ∑ l, a l • uu l) := by rw [sub_add_cancel]
    rw [e, hDominant_add _ _ (op_c0_sub hu hsC) hsC, hs0, add_zero]
    exact (hDle _ (op_c0_sub hu hsC)).trans (mul_le_mul_of_nonneg_left hlt.le hK0)
  have hz : ‖D u‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra hc
    push_neg at hc
    have hK1 : 0 < K + 1 := by linarith
    have h3 := hsmall (‖D u‖ / (K + 1)) (div_pos hc hK1)
    have h4 : K * (‖D u‖ / (K + 1)) < ‖D u‖ := by
      rw [← mul_div_assoc, div_lt_iff₀ hK1]
      nlinarith
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end
end AbsoluteGrothendieck.SenOperatorTraceBound.Ba
