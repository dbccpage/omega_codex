import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.OperatorUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeafActionProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SpectralNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.VariableRenaming
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

theorem leaf_operator_rank_zero {p : ℕ} [Fact p.Prime] {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
    (Y : leafFunctionData S L) {e : ℕ} (hg : S.g = 1 + e) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin 0) (Fin 0) (padicIntMvPowerSeries p (1 + e))) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (T : Matrix (Fin 0) (Fin 0) S.PS) (n1 : ℕ) (c : ℝ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) ∧
      (∀ σ ∈ H, (U σ).map (padicSeriesToLeafSeries hg) * T.map (Y.act σ) =
        ((U σ).map (padicSeriesToLeafSeries hg)).map (fun f => Y.sF * Y.ds f) + T * (U σ).map (padicSeriesToLeafSeries hg)) ∧
      L.n0 ≤ n1 ∧
      (∀ n, n1 ≤ n → ∀ i j, S.snorm (Y.jt n (T i j)) ≤ (p : ℝ) ^ ((n : ℝ) + c)) ∧
      ∀ n : ℕ, isSenOperatorAtRadius₃ Y (torsionPointRadius p n) H (fun σ => (U σ).map (padicSeriesToLeafSeries hg)) T := by
  refine ⟨H0, 0, L.n0, 0, hH0, le_rfl, fun _ _ i => i.elim0, fun _ _ => Subsingleton.elim _ _,
    le_rfl, fun _ _ i => i.elim0, fun n => ⟨?_, ?_⟩⟩
  · intro v w _
    funext i
    exact i.elim0
  · intro v _ ε hε
    refine ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩
    simp only [vectorGaussNorm, Real.iSup_of_isEmpty]
    exact hε

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
