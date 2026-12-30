import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.TateAlgebraIsomorphism

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem sharpRootEpsilonSubOne_norm (hp3 : 3 ≤ p) (n : ℕ) : ‖sharpRootEpsilonSubOne p (by omega) n‖ = torsionPointRadius p n :=
  AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_sharpRadiusElement_eps_eq_rho _ n

theorem sharpRootEpsilonSubOne_ne (hp3 : 3 ≤ p) (n : ℕ) : sharpRootEpsilonSubOne p (by omega) n ≠ 0 := by
  intro h
  have h1 := sharpRootEpsilonSubOne_norm p hp3 n
  rw [h, norm_zero] at h1
  have h2 : 0 < torsionPointRadius p n := by
    unfold torsionPointRadius
    exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  linarith

theorem senMatrixSeries_eq {h R : ℕ} (c : ℂ_[p])
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (i j : Fin R) :
    senMatrixSeries p c Th i j = sequenceToTateSeries c (fun x => Th x (j, 0)) i := rfl

theorem senMatrix_mem_tateAlgebra_gaussNorm_le : senMatrixGaussNormBound p := by
  intro hp3 h R n Th hTh i j
  have hc := sharpRootEpsilonSubOne_ne p hp3 n
  have hcn := sharpRootEpsilonSubOne_norm p hp3 n
  have hC0 : tendstoZeroCofinite p (fun x => Th x (j, 0)) := hTh.2 (j, 0)
  rw [senMatrixSeries_eq]
  refine ⟨?_, ?_⟩
  · have := sequenceToTateSeries_mem _ hc hC0 i
    rwa [hcn] at this
  · have := sequenceToTateSeries_gauss _ hc (fun x => Th x (j, 0)) i
    rw [hcn] at this
    rw [this]
    obtain ⟨C, hC⟩ := hTh.1
    have hb : ∀ x, BddAbove (Set.range fun y => ‖Th x y‖) := fun x =>
      ⟨C, by rintro _ ⟨y, rfl⟩; exact hC x y⟩
    have hb2 : BddAbove (Set.range fun x => ⨆ y, ‖Th x y‖) :=
      ⟨C, by
        rintro _ ⟨x, rfl⟩
        haveI : Nonempty (Fin R × (Fin h →₀ ℕ)) := ⟨x⟩
        exact ciSup_le fun y => hC x y⟩
    have hne : Nonempty (Fin h →₀ ℕ) := ⟨0⟩
    refine ciSup_le fun M => ?_
    unfold matrixSupNorm
    exact (le_ciSup (hb (i, M)) (j, 0)).trans (le_ciSup hb2 (i, M))

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
