import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightVectorSpan.DualDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Twist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Frames
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeCommutes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LogarithmStableSubspace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FixedVectorsSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.KernelLemma
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightVectorSpan
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem left_eigenvector_eq_sum_weight_covectors (hp : p ≠ 2) {I : Type} [Fintype I] [DecidableEq I] (H1 : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hB : isContinuousPadicRep p H1 B) (hΘ : isSenDerivMatrix p H1 (repMatrixComplexPadic p B) Θ) (k : ℤ) :
    ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H1 ∧
      ∀ e : I → ℂ_[p], (∀ j, ∑ i, e i * Θ i j = (k : ℂ_[p]) * e j) →
        ∃ (m : ℕ) (c : Fin m → I → ℂ_[p]) (t : Fin m → ℂ_[p]),
          (∀ l, ∀ σ ∈ H', ∀ j, ∑ i, c l i * repMatrixComplexPadic p B σ i j = cyclotomicCharPow p σ k * (σ • c l j)) ∧
          e = ∑ l, t l • c l := by
  have hH2 : senKernelLemma p := senKernelLemma_of_parts p (existsFramesAtEveryLevel_holds (p := p)) (derivCommutesWithAction_holds (p := p))
    (logStableImpPowStable_holds (p := p)) (stableSubspaceSpannedByFixed_holds (p := p)) (senKernelLemmaOfFrame_holds (p := p))
  obtain ⟨hr, hd⟩ := derivOfCyclotomicTwist_holds (p := p) I H1 H1 (dualMatrixRep p B) (fun a b => -Θ b a) (-k) hH1 le_rfl
    (dualMatrixRep_rep p hB) (dualMatrixRep_der p hp H1 B Θ hH1 hB hΘ)
  obtain ⟨H', hH'o, hH'1, hK⟩ := hH2 _ H1 H1 _ _ hp hH1 le_rfl hr hd
  refine ⟨H', hH'o, hH'1, fun e he => ?_⟩
  have hk : infiniteMatrixMulVec p (subIntScalarMatrix p (fun a b => -Θ b a) (-k)) e = 0 := by
    funext i
    have hs : ∑ j, Θ j i * e j = (k : ℂ_[p]) * e i := by
      rw [← he i]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra.app_eq, subIntScalarMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply, neg_mul,
      Finset.sum_neg_distrib, hs]
    push_cast
    ring
  obtain ⟨m, y, t, hy, hyt⟩ := hK e hk
  refine ⟨m, y, t, fun l σ hσ j => ?_, hyt⟩
  have hσ1 : σ ∈ H1 := hH'1 hσ
  have hy' : ∀ i, y l i = cyclotomicCharPow p σ k * ∑ j, padicIntToComplexPadic p (B σ⁻¹ j i) * (σ • y l j) := by
    intro i
    have h := congrFun (hy l σ hσ) i
    simp only [semilinearMatrixAction, tsum_fintype, repMatrixComplexPadic, cyclotomicTwistRep, dualMatrixRep, neg_neg, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, padicIntToComplexPadic, map_mul] at h
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  set N : Matrix I I ℂ_[p] := (B σ⁻¹).map (padicIntToComplexPadic p) with hN
  set M : Matrix I I ℂ_[p] := (B σ).map (padicIntToComplexPadic p) with hM
  set z : I → ℂ_[p] := fun j => σ • y l j with hz
  have hNM : N * M = 1 := by
    rw [hN, hM, ← Matrix.map_mul, isContinuousPadicRep_inv_mul_self p hB hσ1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hcol : ∀ i, (Nᵀ *ᵥ z) i = ∑ j, padicIntToComplexPadic p (B σ⁻¹ j i) * (σ • y l j) := fun i => rfl
  have hzz : (Nᵀ *ᵥ z) ᵥ* M = z := by
    rw [mulVec_transpose, vecMul_vecMul, hNM, vecMul_one]
  calc ∑ i, y l i * repMatrixComplexPadic p B σ i j
      = ∑ i, cyclotomicCharPow p σ k * ((Nᵀ *ᵥ z) i * M i j) :=
        Finset.sum_congr rfl fun i _ => by rw [hy' i, ← hcol i]; simp only [repMatrixComplexPadic, hM, Matrix.map_apply]; ring
    _ = cyclotomicCharPow p σ k * (((Nᵀ *ᵥ z) ᵥ* M) j) := by rw [← Finset.mul_sum]; rfl
    _ = cyclotomicCharPow p σ k * (σ • y l j) := by rw [hzz]
