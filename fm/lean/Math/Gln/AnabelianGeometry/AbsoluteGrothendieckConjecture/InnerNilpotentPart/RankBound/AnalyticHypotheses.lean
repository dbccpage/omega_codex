import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.FoxModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.EigenvectorRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.EigenvectorValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorDerivativeVanishing.LevelIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorsTateAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IdentityTheorem

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rk_AE (hp2 : p ≠ 2) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)} (hMod : isSemilinearModuleData p H a U)
    (hc : ∀ σ ∈ H, ∀ i j : Fin h, coeff 0 (U σ i j) = a σ j i) (k : ℕ)
    (Th : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p])
    (hIsMat : isNullColMatrix Th) (hDer : isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th) (v : Fin h → padicIntMvPowerSeries p h)
    (hv : ∀ σ ∈ H, U σ *ᵥ (fun j => galoisSubst p a σ (v j)) = fun i => inertiaCyclotomicCharVal p σ • v i) :
    oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th *ᵥ (fun i => seriesToPadicComplex p (v i)) =
      fun i => logDerivation p (senMatrixConstTerm p Th) (seriesToPadicComplex p (v i)) := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hMod1 := isSemilinearModuleData_rank_one p hMod
  obtain ⟨-, C, hC⟩ := existsBoundedActionDerivative_holds p hp3 H a _ hMod1
  obtain ⟨Θ, hΘm, -, hΘd⟩ := hC k
  obtain ⟨ha1, hac⟩ := mod_cong p hMod k
  set Hz := torsionPointFixingSubgroup p H a k ha1 hMod.2.1 with hHzdef
  have hHzH : Hz ≤ H := torsionPointFixingSubgroup_le p H a k ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hMod.1 k ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a k σ := torsionPointFixingSubgroup_fixes p H a k ha1 hMod.2.1
  have hT0 : isLevelTorsionPoint p k (0 : Fin h → ℂ_[p]) := fun _ => by simp
  have hDz := (senMatrix_at_torsion_point p hp3 H Hz a U k 0 Th hMod hT0 hHzo hHzH hHzF hIsMat hDer).1
  rw [senMatrixAt_zero] at hDz
  have hW : ∀ σ ∈ Hz, ∀ i j, fibreMatrix p U 0 σ i j = (rankOneBaseCp p).ι (a σ j i) := fun σ hσ i j => by
    rw [fibreMatrix, evalPadicIntSeries_zero_eq_coeff_zero, hc σ (hHzH hσ)]
  have hE := ringDerivativeEqLogDerivation_of_leibniz p (senOperator_leibniz p) hp2 H a hMod1 k Θ hΘm hΘd Hz (fibreMatrix p U 0)
    (senMatrixConstTerm p Th) hHzo hHzH hW hDz
  exact one_sub_senMatrix_eigenvector_of_leibniz p hp2 H a U hMod k Th hIsMat hDer (senMatrixConstTerm p Th) (fun f u w hf hu hw hfuw => by
    rw [senOperator_leibniz p hp2 H a U hMod k Θ hΘm hΘd Th hIsMat hDer f u w hf hu hw hfuw, hE f hf]) v hv

theorem rk_xy {h : ℕ} (f : Fin h → MvPowerSeries (Fin h) ℂ_[p]) (s : Fin h → ℂ_[p]) (π : Equiv.Perm (Fin h))
    (hlin : ∀ i l : Fin h, coeff (Finsupp.single l 1) (f i) = if l = π i then s i else 0) (y : Fin h → ℂ_[p]) :
    seriesVectorEval p 0 (directionalDerivationVector p y f) = fun i => s i * y (π i) := by
  funext i
  simp only [seriesVectorEval, directionalDerivationVector, ev0_eq, directionalDerivation, map_sum, map_smul, coeff_zero_invariantDerivation, hlin, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem rk_rank {h g : ℕ} (hh : h = 2 * g) (c : ℂ_[p]) (Th : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p])
    (hPP : senMatrixConstTerm p Th * senMatrixConstTerm p Th = senMatrixConstTerm p Th) (f : Fin h → MvPowerSeries (Fin h) ℂ_[p]) (s : Fin h → ℂ_[p])
    (π : Equiv.Perm (Fin h)) (hs : ∀ i, s i ≠ 0) (h0 : ∀ i, coeff 0 (f i) = 0)
    (hlin : ∀ i m, coeff (Finsupp.single m 1) (f i) = if m = π i then s i else 0)
    (hB : oneSubSenMatrix p c Th *ᵥ f = fun i => logDerivation p (senMatrixConstTerm p Th) (f i)) : (1 - senMatrixConstTerm p Th).rank = g := by
  set P := senMatrixConstTerm p Th with hPdef
  set L : Matrix (Fin h) (Fin h) ℂ_[p] := Matrix.of fun k j => if j = π k then s k else 0 with hLdef
  have key : (1 - P) * L = L * Pᵀ := by
    ext k i
    have := linear_coeff_of_oneSubSenMatrix_mulVec_eq p c Th P f hB i k
    simp only [h0, mul_zero, Finset.sum_const_zero, sub_zero, hlin] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hLdef, Matrix.of_apply]
    rw [this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hL := pj2_monoDet s hs π
  have e1 : (1 - P).rank = P.rank := by
    rw [← rank_mul_eq_left_of_isUnit_det L (1 - P) hL, key, rank_mul_eq_right_of_isUnit_det L Pᵀ hL,
      rank_transpose]
  have := pj2_alg P L hPP hL key
  rw [Fintype.card_fin] at this
  omega
end
end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
