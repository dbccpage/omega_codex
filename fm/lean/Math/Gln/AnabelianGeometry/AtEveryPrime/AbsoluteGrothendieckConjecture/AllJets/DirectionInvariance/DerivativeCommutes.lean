import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DirectionInvariance.DerivativeCommutes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DirectionInvariance
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree Dat co)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon MemKerAbelianisationModPow Frame CtxAtEveryPrime)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient OneAtEveryPrime O3AtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem derivative_commutes_inertiaAction_atEveryPrime (hp : 2 ≤ p) {X I : Type} [Fintype I] [DecidableEq I] {a : padicInertiaSubgroup p → X → X}
    {T : Module.End ℂ_[p] (X → ℂ_[p])} (hT : IsSen p a T) {H : Subgroup (padicInertiaSubgroup p)}
    {ν : X → I → ℤ_[p]} {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]} (hD : Dat p a H ν B) {σ : padicInertiaSubgroup p} (hσ : σ ∈ H)
    (d : I → ℂ_[p]) : T (inertiaFunctionConj a σ (co p d ν)) = inertiaFunctionConj a σ (T (co p d ν)) := by
  obtain ⟨Θ, hΘ, hT⟩ := SenOperatorOnFunctions.FiniteFunctionAlgebra.exists_senDerivMatrix_of_datum_atEveryPrime p hp hT hD
  have key : ∀ i j, ∑ k, padicIntToComplexPadic p (B σ i k) * Θ k j = ∑ k, inertiaInvRingHom σ (Θ i k) * padicIntToComplexPadic p (B σ k j) := fun i j => by
    have h := congrArg (inertiaInvRingHom σ) (congrFun (derivCommutesWithAction_holds p I H H B Θ hD.1 le_rfl hD.2.1 hΘ σ hσ (Pi.single j 1)) i)
    have e : ∀ k : I, σ • (Pi.single j (1 : ℂ_[p]) : I → ℂ_[p]) k = (Pi.single j (1 : ℂ_[p]) : I → ℂ_[p]) k :=
      fun k => by
        rw [h2b_e0, Pi.single_apply]
        split_ifs <;> simp
    simp only [semilinearMatrixAction, infiniteMatrixMulVec, tsum_fintype, e] at h
    simp only [map_sum, map_mul, inertiaInvRingHom_smul, repMatrixComplexPadic, inertia_fixes_padicIntToComplexPadic, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact h
  rw [inertiaFunctionConj_linearCombination hD hσ, hT, hT, inertiaFunctionConj_linearCombination hD hσ]
  congr 1
  funext j
  simp only [map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => inertiaInvRingHom σ (d i) * inertiaInvRingHom σ (Θ i x) * padicIntToComplexPadic p (B σ x j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, key]

theorem exists_open_commute_inertiaFunctionConj_atEveryPrime {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} (hC : CtxAtEveryPrime p ρ)
    {T : Module.End ℂ_[p] (F → ℂ_[p])} (hT : IsSen p (ac p ρ) T) {V : Subgroup F} (hV : V.Normal)
    (hVo : IsOpen (V : Set F)) (j : ℕ) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      ∀ σ ∈ H, ∀ f ∈ Pol p V (j + 1), T (inertiaFunctionConj (ac p ρ) σ f) = inertiaFunctionConj (ac p ρ) σ (T f) := by
  classical
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hVo
  let _ : Fintype (F ⧸ V) := Fintype.ofFinite _
  obtain ⟨-, R, b, μ, hb, hμ⟩ := hC.2.2 V hVo
  obtain ⟨ν, H, B, -, -, hD, -, hf⟩ := FirstOrderJetsCompleteCurves.U.completedGroupAlgebraCoordinates_holds_atEveryPrime p H0 F ρ hC V hVo R b μ hb hμ j
  refine ⟨H, hD.1, fun σ hσ f hf' => ?_⟩
  obtain ⟨d, rfl, -⟩ := hf f hf'
  exact derivative_commutes_inertiaAction_atEveryPrime hC.1.1 hT hD hσ d

end

end AbsoluteGrothendieck.DepthThreeToAllJets.DirectionInvariance
