import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeCommutes

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DirectionInvariance
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree Dat co)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon MemKerAbelianisationModPow Frame Ctx)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient One O3)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def inertiaInvRingHom (σ : padicInertiaSubgroup p) : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ⁻¹

theorem inv_smul_eq_inertiaInvRingHom (σ : padicInertiaSubgroup p) (z : ℂ_[p]) : σ⁻¹ • z = inertiaInvRingHom σ z := rfl

theorem inertiaInvRingHom_smul (σ : padicInertiaSubgroup p) (z : ℂ_[p]) : inertiaInvRingHom σ (σ • z) = z := inv_smul_smul σ z

theorem inertia_fixes_padicIntToComplexPadic (σ : padicInertiaSubgroup p) (x : ℤ_[p]) : inertiaInvRingHom σ (padicIntToComplexPadic p x) = padicIntToComplexPadic p x :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) σ⁻¹ x

def inertiaFunctionConj {X : Type} (a : padicInertiaSubgroup p → X → X) (σ : padicInertiaSubgroup p) : (X → ℂ_[p]) →+ (X → ℂ_[p]) where
  toFun f := fun y => inertiaInvRingHom σ (f (a σ y))
  map_zero' := by funext y; simp
  map_add' f g := by funext y; simp

theorem inertiaFunctionConj_apply {X : Type} (a : padicInertiaSubgroup p → X → X) (σ : padicInertiaSubgroup p) (f : X → ℂ_[p]) (y : X) :
    inertiaFunctionConj a σ f y = inertiaInvRingHom σ (f (a σ y)) := rfl

theorem inertiaFunctionConj_smul {X : Type} (a : padicInertiaSubgroup p → X → X) (σ : padicInertiaSubgroup p) (c : ℂ_[p]) (f : X → ℂ_[p]) :
    inertiaFunctionConj a σ (c • f) = inertiaInvRingHom σ c • inertiaFunctionConj a σ f := by
  funext y; simp [inertiaFunctionConj_apply]

theorem inertiaFunctionConj_linearCombination {X I : Type} [Fintype I] [DecidableEq I] {a : padicInertiaSubgroup p → X → X} {H : Subgroup (padicInertiaSubgroup p)}
    {ν : X → I → ℤ_[p]} {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]} (hD : Dat p a H ν B) {σ : padicInertiaSubgroup p} (hσ : σ ∈ H)
    (d : I → ℂ_[p]) : inertiaFunctionConj a σ (co p d ν) = co p (fun j => ∑ i, inertiaInvRingHom σ (d i) * padicIntToComplexPadic p (B σ i j)) ν := by
  funext y
  simp only [inertiaFunctionConj_apply, co, map_sum, map_mul, inertia_fixes_padicIntToComplexPadic]
  simp only [hD.2.2 σ hσ y, padicIntToComplexPadic, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem derivative_commutes_inertiaAction (hp : p ≠ 2) {X I : Type} [Fintype I] [DecidableEq I] {a : padicInertiaSubgroup p → X → X}
    {T : Module.End ℂ_[p] (X → ℂ_[p])} (hT : IsSen p a T) {H : Subgroup (padicInertiaSubgroup p)}
    {ν : X → I → ℤ_[p]} {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]} (hD : Dat p a H ν B) {σ : padicInertiaSubgroup p} (hσ : σ ∈ H)
    (d : I → ℂ_[p]) : T (inertiaFunctionConj a σ (co p d ν)) = inertiaFunctionConj a σ (T (co p d ν)) := by
  obtain ⟨Θ, hΘ, hT⟩ := SenOperatorOnFunctions.FiniteFunctionAlgebra.alg_sen p hp hT hD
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

theorem exists_open_commute_inertiaFunctionConj {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} (hC : Ctx p ρ)
    {T : Module.End ℂ_[p] (F → ℂ_[p])} (hT : IsSen p (ac p ρ) T) {V : Subgroup F} (hV : V.Normal)
    (hVo : IsOpen (V : Set F)) (j : ℕ) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      ∀ σ ∈ H, ∀ f ∈ Pol p V (j + 1), T (inertiaFunctionConj (ac p ρ) σ f) = inertiaFunctionConj (ac p ρ) σ (T f) := by
  classical
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hVo
  let _ : Fintype (F ⧸ V) := Fintype.ofFinite _
  obtain ⟨-, R, b, μ, hb, hμ⟩ := hC.2.2 V hVo
  obtain ⟨ν, H, B, -, -, hD, -, hf⟩ := FirstOrderJetsCompleteCurves.U.completedGroupAlgebraCoordinates_holds p H0 F ρ hC V hVo R b μ hb hμ j
  refine ⟨H, hD.1, fun σ hσ f hf' => ?_⟩
  obtain ⟨d, rfl, -⟩ := hf f hf'
  exact derivative_commutes_inertiaAction hC.1.1 hT hD hσ d

theorem map_mem_maxGenEigenspace_of_commute_on {K N : Type} [Field K] [AddCommGroup N] [Module K N] (T : Module.End K N) (S : N →+ N)
    (P : Submodule K N) (hP : ∀ f ∈ P, T f ∈ P) (hc : ∀ f ∈ P, T (S f) = S (T f)) (k : K)
    (hk : ∀ f, S (k • f) = k • S f) {e : N} (he : e ∈ P) (h : e ∈ T.maxGenEigenspace k) :
    S e ∈ T.maxGenEigenspace k := by
  rw [Module.End.mem_maxGenEigenspace] at h ⊢
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  induction n generalizing e with
  | zero => simp only [pow_zero, Module.End.one_apply] at h ⊢; rw [h, map_zero]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at h ⊢
    have := ih (e := (T - k • (1 : Module.End K N)) e) (P.sub_mem (hP e he) (P.smul_mem k he)) h
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, hc e he, hk] using this

end
end AbsoluteGrothendieck.DepthThreeToAllJets.DirectionInvariance
