import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.FoxModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime
open AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Core
  AbsoluteGrothendieck.SenOperatorDepthTwo.K Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure foxData {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) {h : ℕ} (b : Fin h → (⊤ : Subgroup c.F))
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h))
    (rh : Fin h → padicIntMvPowerSeries p h) (s : Fin h → ℂ_[p]) (π : Equiv.Perm (Fin h)) : Prop where
  card : h = 2 * c.g
  free : IsFreeProPBasis p (⊤ : Subgroup c.F) h b
  mod : isSemilinearModuleData p B.H0 a U
  foxCrossedHomCondition : ∀ (σ : B.H0) (ψ : (⊤ : Subgroup c.F) →* ℂ_[p]ˣ), IsPPowerOrderChar p ⊤ ψ → ∀ φ ∈ crossedHomSubmodule p ⊤ ψ, ∀ j : Fin h,
    φ ⟨c.ρ σ (b j : c.F), Subgroup.mem_top _⟩ =
      ∑ i, φ (b i) * evalPadicIntSeries p (fun k => (ψ (b k) : ℂ_[p]) - 1) (U σ i j)
  cusp : ∀ ψ : (⊤ : Subgroup c.F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ∀ φ ∈ crossedHomSubmodule p ⊤ ψ, ∀ i : Fin c.n,
    φ ⟨c.x i, Subgroup.mem_top _⟩ = -∑ j, φ (b j) * evalPadicIntSeries p (fun k => (ψ (b k) : ℂ_[p]) - 1) (rh j)
  triv : ∀ (ψ : (⊤ : Subgroup c.F) →* ℂ_[p]ˣ) (i : Fin c.n), ψ ⟨c.x i, Subgroup.mem_top _⟩ = 1
  sne : ∀ i : Fin h, s i ≠ 0
  val : ∀ z : Fin h → ℂ_[p], (∀ j, ‖z j‖ < 1) → ∀ i : Fin h, evalPadicIntSeries p z (rh i) = s i * z (π i)
  eig : ∀ σ ∈ B.H0, U σ *ᵥ (fun j => galoisSubst p a σ (rh j)) = fun i => inertiaCyclotomicCharVal p σ • rh i
  cst : ∀ σ ∈ B.H0, ∀ i j : Fin h, MvPowerSeries.coeff 0 (U σ i j) = a σ j i
  lin : ∀ i l : Fin h, MvPowerSeries.coeff (Finsupp.single l 1) (seriesToPadicComplex p (rh i)) = if l = π i then s i else 0
  magnusAuxiliaryRingMap : ∀ (σ : B.H0) (μ : c.F → List (Fin h) → ℤ_[p]), MagnusFoxCusps.IsMagnusSeries₂ p b μ →
    (∀ l j : Fin h, MvPowerSeries.coeff 0 (U σ l j) = μ (c.ρ σ (b j : c.F)) [l]) ∧
      ∀ k l j : Fin h, MvPowerSeries.coeff (Finsupp.single k 1) (U σ l j) = μ (c.ρ σ (b j : c.F)) [k, l]
  auxiliaryForm : ∀ φ ψ : (⊤ : Subgroup c.F) → ℂ_[p], om p (taAtEveryPrime c) (tbAtEveryPrime c) φ ψ = ∑ i, ψ (b i) * (s i * φ (b (π i)))

def foxFibresAtTorsionPoints : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (hp2 : 2 ≤ p) (h : ℕ)
    (b : Fin h → (⊤ : Subgroup c.F)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)) (rh : Fin h → padicIntMvPowerSeries p h) (s : Fin h → ℂ_[p])
    (π : Equiv.Perm (Fin h)), OneAtEveryPrime c → TwistedClassWeightsAtEveryPrime c → foxData p c b a U rh s π →
    ∀ (k : ℕ) (Th : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p B.H0 (rescaledActionMatrixAtEveryPrime p hp2 a U k) Th → ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z →
      (∀ Th' : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p], isNullColMatrix Th' →
        isSenDerivMatrix p B.H0 (rescaledActionMatrixAtEveryPrime p hp2 a U (k + 1)) Th' →
        seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) = seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 (k + 1)) Th')) ∧
      (z ≠ 0 → seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) *ᵥ seriesVectorEval p z (fun i => seriesToPadicComplex p (rh i)) = 0 →
        (seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) ^ 2).rank ≤ c.g ∧ ∀ u : Fin h → ℂ_[p], ∃ β : ℂ_[p],
          (seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) *
            (1 - seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th)) ^ 2) *ᵥ u =
            β • seriesVectorEval p z (fun i => seriesToPadicComplex p (rh i)))

end

end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwoAtEveryPrime
