import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary comapRingAut)
open AbsoluteGrothendieck.L0 (Qb)
def LayerPairingIndexMultiple : Prop := T1.ForallSurfaceTower fun p _ X => ∀ (O O' : OpenSubgroup X.P) (le : O'.toSubgroup ≤ O) h (a b : Fin h → O'.toSubgroup), IsOpenNormalOfPrimePowerIndex p (O'.toSubgroup.subgroupOf O) → IsProPSurfaceGroup p a b → ∀ E ∈ GoodReductionTowerFrames.HomClassModule p, ∀ G ∈ GoodReductionTowerFrames.HomClassModule p, ∀ i, i = Subgroup.inclusion le →
  (O'.toSubgroup.relIndex O : ℤ_[p]) ∣ ∑ k, (E (i (a k)) * G (i (b k)) - E (i (b k)) * G (i (a k)))
def ClassesDivisibleByPow {p : ℕ} [Fact p.Prime] {P : Type} [Group P] {O : Subgroup P} (Λ : Submodule ℤ_[p] (O → ℤ_[p])) (j : ℕ) (U : Subgroup P) : Prop := ∀ d, d ∈ U ↔ ∃ m : d ∈ O, ∀ E ∈ Λ, (p : ℤ_[p]) ^ j ∣ E ⟨d, m⟩
def FreeQuotientInertiaStatement : Prop := T1.ForallSurfaceTower fun p _ X => ∀ c (J : Subgroup X.P) (S O : OpenSubgroup X.P) (Λ : Submodule ℤ_[p] (O.toSubgroup → ℤ_[p])) (τ : X.P →* Multiplicative ℤ_[p]), ∀ j ≠ 0, IsClosed (J : Set X.P) → StabilisesSubgroupJointly c ⊥ J → IsTameStep p c S.toSubgroup O.toSubgroup →
  SetSubgroupPairCondition J S.toSubgroup ⊤ → T1.G.IsStableClassLattice c S.toSubgroup Λ → IsInjectiveModPOn J Λ → 3 ≤ Module.finrank ℤ_[p] Λ → (∀ d, τ (c d) = τ d) → (fun d => (τ d.1).toAdd) ∈ Λ → ∃ S' ≤ S, ∃ O' : OpenSubgroup X.P, ∃ g ∈ J, ∃ N, ClassesDivisibleByPow Λ j O'.toSubgroup ∧
    IsInertiaFrame p (MulAut.conj g * c) J S'.toSubgroup O'.toSubgroup N ∧ ProPQuotientKernel p O.toSubgroup ≤ N ∧ N ≤ τ.ker ∧ ∀ E ∈ Λ, ∃ e : O'.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup N e ∧
      ∀ (d : O'.toSubgroup) m, (p : ℤ_[p]) ^ ((Module.finrank ℤ_[p] Λ - 1) * j) ∣ (e d).toAdd - E ⟨d, m⟩
def DerivationSlowGrowth : Prop := T1.ForallSurfaceTower fun p _ X => ∀ w y (O : OpenSubgroup X.P) (Λ : Submodule ℤ_[p] (O.toSubgroup → ℤ_[p])), LiesOverDiscBoundary p w y → Λ ≤ GoodReductionTowerFrames.HomClassModule p → 3 ≤ Module.finrank ℤ_[p] Λ → ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ U, ClassesDivisibleByPow Λ j U →
  ∀ a ∈ fx (Qb p) X.T.af U, w (p ^ ((Module.finrank ℤ_[p] Λ - 1) * j) * X.D a) ≤ ε * w a
def OfI : Prop := (B.ST → LayerPairingIndexMultiple ∧ (LayerPairingIndexMultiple → T1.G.TamePartOfMap → T1.G.ComplementsStatement₂ → T1.G.IsotropicLatticesFromFreeQuotients → FreeQuotientInertiaStatement)) ∧ (H.InertiaFieldSmooth → DerivationSlowGrowth ∧ (FreeQuotientInertiaStatement → DerivationSlowGrowth → DivisionMakesLatticeIsotropic))
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
