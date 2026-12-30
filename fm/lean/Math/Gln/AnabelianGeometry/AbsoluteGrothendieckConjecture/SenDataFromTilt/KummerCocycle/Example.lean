import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.CoboundaryOnKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.CoboundaryOffKernel

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem inst_of_T1C (hp3 : 3 ≤ p) (hT1C : tateSenTraceCp p) :
    ∃ (π ζ : ℕ → ℂ_[p]) (c : padicInertiaSubgroup p → ℤ_[p]),
      IsKummerCocycleOfPrime p π ζ c ∧ isSenGaloisData p 2 ⊤ (kummerCocycleMatrix p c) ∧
      ∃ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 ∧ kummerCocycleMatrix p c σ ≠ 1 :=
  inst_of_AB hp3 (cocycle_coboundary_on_ker_chi hT1C) (twisted_cocycle_coboundary_of_zero_on_ker hp3)

theorem inst_T1C (hT1C : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → tateSenTraceCp p) :
    KummerGaloisDataExample := by
  intro p _ hp3
  exact inst_of_T1C hp3 (hT1C p hp3)

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
