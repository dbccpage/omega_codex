import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.SenOperatorDiagonalisable
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.U1 Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Classical

theorem senOperatorDiagonalisable_holds_atEveryPrime : senOperatorDiagonalisableAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp Ph _ _ _ _ _ _ g gen pr ρt e hL N hNn hNo Th hTh
  obtain ⟨hfd, -, -, ⟨S, hS⟩, -⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_main_atEveryPrime p H0 F ρ hyp N hNn hNo
  have kS := u1_kill p Th S (insert 0 S) (Finset.subset_insert _ _) (hS Th hTh)
  refine ⟨insert 0 S, fun k hk => ?_, ?_⟩
  · show Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p])) = 0
    rw [eigenspace_eq_bot_of_not_mem p Th _ kS k hk, finrank_bot]
  · apply Nat.cast_injective (R := ℂ_[p])
    push_cast
    have ht : ∀ k ∈ insert 0 S, ((mult p N Th k : ℕ) : ℂ_[p]) =
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (aeval Th (u1_P p (insert 0 S) k)) := fun k _ =>
      ((u1_proj p Th (insert 0 S) k kS).2.2).symm
    rw [Finset.sum_congr rfl ht, ← map_sum (LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N)),
      ← map_sum (aeval Th), sum_lagrange_polynomial_eq_one p _ (Finset.insert_nonempty _ _), map_one,
      LinearMap.trace_one]

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
