import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.InertiaProjectiveLifting
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MarkedSurfaceSystemsArePresentations : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    isJointlyContinuousAction p H0 F ρ →
    (∀ σ : H0, Continuous (ρ σ) ∧ IsUnit (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) ∧
    (∀ (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (s : Gen g n → F), s = Sum.elim α (Sum.elim β x) →
      MarkSys p α β x → Pres p s ∧ (Marked p ρ x → ∀ σ : H0, ∃ t : Fin n → F,
        Over p s (ρ σ ∘ s) (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) (Equiv.refl (Fin n))
          (fun _ => inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) t)) ∧
    ∀ (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : Gen g 0 → F),
      s = Sum.elim (fun i => (a i : F)) (Sum.elim (fun i => (b i : F)) Fin.elim0) →
      SurfSys p ⊤ g a b → Pres p s ∧ (ActsOnFormByCyclotomicChar p ρ a b → ∀ σ : H0,
        Over p s (ρ σ ∘ s) (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) (Equiv.refl (Fin 0))
          (fun _ => inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) Fin.elim0)
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality
