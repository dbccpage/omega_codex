import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section

section
variable (p : ℕ) [Fact p.Prime]

def CuspGroupsModuloProPKernelAtEveryPrime : Prop := 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n : ℕ) (x : Fin n → F)
    (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1)
    (g1 n1 : ℕ) (α1 β1 : Fin g1 → F1) (y : Fin n1 → F1) (cb : Fin n1 → Fin n) (tb : Fin n1 → F),
    IsOpen (U : Set F) → U.Normal → Up p U q → ListsCuspDoubleCosets x U cb tb → Img x q cb tb y → MarkSys p α1 β1 y →
    Mal (QuotientKernel q) x ∧ (∀ (b : Fin n1) (u : U), q u ∈ Cyc (y b) ↔ (u : F) ∈ Cyc (tb b * x (cb b) * (tb b)⁻¹) ⊔ QuotientKernel q) ∧
    ∀ (ψ : MulAut F) (κ : MulAut F1), Continuous ψ → (∀ f : F, ψ f ∈ U ↔ f ∈ U) → PreservesCuspClasses₂ x ψ →
      (∀ u u' : U, (u' : F) = ψ u → q u' = κ (q u)) → ProPCurveIsomorphisms.PreservesCuspClasses y y κ

end

end

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
