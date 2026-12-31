import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.LocalTheoremStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Tw
variable {p} {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X)

def SpnAtEveryPrime (V : Subgroup X.F) {m : ℕ} (w : Fin m → X.F → ℂ_[p]) : Prop :=
  (∀ j : Fin m, w j ∈ WeightOneHoms₂AtEveryPrime A V) ∧ ∀ u ∈ WeightOneHoms₂AtEveryPrime A V, ∃ c : Fin m → Qb p, ∀ v ∈ V,
    u v = ∑ j : Fin m, algebraMap (Qb p) ℂ_[p] (c j) * w j v

def PtsAtEveryPrime : Prop := ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
  ∃ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
    (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)), SpnAtEveryPrime A V w ∧ AlgebraicIndependent (Qb p) θ ∧
    Y.card + 2 ≤ 2 * gVAtEveryPrime X V ∧ ∀ (T : PreAtEveryPrime A) (g : Fin m → T.KK) (io : T.KK →ₐ[Qb p] Ω),
      (∀ j : Fin m, T.IsFormOfHom₂ V (w j) (g j)) → g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j

end Tw

end

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers
