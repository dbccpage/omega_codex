import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part03
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Gp
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F]
end Gp

section Tw
variable {p} {X : Base p} (A : Arith X)
def Spn (V : Subgroup X.F) {m : ℕ} (w : Fin m → X.F → ℂ_[p]) : Prop :=
  (∀ j : Fin m, w j ∈ WeightOneHoms₂ A V) ∧ ∀ u ∈ WeightOneHoms₂ A V, ∃ c : Fin m → Qb p, ∀ v ∈ V,
    u v = ∑ j : Fin m, algebraMap (Qb p) ℂ_[p] (c j) * w j v
def Pts : Prop := ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
  ∃ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
    (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)), Spn A V w ∧ AlgebraicIndependent (Qb p) θ ∧
    Y.card + 2 ≤ 2 * gV X V ∧ ∀ (T : Pre A) (g : Fin m → T.KK) (io : T.KK →ₐ[Qb p] Ω),
      (∀ j : Fin m, T.IsFormOfHom₂ V (w j) (g j)) → g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j
end Tw

def TowerProperty : Prop := ∀ (X : Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → NoStableMaximalProcyclicClass p X.ρ → ∃ T : Pre A, T.Tower
def ClassPointsExist : Prop := ∀ (X : Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → NoStableMaximalProcyclicClass p X.ρ → Pts A

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers
