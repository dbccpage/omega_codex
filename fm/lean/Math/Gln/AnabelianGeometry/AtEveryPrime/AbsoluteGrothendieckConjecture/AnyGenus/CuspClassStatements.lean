import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AnyGenus.CuspClassStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AnyGenus.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.L1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CuspClassesMultiplicityOneAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F),
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) →
    ∃ N0 : Subgroup X.F, IsOpen (N0 : Set X.F) ∧ ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N0 →
    ∃ (y : X.F) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (q : ℕ) (f : Fin (q + 1) → X.F)
      (α : Fin (q + 1) → Fin (M.d + 1) → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)), M.V ≤ U ∧ y ∈ M.V ∧
      Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U ∧ z.Alg A ∧
      (∀ u ∈ U, u * y * u⁻¹ ∈ M.V ∧ M.ab (u * y * u⁻¹) = 0) ∧
      (∀ w ∈ WeightOneHomomorphismsAtEveryPrime A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
      f 0 = 1 ∧ (∀ i, f i ∈ U) ∧ (∀ u ∈ U, ∃! i, u * (f i)⁻¹ ∈ M.V) ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ i, z.m (∑ j, z.G.θ j * z.G.io (α i j)) = 1 ∧
        ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V,
          v * X.ρ σ (f i * y * (f i)⁻¹) * v⁻¹ ∈ Cyc (f i * y * (f i)⁻¹) → ∀ j, form (z.c j) (M.ab v) =
            α i j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α i j) ∧
      (∀ i i', Eqv z.β (∑ j, z.G.θ j * z.G.io (α i j)) (∑ j, z.G.θ j * z.G.io (α i' j)) → i = i') ∧
      ∀ x, z.Cl x → z.eta x = 0 → ∃ i, Eqv z.β (∑ j, z.G.θ j * z.G.io (α i j)) x

def HyperplaneClassEigensectionValuesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC) (x : z.G.CC)
    (q : z.G.De → X.F), z.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z g → g ≠ 0 → GensAtEveryPrime T.toPre0AtEveryPrime M.V B U → z.Grp U →
    ∑ j, z.G.θ j * io (g j) = 0 → IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q → ∀ k, ∃ w ∈ z.K x, ∀ i, yBAtEveryPrime z w i = - z.eta x i k

end

end AbsoluteGrothendieck.L1
