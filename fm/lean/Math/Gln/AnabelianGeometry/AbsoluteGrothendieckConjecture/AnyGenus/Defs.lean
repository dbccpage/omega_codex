import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.OpenSubgroupDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement

namespace AbsoluteGrothendieck.L1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsCurve1 {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ1 : G1 →* MulAut F) {n : ℕ}
    (x : Fin n → F) (g : ℕ) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M)
    (_ : Algebra (Qb p) M) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p),
  FunctionFieldAdelesRiemannRoch.gen (Qb p) M = g ∧ Function.Injective b ∧ (∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V) ∧
  Continuous π ∧ Function.Surjective π ∧ (∀ γ : GaM M, π γ = 1 ↔ FixesMaxProPUnramifiedOutside p S γ) ∧
  (∀ z : M, ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → a σ z = z) ∧
  (∀ σ : G1, (∀ s : Qb p, a σ (algebraMap (Qb p) M s) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) s)) ∧
    (∀ (c : Fin n) (z : M), z ∈ (b c).1 ↔ a σ z ∈ (b c).1) ∧
    ∃ T : AlgebraicClosure M ≃+* AlgebraicClosure M,
      (∀ z : M, T (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) (a σ z)) ∧
      ∀ γ γ' : GaM M, (∀ z : AlgebraicClosure M, γ' (T z) = T (γ z)) → π γ' = ρ1 σ (π γ)) ∧
  (∀ k : ℕ, IsPrimitiveRoot (ε k) (p ^ k) ∧ ε (k + 1) ^ p = ε k) ∧
  ∀ c : Fin n, ∃ (O : ValuationSubring (AlgebraicClosure M)) (γ : GaM M),
    O.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 ∧ (∀ z : AlgebraicClosure M, z ∈ O ↔ γ z ∈ O) ∧
    IsConj (π γ) (x c) ∧ ∀ (t : M) (k : ℕ) (r : AlgebraicClosure M), IsUnif (b c) t →
      r ^ p ^ k = algebraMap M (AlgebraicClosure M) t →
      γ r = algebraMap M (AlgebraicClosure M) (algebraMap (Qb p) M (ε k)) * r

def L1c : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → 2 ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → IsCurve1 p A.ρ1 X.x X.g

end
end AbsoluteGrothendieck.L1
