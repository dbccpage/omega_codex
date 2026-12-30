import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

def IsCompatibleGeometricCharSystem (p l : ℕ) (U : Subgroup (GK K)) (Xi : ℕ → GK K → Cl K) : Prop :=
  ∀ c : ℕ,
    (∀ g ∈ U, g ∈ barPart (K := K) p ⊤ → ∀ h ∈ U, h ∈ barPart (K := K) p ⊤ →
      Xi c (g * h) = Xi c g * Xi c h) ∧
    (∀ g ∈ U, g ∈ barPart (K := K) p ⊤ → Xi c g ^ (l ^ c) = 1 ∧ Xi (c + 1) g ^ l = Xi c g) ∧
    ∃ N : Subgroup (GK K), IsOpen (N : Set (GK K)) ∧ ∀ g ∈ N, g ∈ U →
      g ∈ barPart (K := K) p ⊤ → Xi c g = 1

def EquivariantCharSystemTrivial : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (U : Subgroup (GK K)), IsOpen (U : Set (GK K)) →
    ∀ Xi : ℕ → GK K → Cl K, IsCompatibleGeometricCharSystem p l U Xi →
    (∀ c, ∀ s ∈ U, ∀ g ∈ U, g ∈ barPart (K := K) p ⊤ → Xi c (s * g * s⁻¹) = s (Xi c g)) →
    (∀ c, ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ g ∈ U, g ∈ barPart (K := K) p ⊤ →
      InertAt g w → Xi c g = 1) →
    ∀ c, ∀ g ∈ U, g ∈ barPart (K := K) p ⊤ → Xi c g = 1

def CharSystemRestrictionInjective : Prop :=
  ∀ (p l : ℕ), l.Prime →
  ∀ (K : Type) [Field K] (U U' : Subgroup (GK K)), IsOpen (U' : Set (GK K)) → U' ≤ U →
    ∀ Xi : ℕ → GK K → Cl K, IsCompatibleGeometricCharSystem p l U Xi →
    (∀ c, ∀ g ∈ U', g ∈ barPart (K := K) p ⊤ → Xi c g = 1) →
    ∀ c, ∀ g ∈ U, g ∈ barPart (K := K) p ⊤ → Xi c g = 1

def FixedRootsImpliesConstant : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (y : Cl K) (U : Subgroup (GK K)), IsOpen (U : Set (GK K)) →
    (∀ c, ∀ g ∈ U, g ∈ barPart (K := K) p ⊤ → ∀ w : Cl K, w ^ (l ^ c) = y → g w = w) →
    y ∈ kSet (K := K) p

end G
end PadicSections
