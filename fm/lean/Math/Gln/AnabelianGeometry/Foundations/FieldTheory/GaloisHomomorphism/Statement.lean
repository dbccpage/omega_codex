import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HomH

open HE

def GaloisHomDichotomy : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (L : Type) [Field L] [CharP L p], (∃ s : Finset L, Subfield.closure (s : Set L) = ⊤) →
  ∀ si : GK K →* GK L, Continuous si →
  ∀ j : Cl L → Cl K, ConstIso p j → (∀ g, ∀ c ∈ kSet (K := L) p, j (si g c) = g (j c)) →
    (∃ RR : ValuationSubring (Cl L), (∀ g x, si g x ∈ RR ↔ x ∈ RR) ∧
      ∃ pi : RR →+* Cl K, IsLocalHom pi ∧
        ∀ g (x : RR) (h : si g (x : Cl L) ∈ RR), pi ⟨_, h⟩ = g (pi x)) ∨
    (∃ (L' : IntermediateField L (Cl L)) (xs : Finset (Cl L)), FiniteDimensional L L' ∧
      (∀ x ∈ xs, x ∈ L' ∧ x ≠ 0) ∧
      ∀ g : GK K, IsProLElement l g → (∀ y ∈ L', si g y = y) → (∀ y ∈ kSet (K := L) p, si g y = y) →
        (∀ x ∈ xs, ∀ (a : ℕ) (y : Cl L), y ^ (l ^ a) = x → si g y = y) → si g = 1)

def OpenGaloisHomFromFieldHom : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L],
    B.IsFunField kb L →
  ∀ si : GK K →* GK L, Continuous si → IsOpen (Set.range si) →
  ∀ j : Cl L → Cl K, ConstIso p j → (∀ g, ∀ c ∈ kSet (K := L) p, j (si g c) = g (j c)) →
    ∃ pi : Cl L →+* Cl K, ∀ g x, pi (si g x) = g (pi x)

def BirationalSectionConjectureFunctionField : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (L : Type) [Field L] [Algebra K L], B.IsFunField K L →
    (∃ x : L, Transcendental K x ∧ Algebra.IsSeparable (IntermediateField.adjoin K {x}) L) →
  ∀ ι : Cl K →+* Cl L, (∀ a : K, ι (algebraMap K (Cl K) a) = algebraMap L (Cl L) (algebraMap K L a)) →
  ∀ si : GK K →* GK L, Continuous si → (∀ g x, si g (ι x) = ι (g x)) →
    ∃ RR : ValuationSubring (Cl L), RR ≠ ⊤ ∧ (∀ x, ι x ∈ RR) ∧ (∀ g x, si g x ∈ RR ↔ x ∈ RR) ∧
      ∀ y : L, algebraMap L (Cl L) y ∈ RR → ∃ (n : ℕ) (c : K),
        RR.valuation (algebraMap L (Cl L) y ^ (p ^ n) - algebraMap L (Cl L) (algebraMap K L c)) < 1

end HomH
end G
end PadicSections
