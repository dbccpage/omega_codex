import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.FixedClassStatements

noncomputable section

namespace PadicSections
namespace G

open HE

def FrobeniusOverConstantsExists : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L),
    (∀ a : K, algebraMap K (Cl K) a ∈ L) →
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) →
    letI := SubfieldInclusionAlgebra hL
    ∃ (q : ℕ) (s : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L), (∃ d : ℕ, 1 ≤ d ∧ q = p ^ d) ∧
      (∀ c : ClosureConstantField (K := K) p, s.σ (algebraMap _ L c) = algebraMap _ L c ^ q) ∧
      (∀ x : L, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) ∧
      (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → s.σ z = z)

def PowerAgreesWithFrobeniusOnTorsion : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L),
    (∀ a : K, algebraMap K (Cl K) a ∈ L) →
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) →
    letI := SubfieldInclusionAlgebra hL
    ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p → ∀ σ : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L,
      (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → σ.σ z = z) →
    ∀ (q : ℕ) (s : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L), (∃ d : ℕ, 1 ≤ d ∧ q = p ^ d) →
      (∀ c : ClosureConstantField (K := K) p, s.σ (algebraMap _ L c) = algebraMap _ L c ^ q) →
      (∀ x : L, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
      (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → s.σ z = z) →
      ∃ M : ℕ, 1 ≤ M ∧ ∀ c : ℕ, ∃ n : ℕ,
        (∀ D : B.PicardZero (ClosureConstantField (K := K) p) L, (r ^ c) • D = 0 →
          (B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ)^[M] D =
            B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} (PadicSections.O.ConstantPreservingAutPowers.pow s n) D) ∧
        ∀ z : L, z ^ (r ^ c) = 1 → (⇑σ.σ)^[M] z = (PadicSections.O.ConstantPreservingAutPowers.pow s n).σ z

end G
end PadicSections

end
