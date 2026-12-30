import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.FieldStatement

noncomputable section

namespace PadicSections
namespace G

open B

def isTameInertiaGenerator {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    (z : ℕ → k) (cz : HPlace k L → (A ≃ₐ[L] A)) : Prop :=
  ∀ V, (∃ O : ValuationSubring A, O.comap (algebraMap L A) = V.1 ∧
      ∀ y : A, cz V y ∈ O ↔ y ∈ O) ∧ ∀ c : ℕ, cntTame (l := l) z c (cz V) V 1

def autCompactRestriction : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) →
    CompactSpace (A ≃ₐ[L] A) ∧
    ∃ pi : (A ≃ₐ[L] A) →* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)),
      Continuous pi ∧ Function.Surjective pi ∧ ∀ si, cntRes si (pi si)

def existsTameInertiaGenerators : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z →
    ∃ cz : HPlace k L → (A ≃ₐ[L] A), isTameInertiaGenerator (l := l) z cz

def kummerResidueSumZero : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z →
    ∀ cz : HPlace k L → (A ≃ₐ[L] A), isTameInertiaGenerator (l := l) z cz → ∀ c : ℕ,
    ∀ χ : (A ≃ₐ[L] A) →* Multiplicative (ZMod (l ^ c)), Continuous χ →
      {V | χ (cz V) ≠ 1}.Finite ∧ ∑ᶠ V, Multiplicative.toAdd (χ (cz V)) = 0

def kummerResidueRealisation : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z →
    ∀ cz : HPlace k L → (A ≃ₐ[L] A), isTameInertiaGenerator (l := l) z cz → ∀ c : ℕ,
    ∀ f : HPlace k L → ZMod (l ^ c), (Function.support f).Finite → ∑ᶠ V, f V = 0 →
      ∃ χ : (A ≃ₐ[L] A) →* Multiplicative (ZMod (l ^ c)), Continuous χ ∧
        ∀ V, Multiplicative.toAdd (χ (cz V)) = f V

def kummerKernelDescent : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z →
    ∀ cz : HPlace k L → (A ≃ₐ[L] A), isTameInertiaGenerator (l := l) z cz →
    ∀ pi : (A ≃ₐ[L] A) →* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)), (∀ si, cntRes si (pi si)) →
    ∀ c : ℕ, ∀ b : (A ≃ₐ[L] A) → ZMod (l ^ c), IsLocallyConstant b →
      (∀ x y, pi y = 1 → b (x * y) = b x + b y ∧ b (y * x) = b y + b x) →
      (∀ V, b (cz V) = 0) → ∀ y, pi y = 1 → b y = 0

end G
end PadicSections

end
