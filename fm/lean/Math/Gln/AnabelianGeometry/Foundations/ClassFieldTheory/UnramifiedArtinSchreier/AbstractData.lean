import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.AbelianizedLayer
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PadicSections.B

def FrobeniusDataWithDegreeOnePlace (p : ℕ) (k N : Type) [Field k] [Field N] [Algebra k N] (g : ℕ) (d : ℕ) (s : ConstantPreservingAut₃ k N)
    (P : Polynomial ℤ) (x0 : HPlace k N) : Prop :=
  p.Prime ∧ IsAlgClosed k ∧ CharP k p ∧ (∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) ∧ IsFunField k N ∧
    IsGenus k N g ∧ 1 ≤ d ∧ (∀ c : k, s.σ (algebraMap k N c) = algebraMap k N (c ^ (p ^ d))) ∧
    (∀ x : N, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) ∧
    P.Monic ∧ P.natDegree = 2 * g ∧ HR.WeilFixedPlaceCount (p ^ d) s P ∧ HPlace.push s x0 = x0 ∧ x0.deg = 1

def StableRankEqUnitRootCount : Prop :=
  ∀ (p : ℕ) (k N : Type) [Field k] [Field N] [Algebra k N] (g d : ℕ) (s : ConstantPreservingAut₃ k N) (P : Polynomial ℤ)
    (x0 : HPlace k N), FrobeniusDataWithDegreeOnePlace p k N g d s P x0 →
    ∀ T : DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1) →+ DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1),
      IsFrobeniusPowerOperator {x0} (placeMultipleDivisor x0 1) p 1 T →
      ∃ PP : ValuationSubring HR.Qb, PP.valuation (p : HR.Qb) < 1 ∧
        ((P.map (Int.castRingHom HR.Qb)).roots.filter fun a => PP.valuation a = 1).card = stableRank k T

def CohomologyClassZeroIff : Prop :=
  ∀ (k N : Type) [Field k] [Field N] [Algebra k N], IsFunField k N → ∀ (x0 : HPlace k N) (z : N),
    (Submodule.Quotient.mk z : DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1)) = 0 ↔
      ∃ a b : N, a ∈ regularOffPlace x0 ∧ x0.1.valuation b < 1 ∧ z = a + b

def P1V : Prop :=
  ∀ (p : ℕ) (k N : Type) [Field k] [Field N] [Algebra k N], p.Prime → IsAlgClosed k → CharP k p →
    IsFunField k N → ∀ x0 : HPlace k N, x0.deg = 1 →
    ∀ T : DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1) →+ DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1),
      IsFrobeniusPowerOperator {x0} (placeMultipleDivisor x0 1) p 1 T → Finite {ξ // T ξ = ξ} →
      ∃ V : AddSubgroup N, (V : Set N).Finite ∧ Nat.card V = Nat.card {ξ // T ξ = ξ} ∧
        (∀ a ∈ V, ∀ z : N, z ^ p - z = a → a = 0) ∧
        ∀ a ∈ V, ∀ Q : HPlace k N, ∃ b : N, a - (b ^ p - b) ∈ Q.1

def AbstractArtinSchreierFiniteTorsion : Prop :=
  ∀ (p : ℕ) (k N : Type) [Field k] [Field N] [Algebra k N] (g d : ℕ) (s : ConstantPreservingAut₃ k N) (P : Polynomial ℤ)
    (x0 : HPlace k N), FrobeniusDataWithDegreeOnePlace p k N g d s P x0 →
    Finite (Pic0Tors k N p) ∧ ∃ V : AddSubgroup N, (V : Set N).Finite ∧ Nat.card (Pic0Tors k N p) ≤ Nat.card V ∧
      (∀ a ∈ V, ∀ z : N, z ^ p - z = a → a = 0) ∧
      ∀ a ∈ V, ∀ Q : HPlace k N, ∃ b : N, a - (b ^ p - b) ∈ Q.1

end FunctionFieldLFunctionRoots
end G
end PadicSections
