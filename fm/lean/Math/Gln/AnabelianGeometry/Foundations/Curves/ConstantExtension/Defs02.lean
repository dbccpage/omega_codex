import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open KummerReductionSourceData HE

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

open Classical in
def residueValue (V : B.HPlace kb F) (f : F) : kb :=
  if h : ∃ a : kb, V.1.valuation (f - algebraMap kb F a) < 1 then Classical.choose h else 0

def IsConstantBaseChange (k K : Type) [Field k] [Field K] [Algebra k K] (Q : ℕ) (F : Type) [Field F]
    [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) : Prop :=
  (∀ a : k, ι (algebraMap k K a) = algebraMap (AlgebraicClosure k) F (algebraMap k _ a)) ∧
  Algebra.adjoin (AlgebraicClosure k) (Set.range ι) = ⊤ ∧
  (∀ x : K, s.σ (ι x) = ι x) ∧
  ∀ a : AlgebraicClosure k, s.σ (algebraMap _ F a) = algebraMap _ F a ^ Q

def ConstantBaseChangeExists : Prop :=
  ∀ (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K], B.IsFunField k K →
    ∀ n : ℕ, 1 ≤ n → ∃ (F : Type) (_ : Field F) (_ : Algebra (AlgebraicClosure k) F) (ι : K →+* F)
      (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F), IsConstantBaseChange k K (Nat.card k ^ n) F ι s

def ConstantBaseChangeProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ S : Set (ValuationSubring K), S.Finite → S ⊆ PlacesOverSubfield (K := K) k →
    ∀ n : ℕ, 1 ≤ n → ∀ (F : Type) [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
      (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F), IsConstantBaseChange k K (Nat.card k ^ n) F ι s →
      B.IsFunField (AlgebraicClosure k) F ∧
      (∀ g : ℤ, B.IsGenus k K g → B.IsGenus (AlgebraicClosure k) F g) ∧
      (∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) ∧
      (∀ (V : B.HPlace (AlgebraicClosure k) F) (f : F), f ≠ 0 →
        ∃ b : K, V.1.valuation f = V.1.valuation (ι b)) ∧
      (∀ V : B.HPlace (AlgebraicClosure k) F, V.1.comap ι ∈ PlacesOverSubfield (K := K) k) ∧
      {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι ∈ S}.Finite ∧
      {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι ∈ S}.ncard =
        ∑ᶠ (P : B.HPlace k K) (_ : P.1 ∈ S), P.deg ∧
      ∀ (om : TeichmullerMapData k p) (m : ℕ), 1 ≤ m → ∀ b : K, b ≠ 0 →
        (∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ S → v.valuation b = 1) →
        sm (K := K) k om S (Nat.card k ^ n) m b =
          ∑ᶠ (V : B.HPlace (AlgebraicClosure k) F)
            (_ : (B.HPlace.push s)^[m] V = V ∧ V.1.comap ι ∉ S),
            om.om (residueValue V (ι b) ^ ((Nat.card k ^ (n * m) - 1) / (Nat.card k ^ n - 1)))

end ConstantBaseChange
end G
end PadicSections
