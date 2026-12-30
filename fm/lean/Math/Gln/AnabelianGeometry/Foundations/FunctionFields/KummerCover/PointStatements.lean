import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.GlobalCover
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.Statement

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.B

def FunctionStabilizerFiniteSet : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : PadicSections.Y.WildCurveFrame q), C.IsAdmissibleFrame₂ → C.HasDiscParameters → ∀ f : C.FZ,
    ∃ S1 : Finset C.E, ∀ γ : C.Γ, (∀ c ∈ S1, C.sE γ c = c) ↔ (C.act γ).σ f = f

def FixedPointRestricts : Prop :=
  ∀ (L E FZk FZ Γ : Type) [Field L] [Field E] [Field FZk] [Field FZ] [Algebra L E] [Algebra L FZk]
    [Algebra E FZ] [Algebra FZk FZ] [Group Γ] (sE : Γ →* RingAut E) (act : Γ → ConstantPreservingAut₃ E FZ)
    (S0 : Finset E),
    IsAlgClosed E → CharZero E → Algebra.IsAlgebraic L E →
    (∀ c : L, algebraMap FZk FZ (algebraMap L FZk c) = algebraMap E FZ (algebraMap L E c)) →
    IsFunField L FZk → IsFunField E FZ → V.IsConstantFieldExtension L FZk E FZ →
    (∀ (γ : Γ) (c : E), (act γ).σ (algebraMap E FZ c) = algebraMap E FZ (sE γ c)) →
    (∀ c : E, c ∈ Set.range (algebraMap L E) ↔ ∀ γ : Γ, (∀ s ∈ S0, sE γ s = s) → sE γ c = c) →
    (∀ (γ : Γ) (a : FZk), (∀ s ∈ S0, sE γ s = s) →
      (act γ).σ (algebraMap FZk FZ a) = algebraMap FZk FZ a) →
    ∀ P : HPlace E FZ, P.deg = 1 → (∀ γ : Γ, (∀ s ∈ S0, sE γ s = s) → HPlace.push (act γ) P = P) →
    ∃ W : HPlace L FZk, W.1 = P.1.comap (algebraMap FZk FZ) ∧ W.deg = 1 ∧
      (∀ P' : HPlace E FZ, P'.1.comap (algebraMap FZk FZ) = W.1 → P' = P) ∧
      ∀ (a : FZk) (c : L), V.IsFunctionValueAtPlace W a c ↔
        V.IsFunctionValueAtPlace P (algebraMap FZk FZ a) (algebraMap L E c)

def UnitValueNeZero : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (W : HPlace K F) (a : F), W.deg = 1 →
    W.1.valuation a = 1 → ∃ c : K, c ≠ 0 ∧ V.IsFunctionValueAtPlace W a c

def FiniteNonunitPlaces : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsFunField K F → ∀ f : F, f ≠ 0 →
    Set.Finite {W : HPlace K F | W.1.valuation f ≠ 1}

def OrderDivisibilityDescends : Prop :=
  ∀ (L E F F' : Type) [Field L] [Field E] [Field F] [Field F'] [Algebra L E] [Algebra L F]
    [Algebra E F'] [Algebra F F'], CharZero L → IsAlgClosed E → Algebra.IsAlgebraic L E →
    (∀ c : L, algebraMap F F' (algebraMap L F c) = algebraMap E F' (algebraMap L E c)) →
    IsFunField L F → IsFunField E F' → V.IsConstantFieldExtension L F E F' →
    ∀ (n : ℕ) (f : F), OrderDivisibleEverywhere (K := E) n (algebraMap F F' f) → OrderDivisibleEverywhere (K := L) n f

def GenusDescendsConstantExtension : Prop :=
  ∀ (L E F F' : Type) [Field L] [Field E] [Field F] [Field F'] [Algebra L E] [Algebra L F]
    [Algebra E F'] [Algebra F F'], CharZero L → IsAlgClosed E → Algebra.IsAlgebraic L E →
    (∀ c : L, algebraMap F F' (algebraMap L F c) = algebraMap E F' (algebraMap L E c)) →
    IsFunField L F → IsFunField E F' → V.IsConstantFieldExtension L F E F' →
    ∀ g : ℤ, IsGenus E F' g → IsGenus L F g

def KummerExtensionIsFunField : Prop :=
  ∀ (k F F' K FK : Type) [Field k] [Field F] [Field F'] [Field K] [Field FK] [Algebra k F]
    [Algebra F F'] [Algebra k F'] [IsScalarTower k F F'] [Algebra k K] [Algebra K FK]
    [Algebra F FK],
    CharZero k → IsAlgClosed K → Algebra.IsAlgebraic k K →
    (∀ c : k, algebraMap F FK (algebraMap k F c) = algebraMap K FK (algebraMap k K c)) →
    IsFunField k F → V.IsConstantFieldExtension k F K FK →
    ∀ (n : ℕ) (f : F) (y : F'), 0 < n → y ^ n = algebraMap F F' f →
      IntermediateField.adjoin F {y} = ⊤ → Module.finrank F F' = n →
      Irreducible (X ^ n - C (algebraMap F FK f)) → IsFunField k F'

def ConstantExtensionMap₂ : Prop :=
  ∀ (L F E F' F1 K F1' : Type) [Field L] [Field F] [Field E] [Field F'] [Field F1] [Field K]
    [Field F1'] [Algebra L F] [Algebra L E] [Algebra E F'] [Algebra F F'] [Algebra L F1]
    [Algebra L K] [Algebra K F1'] [Algebra F1 F1'],
    (∀ c : L, algebraMap F F' (algebraMap L F c) = algebraMap E F' (algebraMap L E c)) →
    (∀ c : L, algebraMap F1 F1' (algebraMap L F1 c) = algebraMap K F1' (algebraMap L K c)) →
    V.IsConstantFieldExtension L F E F' → V.IsConstantFieldExtension L F1 K F1' → ∀ (u : F →ₐ[L] F1) (e : E ≃ₐ[L] K),
    ∃ j : F' →+* F1', (∀ x : F, j (algebraMap F F' x) = algebraMap F1 F1' (u x)) ∧
      ∀ c : E, j (algebraMap E F' c) = algebraMap K F1' (e c)

def AlgebraicValuationClosedRankOne : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (p : ℕ), p.Prime → IsAlgClosed E → CharZero E →
    (∀ x : E, IsAlgebraic ℤ x) → O.valuation (p : E) < 1 → V.ClosedRk1 E O

def DivisorIsMultiple : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsFunField K F → ∀ (n : ℕ) (f : F), f ≠ 0 →
    OrderDivisibleEverywhere (K := K) n f → ∃ D : HDiv K F, IsDivOf K F f (n • D)

def GoodReductionTransport : Prop :=
  ∀ (K E F : Type) [Field K] [Field E] [Field F] [Algebra K F] [Algebra E F] (e : K ≃+* E),
    (∀ c : K, algebraMap K F c = algebraMap E F (e c)) →
    ∀ (O : ValuationSubring E) (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
      (G : V.GoodRed E O F Fb), G.NoDefect →
    ∃ (Fb' : Type) (_ : Field Fb')
      (_ : Algebra (IsLocalRing.ResidueField (O.comap (e : K →+* E))) Fb')
      (G' : V.GoodRed K (O.comap (e : K →+* E)) F Fb'),
      G'.A = G.A ∧ G'.genus = G.genus ∧ G'.NoDefect

def FunFieldTransport : Prop :=
  ∀ (K E F : Type) [Field K] [Field E] [Field F] [Algebra K F] [Algebra E F] (e : K ≃+* E),
    (∀ c : K, algebraMap K F c = algebraMap E F (e c)) → IsFunField K F → IsFunField E F

def KummerDeckFixedDimension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K E FZ FY : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field E]
    [Field FZ] [Field FY] [Algebra K FY] [Algebra E FZ] (e : K ≃+* E) (jZ : FZ →+* FY),
    Algebra.IsAlgebraic ℚ K → IsFunField E FZ → IsFunField K FY →
    (∀ c : E, jZ (algebraMap E FZ c) = algebraMap K FY (e.symm c)) →
    ∀ (gZ q m : ℕ) (f : FZ) (y : FY) (δ : ConstantPreservingAut₃ K FY) (ζ : K), q.Prime → 1 ≤ gZ →
      IsGenus E FZ (gZ : ℤ) → y ^ (q ^ m) = jZ f →
      (letI : Algebra FZ FY := jZ.toAlgebra
       IntermediateField.adjoin FZ {y} = ⊤ ∧ Module.finrank FZ FY = q ^ m) →
      OrderDivisibleEverywhere (K := E) (q ^ m) f → IsPrimitiveRoot ζ (q ^ m) →
      (∀ a : FZ, δ.σ (jZ a) = jZ a) → δ.σ y = algebraMap K FY ζ * y →
      ∀ (g : ℕ) (φ : TateMod K FY p ≃+ (Fin g × Bool → ℤ_[p]))
        (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
        IsTateBasis p φ → ActsBy p φ δ Dt → ∀ m', m' ≤ m →
        Module.finrank (PadicAlgCl p)
          (LinearMap.ker (Matrix.toLin' (PadicAlgClMatrix Dt) ^ (q ^ m') - 1)) = (2 * gZ - 2) * q ^ m' + 2

def CompositumIsKummer : Prop :=
  ∀ (FZk FYk K FY FZ : Type) [Field FZk] [Field FYk] [Field K] [Field FY] [Field FZ]
    [Algebra FZk FYk] [Algebra K FY] [Algebra FYk FY] [Algebra FZk FZ] (jZ : FZ →+* FY) (n : ℕ)
    (y : FYk) (fz : FZ),
    IntermediateField.adjoin K (Set.range (algebraMap FYk FY)) = ⊤ →
    IntermediateField.adjoin FZk {y} = ⊤ →
    (∀ a : FZk, jZ (algebraMap FZk FZ a) = algebraMap FYk FY (algebraMap FZk FYk a)) →
    (∀ z : K, ∃ c : FZ, jZ c = algebraMap K FY z) →
    0 < n → (algebraMap FYk FY y) ^ n = jZ fz → Irreducible (X ^ n - C fz) →
    (letI : Algebra FZ FY := jZ.toAlgebra
     IntermediateField.adjoin FZ {algebraMap FYk FY y} = ⊤ ∧ Module.finrank FZ FY = n)

def FiniteSetStabilizerOpen : Prop :=
  ∀ (L : Type) [Field L] (S : Finset (AlgebraicClosure L)), ∃ U : Subgroup (AbsGaloisGroup L),
    IsOpen (U : Set (AbsGaloisGroup L)) ∧ ∀ γ ∈ U, ∀ s ∈ S, γ s = s

end H
end PadicSections
