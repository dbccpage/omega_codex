import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.AutomorphicFunction
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.Gauss
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Statement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {O : Type} [CommRing O]
def RiemannRochFourierSum (ψ : AddChar ka O) (la : B.HDiv ka K → O) (E : B.HDiv ka K) (μ : Module.Dual ka (B.LSp E)) : O :=
  ∑ᶠ (s : B.LSp E) (_ : (s : K) ≠ 0), la (dvF ka (s : K) + E) * ψ (μ s)
def V1 (π : O) (ψ : AddChar ka O) (la : B.HDiv ka K → O) : Prop := ∃ c : ℕ, ∀ E μ, (Nat.card ka : O) ^ E.deg.toNat ∣ π ^ c * RiemannRochFourierSum ψ la E μ
def IsHeckePolynomialUnitRoot (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → O) (α : B.HPlace ka K → Oˣ) : Prop := ∀ x ∉ Z, (α x : O) ^ 2 - t x * α x + (Nat.card ka : O) ^ x.deg = 0
def uD (Z : Finset (B.HPlace ka K)) (α : B.HPlace ka K → Oˣ) (E : B.HDiv ka K) : O :=
  if 0 ≤ E ∧ ∀ v ∈ Z, E v = 0 then ((∏ x ∈ E.support, α x ^ E x : Oˣ) : O) else 0
def UnitRootProductOnPrincipal (Z : Finset (B.HPlace ka K)) (α : B.HPlace ka K → Oˣ) (s : K) : Oˣ := ∏ x ∈ (dvF ka s).support \ Z, α x ^ dvF ka s x
def IsIdeleClassCharacterWithValues (π : O) (Z : Finset (B.HPlace ka K)) (α : B.HPlace ka K → Oˣ) (U : Ide ka K →* Oˣ) : Prop :=
  (∀ x : Ide ka K, (∃ a : Kˣ, ∀ v, (x : B.HPlace ka K → Kˣ) v = a) → U x = 1) ∧
  (∀ x ∉ Z, ∀ u : Ide ka K, IsIdDiv u (Finsupp.single x 1) → (∀ z ∈ Z, ideleComponentFamily u z = 1) → U u = α x) ∧ ∀ j : ℕ, ∃ k : ℕ, ∀ u ∈ UnitIdelesOneModDivisor (k • fD Z), π ^ j ∣ (U u : O) - 1
end
def ForAllCharacterPlaceData (P : ∀ (_ : ℕ) (O : Type) [CommRing O] (_ : O) (ka K : Type) [Field ka] [Field K] [Algebra ka K] (_ : AddChar ka O) (_ : Finset (B.HPlace ka K)), Prop) : Prop :=
  EulerProductAndPowerSums.ForallFiniteResidueDomain fun p O _ π => ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (ψ : AddChar ka O) (Z : Finset (B.HPlace ka K)),
    B.IsFunField ka K → ψ ≠ 1 → Z.Nonempty → P p O π ka K ψ Z
def CoeffConditionMonotoneInPlaces : Prop := ForAllCharacterPlaceData fun _ _ _ π _ _ _ _ _ ψ Z => ∀ t Z', Z ⊆ Z' → V1 π ψ (divisorCoeffOffPlaces Z t) → V1 π ψ (divisorCoeffOffPlaces Z' t)
def CoeffConditionPassesToUnitRoot : Prop := ForAllCharacterPlaceData fun _ _ _ π _ _ _ _ _ ψ Z => ∀ t α, V1 π ψ (divisorCoeffOffPlaces Z t) → IsHeckePolynomialUnitRoot Z t α → V1 π ψ (uD Z α)
def NonOrdinaryPlacesFinite : Prop := ForAllCharacterPlaceData fun _ _ _ π _ _ _ _ _ ψ Z => ∀ t x0, V1 π ψ (divisorCoeffOffPlaces Z t) → x0 ∉ Z → IsUnit (t x0) → {x | x ∉ Z ∧ ¬ IsUnit (t x)}.Finite
def UnitRootProductCongruence : Prop := ForAllCharacterPlaceData fun _ O _ π _ _ _ _ _ ψ Z => ∀ α, V1 π ψ (uD Z α) → ∀ j : ℕ, ∃ k, ∀ s, U1 Z k s → π ^ j ∣ (UnitRootProductOnPrincipal Z α s : O) - 1
def UnitRootCharacterExtension : Prop := ForAllCharacterPlaceData fun _ O _ π _ _ _ _ _ _ Z => ∀ α, (∀ j : ℕ, ∃ k, ∀ s, U1 Z k s → π ^ j ∣ (UnitRootProductOnPrincipal Z α s : O) - 1) → ∃ U, IsIdeleClassCharacterWithValues π Z α U
def SMh : Prop := ForAllCharacterPlaceData fun p O _ π ka K _ _ _ ψ Z => ∀ (r : ℕ) (α : Fin r → B.HPlace ka K → Oˣ) (κ : Fin r → ℕ), (∀ i, V1 π ψ (uD Z (α i))) → ∃ i₁ : ℕ, ∀ n m : ℕ,
  (Nat.card ka : O) ^ (m - i₁) ∣ ∑ᶠ (E : B.HDiv ka K) (_ : E.deg = m), uD Z (fun x => ∏ i, α i x ^ (κ i * p ^ n)) E
def IsIntegralCharacterCombination {A O : Type} [AddCommGroup A] [CommRing O] (π : O) (c : ℕ) (f : A → O) : Prop := (fun x => π ^ c * f x) ∈ Submodule.span O (Set.range fun χ : AddChar A O => (χ : A → O))
def ElementaryAbelianFourierProperty : Prop := EulerProductAndPowerSums.ForallFiniteResidueDomain fun p O _ π => ∀ (A : Type) [AddCommGroup A] [Fintype A], (∀ x : A, p • x = 0) → ∀ c (f : A → O), IsIntegralCharacterCombination π c f →
  (∀ c' f', IsIntegralCharacterCombination π c' f' → IsIntegralCharacterCombination π (c + c') (f * f')) ∧ (∀ (A' : Type) [AddCommGroup A'] (h : A' →+ A) (a : A), IsIntegralCharacterCombination π c fun x => f (a + h x)) ∧
  ((Fintype.card A : O) ∣ π ^ c * ∑ x, f x) ∧ ∀ (j : ℕ) (h : Fin (c + j) → A) x, π ^ j ∣ iterDiff (c + j) h f x
def TopFormsStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (A k : Type) [CommRing A] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] [Field k] [IsAlgClosed k] [CharP k p]
    (I : Ideal A) (D : ℕ) (b : I → k), (∀ (h : Fin (D + 1) → I) x, iterDiff (D + 1) h b x = 0) →
  (b 0 = 1 → (∀ x y : I, b (x + y + x * y) = b x * b y) → ∃ (n : ℕ) (z : Fin n → (A →+* k)), n ≤ D ∧ ∀ x : I, b x = ∏ j, z j (1 + x)) ∧
  ((∀ x y : I, b (x + y + x * y) = b x + b y) → ∃ N : ℕ, ∀ x : I, (x : A) ∈ I ^ N → b x = 0)
def QuadraticMapFibreCount : Prop := ∀ (F : Type) [Field F] [Fintype F] (N M : ℕ) (Q : Fin M → MvPolynomial (Fin N) F), (∀ i, (Q i).totalDegree ≤ 2) → ∃ P : MvPolynomial (Fin M) F,
  (P = 0 ∨ 2 * P.totalDegree + (Fintype.card F - 1) * N ≤ (Fintype.card F - 1) * (2 * M)) ∧
    ∀ s : Fin M → F, MvPolynomial.eval s P = (Nat.card {x : Fin N → F // ∀ i, MvPolynomial.eval x (Q i) = s i} : F)
def ForAllWhittakerDataWithResidue (P : ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (_ : AD l ka K) (_ : Finset (B.HPlace ka K)) (k : Type) [Field k] [Algebra ka k]
    (_ : B.HPlace ka K → k) (_ : ℕ), Prop) : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) Z t (n : ℕ) (k : Type) [Field k]
  [IsAlgClosed k] [Algebra ka k] (r₀ : d.v.integer →+* k) (t₀ : B.HPlace ka K → d.v.integer), OkZ d Z t → InvZ d Z n → CuspidalityCondition d Z n → PhFin d → IsLocalHom r₀ →
  (∀ x ∉ Z, (t₀ x : EllAdicAlgClosure l) = t x) → P l ka K d Z k (fun x => r₀ (t₀ x)) (3 * d.g.toNat + (n + 1) * Z.card)
def QuadraticFibreDegreeBound : Prop := ForAllWhittakerDataWithResidue fun _ _ ka K _ _ _ d Z k _ _ tb c => ∃ n' : ℕ, 1 ≤ n' ∧ ∀ (m i r : ℕ) (w : Fin r → K), (∀ a, w a ∈ B.LSp (Finsupp.single d.x0 (2 * m : ℤ) - n' • fD Z)) →
  ∃ P : MvPolynomial (Fin r) k, P.totalDegree ≤ (Nat.card ka - 1) * c ∧ ∀ x : Fin r → ka,
    MvPolynomial.eval (fun a => algebraMap ka k (x a)) P = divisorCoeffOffPlaces Z tb (dvF ka (1 + ∑ a, x a • w a) + Finsupp.single d.x0 (2 * m : ℤ)) ^ d.p ^ i
def CBh : Prop := ForAllWhittakerDataWithResidue fun _ _ ka K _ _ _ d Z k _ _ tb c => tb d.x0 ≠ 0 → ∀ T : Finset (B.HPlace ka K), Disjoint T (insert d.x0 Z) → (∀ z ∈ T, z.deg = 1) →
  (∀ x ∉ Z, tb x = 0 → x ∈ T) → ∃ e : B.HPlace ka K → ℕ, (∀ (s : K) (a : B.HPlace ka K → kaˣ), U1 Z 1 s → (∀ z ∈ T, Og z (s - algebraMap ka K (a z)) 1) →
    ∏ x ∈ (dvF ka s).support, tb x ^ dvF ka s x = ∏ z ∈ T, algebraMap ka k (a z) ^ e z) ∧ ∀ i : ℕ, ∑ z ∈ T, d.p ^ i * e z % (Nat.card ka - 1) ≤ (Nat.card ka - 1) * c
def QuadraticFibreFirstImplication : Prop := ElementaryAbelianFourierProperty → CoeffConditionMonotoneInPlaces
def NonOrdinaryFinitenessImplication : Prop := ElementaryAbelianFourierProperty → TopFormsStatement → NonOrdinaryPlacesFinite
def UnitRootProductCongruenceImplication : Prop := ElementaryAbelianFourierProperty → TopFormsStatement → UnitRootProductCongruence
def QuadraticFibreThirdImplication : Prop := ElementaryAbelianFourierProperty → SMh
def QuadraticFibreDegreeImplication : Prop := WhittakerDataHeckeProperty → QuadraticMapFibreCount → QuadraticFibreDegreeBound
def QuadraticFibreFourthImplication : Prop := TopFormsStatement → QuadraticFibreDegreeBound → CBh

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
