import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ConstantExtension
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.TameCharacterNorm

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def EGb : Prop := ForAllCharacterPlaceData fun p O _ π ka K _ _ _ ψ Z => ∀ (l : ℕ) [Fact l.Prime] (S : Finset (B.HPlace ka K)) (R : Subring (EllAdicAlgClosure l)) (e : Fin 2 → (R →+* O)) (t : Fin 2 → B.HPlace ka K → R) (α : Fin 2 → B.HPlace ka K → Oˣ)
  (U : Fin 2 → (Ide ka K →* Oˣ)) (z : B.HPlace ka K) (N : ℕ), l ≠ p → S ⊆ Z → 3 ≤ S.card → (∀ x ∈ Z, x.deg = 1) →
  (∀ i, Function.Injective (e i) ∧ IsNondegenerateTraceFamily p S (fun x => (t i x : EllAdicAlgClosure l)) ∧ IsHeckePolynomialUnitRoot Z (fun x => e i (t i x)) (α i) ∧ IsIdeleClassCharacterWithValues π Z (α i) (U i)) → z ∈ Z → z ∉ S → ¬ IsUnit (e 0 (t 0 z)) → 1 ≤ N →
  (∀ u, IsLocU z u → U 0 u ^ N = U 1 u ^ N) →
  Z.card < Nat.card ka → (∃ x ∉ Z, x.deg = 1) → (∀ i, ∃ ψ₀ : AddChar ka R, ∀ c, e i (ψ₀ c) = ψ c) →
  ∃ c : O, ∀ x ∉ Z, π ∣ ((α 0 x / α 1 x : Oˣ) : O) ^ 2 - c ^ x.deg
def UnitRootAgreementNoAdditiveChar : Prop := ForAllCharacterPlaceData fun p O _ π ka K _ _ _ _ Z => ∀ (l : ℕ) [Fact l.Prime] (S : Finset (B.HPlace ka K)) (R : Subring (EllAdicAlgClosure l)) (e : Fin 2 → (R →+* O)) (t : Fin 2 → B.HPlace ka K → R) (α : Fin 2 → B.HPlace ka K → Oˣ)
  (U : Fin 2 → (Ide ka K →* Oˣ)) (z : B.HPlace ka K) (N : ℕ), l ≠ p → S ⊆ Z → 3 ≤ S.card → (∀ x ∈ Z, x.deg = 1) →
  (∀ i, Function.Injective (e i) ∧ IsNondegenerateTraceFamily p S (fun x => (t i x : EllAdicAlgClosure l)) ∧ IsHeckePolynomialUnitRoot Z (fun x => e i (t i x)) (α i) ∧ IsIdeleClassCharacterWithValues π Z (α i) (U i)) → z ∈ Z → z ∉ S → ¬ IsUnit (e 0 (t 0 z)) → 1 ≤ N →
  (∀ u, IsLocU z u → U 0 u ^ N = U 1 u ^ N) →
  Z.card < Nat.card ka → (∃ x ∉ Z, x.deg = 1) →
  ∃ c : O, ∀ x ∉ Z, π ∣ ((α 0 x / α 1 x : Oˣ) : O) ^ 2 - c ^ x.deg
def LocalCharactersAtBase : Prop := ForAllCharacterPlaceData fun p O _ π ka K _ _ _ ψ Z => ∀ (l : ℕ) [Fact l.Prime] (S : Finset (B.HPlace ka K)) (R : Subring (EllAdicAlgClosure l)) (e : Fin 2 → (R →+* O)) (t : Fin 2 → B.HPlace ka K → R) (α : Fin 2 → B.HPlace ka K → Oˣ)
  (U : Fin 2 → (Ide ka K →* Oˣ)) (z : B.HPlace ka K) (N : ℕ), l ≠ p → S ⊆ Z → 3 ≤ S.card → (∀ x ∈ Z, x.deg = 1) →
  (∀ i, Function.Injective (e i) ∧ IsNondegenerateTraceFamily p S (fun x => (t i x : EllAdicAlgClosure l)) ∧ IsHeckePolynomialUnitRoot Z (fun x => e i (t i x)) (α i) ∧ IsIdeleClassCharacterWithValues π Z (α i) (U i)) → z ∈ Z → z ∉ S → ¬ IsUnit (e 0 (t 0 z)) → 1 ≤ N →
  (∀ u, IsLocU z u → U 0 u ^ N = U 1 u ^ N) →
  Z.card < Nat.card ka → (∃ x ∉ Z, x.deg = 1) → (∀ i, ∃ ψ₀ : AddChar ka R, ∀ c, e i (ψ₀ c) = ψ c) →
  ∃ (V : Fin 2 → B.HPlace ka K → ((PowerSeries ka)ˣ →* Oˣ)) (k₀ : ℕ), (∀ x ∈ Z, ∃ ex : x.1 →+* PowerSeries ka, ∀ i, LcV x ex (U i) (V i x) ∧ VCb p (V i x)) ∧
    (∀ n ≥ 1, ∃ u, V 0 z u ^ n ≠ 1) ∧ ∀ u : (PowerSeries ka)ˣ, PowerSeries.X ^ k₀ ∣ (u : PowerSeries ka) - 1 → V 0 z u = V 1 z u
def TsE : Prop := ∀ p b : ℕ, p.Prime → ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ _ => ∀ (Z : Finset (B.HPlace ka K)) z a₀ (ex : z.1 →+* PowerSeries ka) (g : ℤ), B.IsFunField ka K → B.IsGenus ka K g → z ∈ Z → a₀ ∉ Z →
  (∀ x ∈ insert a₀ Z, x.deg = 1) → (∀ c, ex ⟨algebraMap ka K c, z.2.1 c⟩ = PowerSeries.C c) → (∃ t : z.1, B.IsUnif z (t : K) ∧ ex t = PowerSeries.X) → g ≤ b → Z.card ≤ b →
  ¬ p ^ b ∣ Nat.card (B.PicardZero ka K) → (∃ (t : K) (D : B.HDiv ka K), t ∈ B.LSp D ∧ 0 ≤ D ∧ D.deg ≤ b ∧ ∀ y : K, y ^ p ≠ t) →
  ∃ T : UnitRootTestData ka K k, ∃ h : T.z = z, T.Z = Z ∧ T.a₀ = a₀ ∧ T.g = g ∧ T.IsBoundedTestData p b ∧ ∀ w : z.1, hS (ex w) = T.θ w
def RhE : Prop := ForAllCharacterPlaceData fun p O _ π ka K _ _ _ _ Z => ∀ (k : Type) [Field k] [IsAlgClosed k] (r₀ : O →+* k) α U (j : ℕ), r₀ π = 0 → IsIdeleClassCharacterWithValues π Z α U →
  ∃ ρ : Ide ka K →* kˣ, IsHecke Z ρ ∧ ∀ u, (ρ u : k) ^ p ^ j * r₀ (U u) ^ 2 = 1
def DnE : Prop := HX1 fun _ ka K ka' K' _ _ _ _ _ _ _ m bl Z Z' => ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra ka k] (χ : Ide ka K →* kˣ) (χ' : Ide ka' K' →* kˣ) pi pi',
  (∀ V, B.IsUnif V (pi V : K)) → (∀ V, B.IsUnif V (pi' V : K')) → IsHecke Z χ → IsHecke Z' χ' → (∃ x ∉ Z, x.deg = 1) →
  (∀ y ∉ Z', χ' (piE pi' (Finsupp.single y 1)) = χ (piE pi (Finsupp.single (bl y) 1)) ^ (m * y.deg / (bl y).deg)) → (∀ u D, IsIdDiv u D → D.deg = 0 → χ' u = 1) →
  ∃ c : kˣ, ∀ x ∉ Z, χ (piE pi (Finsupp.single x 1)) = c ^ x.deg
def UnitRootPairConstantExtension : Prop := HX1 fun _ ka K ka' K' _ _ _ _ _ _ _ m bl Z Z' => ∀ (O : Type) [CommRing O] (π : O) (α : Fin 2 → B.HPlace ka K → Oˣ) (U : Fin 2 → (Ide ka K →* Oˣ)), (∀ z ∈ Z, z.deg = 1) →
  (∀ i, IsIdeleClassCharacterWithValues π Z (α i) (U i)) → ∃ U' : Fin 2 → (Ide ka' K' →* Oˣ), (∀ i, IsIdeleClassCharacterWithValues π Z' (fun y => α i (bl y) ^ (m * y.deg / (bl y).deg)) (U' i)) ∧
    ∀ y ∈ Z', ∀ ex (V : Fin 2 → ((PowerSeries ka)ˣ →* Oˣ)), (∀ i, LcV (bl y) ex (U i) (V i)) →
      ∃ ex', ∃ V' : Fin 2 → ((PowerSeries ka')ˣ →* Oˣ), ∀ i, LcV y ex' (U' i) (V' i) ∧ IsNormTraceLift (V i) (V' i)
def DnEOf : Prop := GalK → DnE
def LargeBaseFieldReductionFirst : Prop := Aut → V1N → CoeffConditionMonotoneInPlaces → CoeffConditionPassesToUnitRoot → UnitRootCharacterConclusion → LcE → NormTraceProperty → RamifiedAtNonOrdinaryPlace → LocalCharactersAtBase
def LargeBaseFieldReductionSecond : Prop := Aut → BC0 → BCw → UnitRootPairConstantExtension → J4 → OEx → LocalCharactersAtBase → D3 → InfiniteOrderUnitCharacterProperty → TsE → RhE → DnE → XEx → TestDataRecurrenceBound → TestDataUniformBound → TestDataNonvanishing → EGb
def AuxiliaryImplication : Prop := EGb → UnitRootAgreementNoAdditiveChar

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
