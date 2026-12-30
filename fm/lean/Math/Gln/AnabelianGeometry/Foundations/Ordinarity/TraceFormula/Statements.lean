import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Defs
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

def CartierFacts (q : ℕ) : Prop :=
  PadicSections.Z.CartierMapsBoundedPoles.{u} q ∧ PadicSections.Z.BoundedPoleFormsSpanEq.{u} q ∧ PadicSections.Z.CartierDividesOrder.{u} q ∧ PadicSections.Z.CartierTopCoeffFormula.{u} q ∧
    PadicSections.Z.FormsSpannedByDUniformizer.{u} q ∧ PadicSections.Z.FrobeniusUniformizerPowersSpan.{u} q ∧ PadicSections.Z.ValueZPowUniformizer.{u} q ∧ PadicSections.Z.ConstantValueOne.{u} q ∧
    PadicSections.Z.CartierExpansionExists.{u} q ∧ PadicSections.Z.FormEqZeroOfCoeffs.{u} q ∧ PadicSections.Z.LocalExpansionUnique.{u} q ∧ PadicSections.Z.BoundedPoleFormsMul.{u} q ∧
    PadicSections.Z.DivisorProdZPow.{u} q ∧ PadicSections.Z.InfiniteOrderEqZero.{u} q ∧ PadicSections.Z.FrobeniusTermOrderGe.{u} q ∧ PadicSections.Z.FrobeniusCoeffUnique.{u} q ∧
    PadicSections.Z.DUniformizerNeZero.{u} q ∧ PadicSections.Z.OCaInPlace.{u} q ∧ PadicSections.Z.CartierFixesDlog.{u} q ∧ PadicSections.Z.QthPowerOfDEqZero.{u} q ∧
    PadicSections.Z.DerivIntegralOfIntegral.{u} q ∧ PadicSections.Z.CartierExistsOfUniformizer.{u} q

def RiemannRochForForms (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ E : HDiv k F, FiniteDimensional k (BoundedPoleForms k F E) ∧
      (Module.finrank k (BoundedPoleForms k F E) : ℤ) = E.deg + g - 1 + Module.finrank k (LSp (-E))

def FrobeniusPowFixedPlacesFinite (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ i : ℕ, 0 < i → {V : HPlace k F | (HPlace.push m.pi)^[i] V = V}.Finite

def RegularFunctionsNullstellensatz (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ S : HDiv k F, (∀ V, 0 ≤ S V) → ∀ 𝓕 : Set F, (∀ f ∈ 𝓕, IsRegularOffDivisor S f) →
      (∀ V : HPlace k F, S V = 0 → ∃ f ∈ 𝓕, V.1.valuation f = 1) →
      ∃ (n : ℕ) (f b : Fin n → F), (∀ j, f j ∈ 𝓕) ∧ (∀ j, IsRegularOffDivisor S (b j)) ∧ ∑ j, b j * f j = 1

def RegularFunctionsSeparatePlaces₂ (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ S : HDiv k F, (∀ V, 0 ≤ S V) → S ≠ 0 → ∀ V W : HPlace k F, S V = 0 → S W = 0 → V ≠ W →
      ∃ b : F, IsRegularOffDivisor S b ∧ V.1.valuation b < 1 ∧ W.1.valuation b = 1

def MovingLemma (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (M : HDiv k F) (T : Set (HPlace k F)), T.Finite → ∃ D : HDiv k F, D - M ∈ Prin k F ∧ ∀ V ∈ T, D V = 0

def PlacesDegreeOne (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ V : HPlace k F, V.deg = 1

def UnitFunctionIsConstant (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ f : F, f ≠ 0 → IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c

def PrincipalDivisorDegreeZero₅ (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (f : F) (D : HDiv k F), f ≠ 0 → IsDivOf k F f D → D.deg = 0

def RationalClassRepresentative (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ E : HDiv k F, HDiv.push m.pi E - E ∈ Prin k F → ∃ E' : HDiv k F, m.IsRat E' ∧ E' - E ∈ Prin k F

def RationalCanonicalForm (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ P : KaehlerDifferential k F →+ KaehlerDifferential k F, IsAutActionOnForms m.pi P → ∃ (ω₀ : KaehlerDifferential k F) (K : HDiv k F), ω₀ ≠ 0 ∧ P ω₀ = ω₀ ∧ m.IsRat K ∧
      ∀ (E : HDiv k F) (ω : KaehlerDifferential k F), ω ∈ BoundedPoleForms k F E ↔ ∃ f : F, InL (K + E) f ∧ ω = f • ω₀

def AutActsOnForms (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ σ : ConstantPreservingAut₃ k F, ∃ P : KaehlerDifferential k F →+ KaehlerDifferential k F, IsAutActionOnForms σ P

def FormActionInverse (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (σ : ConstantPreservingAut₃ k F) (P P' : KaehlerDifferential k F →+ KaehlerDifferential k F), IsAutActionOnForms σ P → IsAutActionOnForms σ.inv P' → ∀ ω, P (P' ω) = ω

def FormActionMapsSections (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (σ : ConstantPreservingAut₃ k F) (P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsAutActionOnForms σ P → ∀ (E : HDiv k F), ∀ ω ∈ BoundedPoleForms k F E, P ω ∈ BoundedPoleForms k F (HDiv.push σ E)

def AutCommutesCartier (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C → ∀ (σ : ConstantPreservingAut₃ k F) (P P' : KaehlerDifferential k F →+ KaehlerDifferential k F), IsAutActionOnForms σ P → IsAutActionOnForms σ.inv P' → ∀ ω, P (C ω) = C (P ω)

def FormSectionsMonoMul (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → (∀ E E' : HDiv k F, E ≤ E' → BoundedPoleForms k F E ≤ BoundedPoleForms k F E') ∧
      (∀ (b : F) (B E : HDiv k F), InL B b → ∀ ω ∈ BoundedPoleForms k F E, b • ω ∈ BoundedPoleForms k F (E + B)) ∧
      (∀ (b : F) (B E : HDiv k F), b ≠ 0 → IsDivOf k F b B → ∀ ω ∈ BoundedPoleForms k F E, b • ω ∈ BoundedPoleForms k F (E - B))

def CartierMapsCeilDiv (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C → ∀ (E : HDiv k F), ∀ ω ∈ BoundedPoleForms k F E, C ω ∈ BoundedPoleForms k F (DivisorCeilDiv q E)

def TwistedCartierLinear (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F) (b : F) (E : HDiv k F), IsCartier q C → IsAutActionOnForms m.pi P →
      (∀ ω ∈ BoundedPoleForms k F E, TwistedCartierOperator C P m.s b ω ∈ BoundedPoleForms k F E) →
      ∃ L : BoundedPoleForms k F E →ₗ[k] BoundedPoleForms k F E, ∀ ω, (L ω : KaehlerDifferential k F) = TwistedCartierOperator C P m.s b ω

def TwistedCartierPoleBound (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P →
    ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
    ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → (∀ V ∈ S, D V = 0) →
    ∀ (n : ℕ) (b : F), InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) b → ∀ (j : ℕ), ∀ ω ∈ BoundedPoleForms k F (D + (j : ℤ) • ReducedDivisorOfFinset₃ S),
      TwistedCartierOperator C P m.s a (b • ω) ∈ BoundedPoleForms k F (D + (((j + n + m.Q - 1) / m.Q : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S)

def TwistedTraceStable (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P →
    ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
    ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → (∀ V ∈ S, D V = 0) →
    ∀ (n : ℕ) (b : F), InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) b → ∀ j : ℕ, n + 1 ≤ j →
      DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a (b • ω)) (D + (((j + 1 : ℕ)) : ℤ) • ReducedDivisorOfFinset₃ S) = DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a (b • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S)

def TwistedTraceFrobeniusInvariant (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P →
    ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
    ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → (∀ V ∈ S, D V = 0) →
    ∀ (n : ℕ) (b c : F), InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) b → InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) c →
      ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a ((b * m.InverseAutPow c) • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) = DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a ((b * c) • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S)

def TwistedTraceLinear (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P →
    ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
    ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → (∀ V ∈ S, D V = 0) →
    ∀ (n : ℕ) (b b' : F), InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) b → InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) b' →
      ∀ j : ℕ, n + 1 ≤ j → DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a ((b + b') • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) = DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a (b • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) + DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a (b' • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) ∧
        ∀ c : k, DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a ((algebraMap k F c * b) • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) = c * DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a (b • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S)

def FrobeniusDifferencesUnitIdeal₂ (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → RegularFunctionsNullstellensatz.{u} q → RegularFunctionsSeparatePlaces₂.{u} q → ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
      ∃ (n : ℕ) (b c : Fin n → F), (∀ j, IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) (b j)) ∧ (∀ j, IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) (c j)) ∧
        ∑ j, b j * (m.InverseAutPow (c j) - c j) = 1

def TwistedCartierResidue (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P →
    ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
    ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → (∀ V ∈ S, D V = 0) →
    ∀ x ∈ S, ∀ ω ∈ BoundedPoleForms k F (D + Finsupp.single x 1),
      TwistedCartierOperator C P m.s a ω - PlaceValue₂ x a • ω ∈ BoundedPoleForms k F D

def SimplePoleSectionsSum (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    RiemannRochForForms.{u} q → PlacesDegreeOne.{u} q → PrincipalDivisorDegreeZero₅.{u} q → ∀ (S : Finset (HPlace k F)) (D : HDiv k F), D.deg = 0 → D ∉ Prin k F → (∀ V ∈ S, D V = 0) →
      (∀ x ∈ S, Module.finrank k (BoundedPoleForms k F (D + Finsupp.single x 1)) = Module.finrank k (BoundedPoleForms k F D) + 1) ∧
      Module.finrank k (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S)) = Module.finrank k (BoundedPoleForms k F D) + S.card ∧
      BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S) = BoundedPoleForms k F D ⊔ ⨆ x ∈ S, BoundedPoleForms k F (D + Finsupp.single x 1)

def FormSectionsDimNonprincipal (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    RiemannRochForForms.{u} q → PrincipalDivisorDegreeZero₅.{u} q → ∀ D : HDiv k F, D.deg = 0 → D ∉ Prin k F →
      FiniteDimensional k (BoundedPoleForms k F D) ∧ (Module.finrank k (BoundedPoleForms k F D) : ℤ) = g - 1

def FormActionPow (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsAutActionOnForms m.pi P → ∀ (i : ℕ) (hi : 0 < i), ∃ P' : KaehlerDifferential k F →+ KaehlerDifferential k F, IsAutActionOnForms (m.pow i hi).pi P' ∧ ∀ ω, P' ω = (⇑P)^[i] ω

def PlaceActionPow (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (i : ℕ) (hi : 0 < i) (V : HPlace k F), HPlace.push (m.pow i hi).pi V = (HPlace.push m.pi)^[i] V

def TwistedCartierPow (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P → ∀ (P₁ : KaehlerDifferential k F →+ KaehlerDifferential k F), IsAutActionOnForms m.pi.inv P₁ →
      ∀ (i : ℕ) (hi : 0 < i) (P' : KaehlerDifferential k F →+ KaehlerDifferential k F), IsAutActionOnForms (m.pow i hi).pi P' → (∀ ω, P' ω = (⇑P)^[i] ω) →
      ∀ (a : F) (ω : KaehlerDifferential k F), (TwistedCartierOperator C P m.s a)^[i] ω = TwistedCartierOperator C P' (m.pow i hi).s (m.powFn a i) ω

def PowFunctionDivisor (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (D : HDiv k F) (a : F) (i : ℕ) (hi : 0 < i), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) →
      m.powFn a i ≠ 0 ∧ IsDivOf k F (m.powFn a i) (D - (m.pow i hi).Q • HDiv.push (m.pow i hi).pi.inv D)

def PowFunctionValue (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) →
      ∀ (i : ℕ) (x : HPlace k F), 0 < i → (HPlace.push m.pi)^[i] x = x → (∀ j < i, D ((HPlace.push m.pi)^[j] x) = 0) →
      PlaceValue₂ x (m.powFn a i) = DivisorValue a (PlaceOrbitSum m.pi i x)

def TraceOfLineQuotient : Prop :=
  ∀ (K W ι : Type u) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (W0 : Submodule K W) (S : Finset ι) (Wx : ι → Submodule K W) (d : ι → K) (U : W →ₗ[K] W)
    (hU0 : ∀ w ∈ W0, U w ∈ W0),
    (∀ i ∈ S, W0 ≤ Wx i) → (∀ i ∈ S, Module.finrank K (Wx i) = Module.finrank K W0 + 1) →
    W0 ⊔ ⨆ i ∈ S, Wx i = ⊤ → Module.finrank K W = Module.finrank K W0 + S.card →
    (∀ i ∈ S, ∀ w ∈ Wx i, U w - d i • w ∈ W0) →
    LinearMap.trace K W U = LinearMap.trace K W0 (U.restrict hU0) + ∑ i ∈ S, d i

def NewtonIdentitiesDet : Prop :=
  ∀ (K V : Type u) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : V →ₗ[K] V) (c : ℕ → K), c 0 = 1 →
    (∀ n : ℕ, 0 < n → n ≤ Module.finrank K V → (n : K) ≠ 0) →
    (∀ n : ℕ, 0 < n → n ≤ Module.finrank K V →
      (n : K) * c n = - ∑ i ∈ Finset.Icc 1 n, LinearMap.trace K V (A ^ i) * c (n - i)) →
    LinearMap.det (-A) = c (Module.finrank K V)

def EulerProductRecursion : Prop :=
  ∀ (K P : Type u) [CommRing K] (σ : Equiv.Perm P) (χ : (P →₀ ℤ) → K) (n0 : ℕ),
    (∀ i : ℕ, 0 < i → {x : P | (σ ^ i) x = x}.Finite) → χ 0 = 1 →
    (∀ E E' : P →₀ ℤ, (∀ x, 0 ≤ E x) → (∀ x, 0 ≤ E' x) →
      (∀ x, E x ≠ 0 ∨ E' x ≠ 0 → ∃ i : ℕ, 0 < i ∧ i ≤ n0 ∧ (σ ^ i) x = x) →
      χ (E + E') = χ E * χ E') →
    ∀ n : ℕ, 0 < n → n ≤ n0 →
      (n : K) * ∑ᶠ E ∈ {E : P →₀ ℤ | (∀ x, 0 ≤ E x) ∧ (∀ x, E (σ x) = E x) ∧
          E.sum (fun _ e => e) = (n : ℤ)}, χ E =
      ∑ i ∈ Finset.Icc 1 n,
        (∑ᶠ x ∈ {x : P | (σ ^ i) x = x}, χ (∑ j ∈ Finset.range i, Finsupp.single ((σ ^ j) x) 1)) *
        ∑ᶠ E ∈ {E : P →₀ ℤ | (∀ x, 0 ≤ E x) ∧ (∀ x, E (σ x) = E x) ∧
          E.sum (fun _ e => e) = ((n - i : ℕ) : ℤ)}, χ E

def DivisorEvalMul (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (a : F) (E E' : HDiv k F), (∀ V, E V ≠ 0 → PlaceValue₂ V a ≠ 0) → (∀ V, E' V ≠ 0 → PlaceValue₂ V a ≠ 0) →
      DivisorValue a (E + E') = DivisorValue a E * DivisorValue a E'

def ValueNeZeroOffDivisor (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (a : F) (B : HDiv k F) (V : HPlace k F), a ≠ 0 → IsDivOf k F a B → B V = 0 → PlaceValue₂ V a ≠ 0

def CharCoefEqDivisorSum (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → UnitFunctionIsConstant.{u} q → PlacesDegreeOne.{u} q → ∀ (M D : HDiv k F) (a : F), m.IsTraceFormulaDatum g M D a →
      m.cCoef g (m.ch (-(HDiv.push m.pi.inv M))) =
        ∑ᶠ E ∈ {E : HDiv k F | m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E.deg = g - 1}, DivisorValue a E

def FrobeniusDatumExists (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → MovingLemma.{u} q → FrobeniusPowFixedPlacesFinite.{u} q → ∀ M : HDiv k F, m.InKer M → ∃ (D : HDiv k F) (a : F), m.IsTraceFormulaDatum g M D a

def TwistedActionSurjective (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ (P P' : KaehlerDifferential k F →+ KaehlerDifferential k F), IsAutActionOnForms m.pi P → IsAutActionOnForms m.pi.inv P' → ∀ (D : HDiv k F) (a : F), a ≠ 0 →
      IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → ∀ η ∈ BoundedPoleForms k F ((m.Q : ℤ) • D), ∃ ω ∈ BoundedPoleForms k F D, P (a • ω) = η

def CartierInjectiveClassInvariant (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C → ∀ D₁ D₂ : HDiv k F, D₁ - D₂ ∈ Prin k F →
      (∀ ω ∈ BoundedPoleForms k F ((q : ℤ) • D₁), C ω = 0 → ω = 0) → ∀ ω ∈ BoundedPoleForms k F ((q : ℤ) • D₂), C ω = 0 → ω = 0

def CharCoefFrobeniusPow (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → UnitFunctionIsConstant.{u} q → MovingLemma.{u} q → ∀ X : HDiv k F, m.InKer X →
      m.cCoef g (m.ch (HDiv.push m.pi.inv X)) ^ m.Q = m.cCoef g (m.ch X)

def TraceFormulaOfStages (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → RiemannRochForForms.{u} q → PlacesDegreeOne.{u} q → PrincipalDivisorDegreeZero₅.{u} q → RegularFunctionsNullstellensatz.{u} q → RegularFunctionsSeparatePlaces₂.{u} q →
      FormSectionsMonoMul.{u} q → TwistedCartierLinear.{u} q → TwistedCartierPoleBound.{u} q → TwistedTraceStable.{u} q → TwistedTraceFrobeniusInvariant.{u} q → TwistedTraceLinear.{u} q →
      FrobeniusDifferencesUnitIdeal₂.{u} q → TwistedCartierResidue.{u} q → SimplePoleSectionsSum.{u} q → TraceOfLineQuotient.{u} →
      ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P →
    ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
    ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → (∀ V ∈ S, D V = 0) →
    D.deg = 0 → D ∉ Prin k F → DifferentialSpaceTrace (TwistedCartierOperator C P m.s a) D = - ∑ x ∈ S, PlaceValue₂ x a

def PowTraceFormulaOfStages (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → FrobeniusPowFixedPlacesFinite.{u} q → AutActsOnForms.{u} q → TraceFormulaOfStages.{u} q → TwistedCartierLinear.{u} q → TwistedCartierPoleBound.{u} q → FormActionPow.{u} q →
      PlaceActionPow.{u} q → TwistedCartierPow.{u} q → PowFunctionDivisor.{u} q → PowFunctionValue.{u} q →
      ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P → ∀ (M D : HDiv k F) (a : F), m.IsTraceFormulaDatum g M D a →
      D.deg = 0 → D ∉ Prin k F → ∀ L : BoundedPoleForms k F D →ₗ[k] BoundedPoleForms k F D, (∀ ω, (L ω : KaehlerDifferential k F) = TwistedCartierOperator C P m.s a ω) →
      ∀ i : ℕ, 0 < i → (i : ℤ) < g →
        LinearMap.trace k (BoundedPoleForms k F D) (L ^ i) =
          - ∑ᶠ x ∈ {x : HPlace k F | (HPlace.push m.pi)^[i] x = x}, DivisorValue a (PlaceOrbitSum m.pi i x)

def DetFormulaOfStages (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → RiemannRochForForms.{u} q → FrobeniusPowFixedPlacesFinite.{u} q → PlacesDegreeOne.{u} q → UnitFunctionIsConstant.{u} q → PrincipalDivisorDegreeZero₅.{u} q →
      NewtonIdentitiesDet.{u} → EulerProductRecursion.{u} → PowTraceFormulaOfStages.{u} q → FormSectionsDimNonprincipal.{u} q → CharCoefEqDivisorSum.{u} q → DivisorEvalMul.{u} q → ValueNeZeroOffDivisor.{u} q →
      ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P → ∀ (M D : HDiv k F) (a : F), m.IsTraceFormulaDatum g M D a →
      D.deg = 0 → D ∉ Prin k F → ∀ L : BoundedPoleForms k F D →ₗ[k] BoundedPoleForms k F D, (∀ ω, (L ω : KaehlerDifferential k F) = TwistedCartierOperator C P m.s a ω) →
      LinearMap.det (-L) = m.cCoef g (m.ch (-(HDiv.push m.pi.inv M)))

end O
end PadicSections
