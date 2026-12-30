import Gln.AnabelianGeometry.Foundations.RigidGeometry.RobbaRing.FrobeniusConnectionModules
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.HypothesisInstances
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusConnectionModule

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots AffineCurveCorrespondences

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (E : Polynomial ℤ) (a : ℕ) {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K))

def A4 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ R : Subring A.Γ, A.π ∈ R → (∀ x, ∃ r ∈ R, A.π ∣ x - r ∨ A.π ∣ x * r - 1) → ∀ P : A.M, P.det ≠ 0 →
  ∃ (S : A.M) (U : A.Mˣ) (e : ℕ), HasEntriesInSubring₂ A R S ∧ S.det = A.π ^ e ∧ P = S * U
def A3 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ Φ : A.M, A.π ^ 2 ∣ Φ.det → (∃ u v, IsUnit ((Φ * Φ.map A.φ) u v)) ∨ ∃ P Φ' : A.M, P.det ≠ 0 ∧ Φ * P.map A.φ = A.π • (P * Φ')
def A5 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ d (o : FrobeniusConnection A) (P : A.M) (b c : A.Γˣ) B, IsFrobeniusCompatibleDerivation A d → o.IsHorizontal₂ d → P.det ≠ 0 →
  o.Φ * P.map A.φ = A.π ^ o.j • (P * !![(b : A.Γ), B; 0, (A.Q : A.Γ) * c]) → ∃ (r : ℕ) (N : A.M), 1 ≤ r ∧
    o.IsChangeOfBasis d ⟨0, !![(b : A.Γ), A.π ^ r * B; 0, (A.Q : A.Γ) * c], N⟩ (P * !![1, 0; 0, A.π ^ r])

def UnitLocalizedSpan (y : HE.Cl K) (Y : Finset (kF (K := K) p)) {r : ℕ} (m : Fin r → A.Γ) : Set A.Γ := {x | ∃ (z : A.Γ) (C : ℕ), IsOverconvergentRational p E a ι y Y C z ∧ IsUnit z ∧ z * x ∈ OverconvergentSpan p E a ι y Y m}
def LocalizedSpanAway (y : HE.Cl K) (Y : Finset (kF (K := K) p)) {r : ℕ} (m : Fin r → A.Γ) (Y' : Finset (kF (K := K) p)) : Set A.Γ :=
  {x | ∃ (z : A.Γ) (C : ℕ), IsOverconvergentRational p E a ι y Y C z ∧ (∀ w, Off p y Y' w → ∃ u ∈ DigitsInValuationSubring p E ι w, z * u = 1) ∧ z * x ∈ OverconvergentSpan p E a ι y Y m}
def FrameCharacterData {H : Subgroup (HE.GK K)} (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (y : HE.Cl K) (Y : Finset (kF (K := K) p)) {r : ℕ} (m : Fin r → A.Γ)
    (d : A.Γ →+ A.Γ) (τ δ : H → RamifiedWittVector p E (kF (K := K) p)) (o : FrobeniusConnection A) : Prop := (∃ C, IsFiniteEtaleModel p E a ι y Y C m) ∧ (∀ w, Off p y Y w → Gd F₁ S₁ w) ∧ Iso p E a ι F₁ S₁ y Y m d τ δ o ∧
  ∀ w (g : H) (n : ℕ), Gd F₁ S₁ w → g.1 ∈ F₁.fixingSubgroup → HE.Fr p g.1 w n → ∃ u : (RamifiedWittVector p E (kF (K := K) p))ˣ, δ g = (p : RamifiedWittVector p E (kF (K := K) p)) ^ n * (u : RamifiedWittVector p E (kF (K := K) p))
def FrobeniusIterateProductMap {A' : FrobeniusPsiRing} (h : A.Γ →+* A'.Γ) (j : ℕ) (Φ : A.M) : A'.M := (((List.range j).map fun i => Φ.map (⇑A.φ)^[i]).prod).map h

def ForallFrameData (P : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (E : Polynomial ℤ) (_ : ℕ) (F₁ : IntermediateField K (HE.Cl K)) (_ : Set (ValuationSubring F₁)) (_ : HE.Cl K)
    (A : FrobeniusPsiRing) (_ : A.Γ →+* RamifiedWittVector p E (HE.Cl K)) (_ : A.Γ →+ A.Γ) (H : Subgroup (HE.GK K)) (_ _ : H → RamifiedWittVector p E (kF (K := K) p)), Prop) : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ =>
  ∀ (E : Polynomial ℤ) (a : ℕ) (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (y : HE.Cl K) (A : FrobeniusPsiRing) (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K))
    (d : A.Γ →+ A.Γ) (H : Subgroup (HE.GK K)) (τ δ : H → RamifiedWittVector p E (kF (K := K) p)), Eis p E → FiniteDimensional K F₁ → Set.Finite S₁ → IsPBasis₂ p F₁.toSubfield y → (∀ w, Gd F₁ S₁ w → IsIntegralPBasis p F₁.toSubfield y w) → F₁.fixingSubgroup ≤ H →
    (∀ c ∈ HE.kSet (K := K) p, c ∈ F₁ → c ^ p ^ a = c) → IsWittFrame p E (SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) a) y a A ι → IsFrobeniusCompatibleDerivation A d → P p K E a F₁ S₁ y A ι d H τ δ
def PlaceExceptionCondition {K : Type} [Field K] (F₁ : IntermediateField K (HE.Cl K)) (P : ValuationSubring (HE.Cl K) → Prop) : Prop := {v | ∃ w, w ≠ ⊤ ∧ w.comap (algebraMap F₁ (HE.Cl K)) = v ∧ ¬ P w}.Finite

def A1 : Prop := ForallFrameData fun p _ _ _ _ E a F₁ _ _ A ι _ _ τ δ => ∀ w (j j' e : ℕ) (Φ Φ' P : A.M) r, r ∈ DigitsInValuationSubring p E ι w → HasEntriesInSubring₂ A (DigitsInValuationSubring p E ι w) P → HasEntriesInSubring₂ A (DigitsInValuationSubring p E ι w) Φ' → P.det * r = A.π ^ e →
  A.π ^ j' • (Φ * P.map A.φ) = A.π ^ j • (P * Φ') → WittCochainLevelCondition p E a ι j F₁ Φ w τ δ → WittCochainLevelCondition p E a ι j' F₁ Φ' w τ δ
def A2 : Prop := ForallFrameData fun p _ _ _ _ E a F₁ _ y A ι _ _ _ _ => ∀ Y C r (m : Fin r → A.Γ), IsFiniteEtaleModel p E a ι y Y C m → ∃ R : Subring A.Γ, (R : Set A.Γ) = UnitLocalizedSpan p E a ι y Y m ∧ A.π ∈ R ∧
  (∀ x, (∃ z ∈ R, A.π ∣ x - z) ∧ (A.π * x ∈ R → x ∈ R)) ∧ ∀ x ∈ R, A.φ x ∈ R ∧ (∀ x', x * x' = 1 → x' ∈ R) ∧ PlaceExceptionCondition F₁ fun w => x ∈ DigitsInValuationSubring p E ι w
def A6a : Prop := ForallFrameData fun p _ K _ _ E a F₁ S₁ y A ι d H τ δ => ∀ Y r (m : Fin r → A.Γ) o, FrameCharacterData p E a ι F₁ S₁ y Y m d τ δ o →
  ∃ (P Φ : A.M) (u : A.Γˣ), P.det ≠ 0 ∧ o.Φ * P.map A.φ = A.π ^ o.j • (P * Φ) ∧ Φ.det = (A.Q : A.Γ) * u
def A6b : Prop := ForallFrameData fun p _ K _ _ E a F₁ S₁ y A ι d H τ δ => ∀ Y r (m : Fin r → A.Γ) o, FrameCharacterData p E a ι F₁ S₁ y Y m d τ δ o →
  ∀ (P Φ : A.M) w, P.det ≠ 0 → o.Φ * P.map A.φ = A.π ^ o.j • (P * Φ) → Gd F₁ S₁ w → ∃ U : A.Mˣ, HasTracesAndDeterminantsAt p E a ι F₁ ((↑U⁻¹ : A.M) * Φ * (↑U : A.M).map A.φ) w τ δ ∧
  (∀ Ψ, Φ * Ψ = (A.Q : A.Γ) • 1 → HasEntriesInSubring₂ A (DigitsInValuationSubring p E ι w) ((↑U⁻¹ : A.M).map A.φ * Ψ * (↑U : A.M))) ∧
  ∀ N, o.IsChangeOfBasis d ⟨0, Φ, N⟩ P → HasEntriesInSubring₂ A (DigitsInValuationSubring p E ι w) ((↑U⁻¹ : A.M) * ((↑U : A.M).map d + N * (↑U : A.M)))
def A6 : Prop := ForallFrameData fun p _ K _ _ E a F₁ S₁ y A ι d H τ δ => ∀ Y r (m : Fin r → A.Γ) o, FrameCharacterData p E a ι F₁ S₁ y Y m d τ δ o →
  (∃ w, Gd F₁ S₁ w ∧ IsOrdinaryPlace p E a F₁ τ w) → ∃ Φ Ψ N, CrystalMatrixHypotheses p E a ι F₁ S₁ d τ δ Φ Ψ N ∧ ∀ u v, Φ u v ∈ UnitLocalizedSpan p E a ι y Y m
def A9 : Prop := ForallFrameData fun p _ K _ _ E a F₁ S₁ y A ι d H τ δ => ∀ Y C r (m : Fin r → A.Γ) Φ Ψ N, IsFiniteEtaleModel p E a ι y Y C m → CrystalMatrixHypotheses p E a ι F₁ S₁ d τ δ Φ Ψ N →
  (∀ u v, Φ u v ∈ UnitLocalizedSpan p E a ι y Y m) → (∀ w (g : H) n, Gd F₁ S₁ w → g.1 ∈ F₁.fixingSubgroup → HE.Fr p g.1 w n → pw p E _ ∣ τ g - 1) →
  ∃ B : A.M, (∀ u v, B u v ∈ UnitLocalizedSpan p E a ι y Y m) ∧ PlaceExceptionCondition F₁ fun w => HasTracesAndDeterminantsAt p E a ι F₁ (!![1, 0; 0, 0] + A.π • B) w τ δ
def WittFrameExtensionSecond : Prop := ForallFrameData fun p _ K _ _ E a F₁ S₁ y A ι d H τ δ => ∀ (j : ℕ) (A' : FrobeniusPsiRing) ι' (h : A.Γ →+* A'.Γ), 1 ≤ j →
  IsWittFrame p E (SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) (a * j)) y (a * j) A' ι' → (∀ x, ι' (h x) = ι x) →
  (∀ Φ w, HasTracesAndDeterminantsAt p E a ι F₁ Φ w τ δ → HasTracesAndDeterminantsAt p E (a * j) ι' F₁ (FrobeniusIterateProductMap h j Φ) w τ δ) ∧
  ∀ d' Φ Ψ N, IsFrobeniusCompatibleDerivation A' d' → CrystalMatrixHypotheses p E a ι F₁ S₁ d τ δ Φ Ψ N → ∃ Ψ', CrystalMatrixHypotheses p E (a * j) ι' F₁ S₁ d' τ δ (FrobeniusIterateProductMap h j Φ) Ψ' (N.map h)
def WittFrameExtensionFirst : Prop := ForallFrameData fun p _ K _ _ E a F₁ S₁ y A ι d H τ δ => ∀ (j : ℕ) (A' : FrobeniusPsiRing) ι' (h : A.Γ →+* A'.Γ), 1 ≤ j →
  IsWittFrame p E (SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) (a * j)) y (a * j) A' ι' → (∀ x, ι' (h x) = ι x) →
  ∀ Y Y' C r (m : Fin r → A.Γ), IsFiniteEtaleModel p E a ι y Y C m → Y ⊆ Y' → (∀ c ∈ Y', c ^ (p ^ (a * j) - 1) = 1) →
  (∃ C', IsFiniteEtaleModel p E (a * j) ι' y Y' C' (⇑h ∘ m)) ∧ ∀ x ∈ LocalizedSpanAway p E a ι y Y m Y', h x ∈ OverconvergentSpan p E (a * j) ι' y Y' (⇑h ∘ m)
def SpanPlaceCondition : Prop := ForallFrameData fun p _ K _ _ E a F₁ S₁ y A ι d H τ δ => ∀ Y C r (m : Fin r → A.Γ) (T : Finset A.Γ) (P : ValuationSubring (HE.Cl K) → Prop),
  IsFiniteEtaleModel p E a ι y Y C m → (T : Set A.Γ) ⊆ UnitLocalizedSpan p E a ι y Y m → PlaceExceptionCondition F₁ P → ∃ (Y' : Finset (kF (K := K) p)) (R : Subring A.Γ), Y ⊆ Y' ∧ 0 ∉ Y' ∧
  (∀ w, Off p y Y' w → P w) ∧ (T : Set A.Γ) ⊆ R ∧ A.π ∈ R ∧ (R : Set A.Γ) ⊆ LocalizedSpanAway p E a ι y Y m Y' ∧ ∀ x ∈ R, A.φ x ∈ R

def ForallTraceData (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (E : Polynomial ℤ) (_ : ℕ) (F : IntermediateField K (HE.Cl K)) (_ : Set (ValuationSubring F)) (s : ℕ)
    (_ _ : Fin s → F.fixingSubgroup → EllAdicAlgClosure l) (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (_ : 𝒪 →+* kF (K := K) p) (_ : Subfield (EllAdicAlgClosure l)) (_ : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (E : Polynomial ℤ) (a : ℕ) (F : IntermediateField K (HE.Cl K)) (S : Set (ValuationSubring F)) (s : ℕ) (tr dt : Fin s → F.fixingSubgroup → EllAdicAlgClosure l)
                             (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (Fd : Subfield (EllAdicAlgClosure l)) (em : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)), FiniteDimensional K F → Set.Finite S → IsLocalHom r₀ → Out3 p l E a F S tr dt 𝒪 r₀ Fd em →
    (∀ i w (g : F.fixingSubgroup) (n : ℕ), Gd F S w → HE.Fr p g.1 w n → (∃ u : (RamifiedWittVector p E (kF (K := K) p))ˣ, em (dt i g) = (p : RamifiedWittVector p E (kF (K := K) p)) ^ n * (u : RamifiedWittVector p E (kF (K := K) p))) ∧
      ∀ k : ℕ, 1 ≤ k → 𝒪.valuation (tr i g) = 1 → 𝒪.valuation (tr i (g ^ k)) = 1) → P p l K E a F S s tr dt 𝒪 r₀ Fd em
def A7 : Prop := ForallTraceData fun p _ _ _ K _ _ E _ F S _ tr _ 𝒪 _ _ em => ∀ i, (∃ (w : ValuationSubring (HE.Cl K)) (g : F.fixingSubgroup) (n : ℕ), Gd F S w ∧ HE.Fr p g.1 w n ∧ 𝒪.valuation (tr i g) = 1) →
  ∀ (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (a₁ : ℕ), FiniteDimensional K F₁ → F ≤ F₁ → S₁.Finite → 1 ≤ a₁ →
    ∃ w, Gd F₁ S₁ w ∧ IsOrdinaryPlace p E a₁ F₁ (fun g => em (tr i g)) w
def FactorizationOutput : Prop := ForallTraceData fun p l _ _ _ _ _ E a F S _ tr dt 𝒪 r₀ Fd em => OutM p l E a F S tr dt 𝒪 r₀ Fd em

def Out3Inst : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (S : Set (ValuationSubring F)) (𝒪 : ValuationSubring (EllAdicAlgClosure l))
  (r₀ : 𝒪 →+* kF (K := K) p), FiniteDimensional K F → IsLocalHom r₀ → ∃ (d : F.fixingSubgroup → EllAdicAlgClosure l) (E : Polynomial ℤ) (a : ℕ) (Fd : _) (em : _),
    (∀ w g n, HE.Fr p g.1 w n → d g = (p : EllAdicAlgClosure l) ^ n) ∧ Out3 p l E a F S (fun _ : Fin 1 => fun g => 1 + d g) (fun _ => d) 𝒪 r₀ Fd em

def FactorizationFirstHalfReduction : Prop := A1 → A2 → A3 → A4 → OrdinaryCriterionOnMatrix → A6a
def FactorizationSecondHalfReduction : Prop := A1 → A4 → WittFrameIntegralLift → A6b
def FactorizationStepReduction : Prop := A1 → A2 → A4 → A5 → A6a → A6b → OrdinaryCriterionOnMatrix → U0 → A6
def FactorizationAuxiliaryReduction : Prop := A1 → A2 → FiniteConstantFieldStatement → A9
def SpanPlaceConditionReduction : Prop := A2 → SpanPlaceCondition
def FactorizationConsequence : Prop := ExistsLocalCoordinate → WittFrameOverPerfectField → D1 → A6 → FiniteConstantFieldStatement → A7
def FactorizationConclusionReduction : Prop := WittFrameOverPerfectField → WittFrameFieldChange → D1 → SpanPlaceCondition → A6 → A7 → WittFrameExtensionFirst → WittFrameExtensionSecond → A9 → FactorizationOutput
def AB3Of3 : Prop := FactorizationOutput → AB3Of
def Out3InstOf : Prop := MdE → MoreConstantsStatement → Out3Inst

end FrobeniusConnectionModule
end G
end PadicSections
