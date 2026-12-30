import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.MainStatement
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R : Type}
structure IsStrictRingLocalization [CommRing R] (sh : B →*₀ ℂ_[l]) (ϖ : k.1) (q : ℕ) (al : k.1 →+* R) (A : Subring R) (pr : A →+* O) (te : O →* A)
    (θ : R →+* ℂ_[l]) : Prop where
  gen : (∀ y, ∃ a ∈ A, ∃ c, y = al c * a) ∧ ∀ y, (∀ n, ∃ b ∈ A, y = al ϖ ^ n * b) → y = 0
  cst : ∀ c : k.1, θ (al c) = c ∧ (‖(c : ℂ_[l])‖ ≤ 1 → al c ∈ A)
  str : (∀ b, pr (te b) = b ∧ θ (te b) = sh b) ∧ (∀ a : A, ‖θ a‖ ≤ 1 ∧ (pr a = 0 ↔ ∃ b ∈ A, a.1 = al ϖ * b)) ∧
    ∀ a : ℕ → A, ∃ s : R, ∀ N, ∃ b ∈ A, s = ∑ n ∈ Finset.range N, al ϖ ^ n * a n + al ϖ ^ N * b
  lft : ∀ g : O →+* O, (∀ (c : k.1) h, g (pr ⟨al c, h⟩) = pr ⟨al c, h⟩) → ∃ G : R →+* R, (∀ c, G (al c) = al c) ∧
    ∀ a : A, ∃ h : G a ∈ A, pr ⟨_, h⟩ = g (pr a)
variable [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)
def BmaxPeriodRing.IsTeichmullerThetaPair (te : O →* D.A) (θ : R →+* ℂ_[l]) : Prop :=
  (∀ b, D.pr (te b) = b ∧ θ (te b) = sh b) ∧ (∀ c, θ (D.al c) = c) ∧ ∀ y, ‖θ y‖ ≤ ‖y‖
structure BmaxPeriodRing.PeriodLimitHypotheses (θ : R →+* ℂ_[l]) (X : R) (u : Au l → R) : Prop where
  th : (∀ c, θ (D.al c) = c) ∧ (∀ z, ∃ y, θ y = z ∧ ‖(ϖ : ℂ_[l])‖ * ‖y‖ ≤ ‖z‖) ∧
    ∀ y, ‖θ y‖ ≤ ‖y‖ ∧ ‖D.Φ y‖ ≤ ‖y‖ ∧ ‖X * y‖ = ‖y‖ ∧ (θ y = 0 ↔ X ∣ y)
  ga : ∀ σ, IsIsometryFixingField k σ → D.ac σ X = u σ * X ∧ ∀ y, θ (D.ac σ y) = σ (θ y) ∧ ‖D.ac σ y‖ ≤ ‖y‖ ∧ D.Φ (D.ac σ y) = D.ac σ (D.Φ y)
  tw : (∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ‖θ (u σ) - 1‖ ≤ ε) ∧ ∃ m > 0, ∃ b ≠ (0 : ℂ_[l]), ∀ σ, IsIsometryFixingField k σ → θ (u σ) ^ m * σ b = chi σ * b
  pp : ∀ (i : ℕ) y w, ‖y‖ ≤ 1 → ‖D.Φ y - X ^ (2 * i) * w‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (2 * i) → ‖D.Φ y‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ i
def BmaxPeriodRing.RowsLinearIndependent {I n : Type} [Fintype I] (y : I → n → R) : Prop := ∀ c : I → k.1, ∑ i, D.al (c i) • y i = 0 → c = 0
def BmaxPeriodRing.HasTwoPeriods (r : Au l → M2 l) : Prop := ∃ (m : ℕ) (w : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ_[l]) (y : Fin (m + 2) → Fin 2 → R),
  IsUnit w ∧ HasEntriesInSubfield k w ∧ D.RowsLinearIndependent y ∧ ∀ i, D.Φ ∘ y i = ∑ i', D.cl (w i i') • y i' ∧ ∀ σ, IsIsometryFixingField k σ → D.ac σ ∘ y i = y i ᵥ* (r σ).map D.cl
def bl {J : Type} (ρ : Matrix (Fin 2) (Fin 2) (Matrix J J ℂ_[l])) : Matrix (Fin 2 × J) (Fin 2 × J) ℂ_[l] := fun a b => ρ a.1 b.1 a.2 b.2
def IsRationalFamilyNearIdentity {n : Type} [DecidableEq n] (k : FinitePadicSubfield l) (U : Au l → Matrix n n ℂ_[l]) : Prop :=
  (∀ σ, IsIsometryFixingField k σ → HasEntriesInSubfield k (U σ)) ∧ ∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => EntriesNormLe₁₆ (U σ - 1) ε
def Cv {n P : Type} (Q : P → Prop) (U : ℕ → P → Matrix n n ℂ_[l]) (U₀ : P → Matrix n n ℂ_[l]) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ p, Q p → EntriesNormLe₁₆ (U i p - U₀ p) ε
def IsNonscalarDeformation {J P : Type} [Fintype J] [DecidableEq J] (k : FinitePadicSubfield l) (Q : P → Prop) (ρ : P → Matrix (Fin 2) (Fin 2) (Matrix J J ℂ_[l]))
    (r : P → M2 l) (u : Matrix J J ℂ_[l]) (v : J → ℂ_[l]) : Prop := IsUnit u ∧ HasEntriesInSubfield k u ∧ (∀ a, v a ∈ k.1) ∧ (∀ μ : ℂ_[l], u *ᵥ v ≠ μ • v) ∧
  ∀ σ, Q σ → HasEntriesInSubfield k (bl (ρ σ)) ∧ ∀ a b, IsNilpotent (ρ σ a b - r σ a b • 1) ∧ ρ σ a b *ᵥ v = r σ a b • v ∧ Commute (ρ σ a b) u ∧
    ∀ τ, Q τ → ∀ a' b', Commute (ρ σ a b) (ρ τ a' b')
end D
def U0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), IsClosed (k.1 : Set ℂ_[l]) ∧ IsCompact {c | c ∈ k.1 ∧ ‖c‖ ≤ 1} ∧
  ∃ ϖ q, IsUniformizerWithResiduePower k ϖ q ∧ (∀ a ∈ k.1, a ≠ 0 → ∃ i : ℤ, ‖a‖ = ‖(ϖ : ℂ_[l])‖ ^ i) ∧ ∃ ζ ∈ k.1, ζ ^ q = ζ ∧ ∀ a ∈ k.1, ‖a‖ = 1 → ∃ i : ℕ, ‖a - ζ ^ i‖ < 1
def M1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (θ₀ : WittVector l O →+* ℂ_[l]) (k : FinitePadicSubfield l) ϖ q,
  IsTiltOf O sh θ₀ → IsUniformizerWithResiduePower k ϖ q → ∃ (R : Type) (_ : CommRing R) (al : k.1 →+* R) (A : Subring R) (pr : A →+* O) (te : _) (θ : _), IsStrictRingLocalization sh ϖ q al A pr te θ
def RegularSequenceIdealPowers : Prop := ∀ (A O : Type) [CommRing A] [CommRing O] [IsDomain O] (pr : A →+* O) (p T : A), (∀ a, pr a = 0 ↔ p ∣ a) → (∀ a, p * a = 0 → a = 0) →
  pr T ≠ 0 → (∀ n a, (p * a ∈ Ideal.span {p, T} ^ (n + 1) ∨ T * a ∈ Ideal.span {p, T} ^ (n + 1)) → a ∈ Ideal.span {p, T} ^ n) ∧
  ((∀ a, (∀ n, p ^ n ∣ a) → a = 0) → (∀ b, (∀ n, pr T ^ n ∣ b) → b = 0) → ⨅ n, Ideal.span {p, T} ^ n = ⊥)
def BmaxPeriodRingExistence : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) ϖ q, IsUniformizerWithResiduePower k ϖ q → ∃ (B : Type) (_ : Field B) (O : ValuationSubring B) (sh : B →*₀ ℂ_[l])
  (R : Type) (_ : NormedCommRing R) (D : BmaxPeriodRing O sh k ϖ q R) (te : _) (θ : _), D.IsTeichmullerThetaPair te θ
def B1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ →
  (∀ b, D.Φ (te b) = te b ^ q) ∧ (∀ y, ‖D.Φ y‖ ≤ ‖y‖) ∧ ∀ σ, IsIsometryFixingField k σ → (∃ g : O →+* O, ∀ b, sh (g b) = σ (sh b) ∧ D.ac σ (te b) = te (g b)) ∧
    ∀ y, θ (D.ac σ y) = σ (θ y) ∧ ‖D.ac σ y‖ ≤ ‖y‖ ∧ D.Φ (D.ac σ y) = D.ac σ (D.Φ y)
def B2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ (t : O) (X : R), D.IsTeichmullerThetaPair te θ → sh t = ϖ →
  D.al ϖ * X = D.al ϖ - te t → (∀ y, ‖X * y‖ = ‖y‖ ∧ (θ y = 0 ↔ X ∣ y) ∧
    (‖y‖ ≤ 1 ↔ y ∈ closure (Subring.closure (insert X (D.A : Set R)) : Set R))) ∧
  ∀ (i : ℕ), ∀ a ∈ D.A, X ^ i ∣ a → ∃ b ∈ D.A, a = (D.al ϖ * X) ^ i * b
def B3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ (t : O) (X : R) (u : Au l → R), D.IsTeichmullerThetaPair te θ → sh t = ϖ →
  D.al ϖ * X = D.al ϖ - te t → (∀ σ, IsIsometryFixingField k σ → D.ac σ X = u σ * X) →
  (∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ‖θ (u σ) - 1‖ ≤ ε) ∧ ∃ m > 0, ∃ b ≠ (0 : ℂ_[l]), ∀ σ, IsIsometryFixingField k σ → θ (u σ) ^ m * σ b = chi σ * b
def B4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ → ∃ X u, D.PeriodLimitHypotheses θ X u
def CocycleSequenceStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (k : FinitePadicSubfield l) (U : Au l → Matrix n n ℂ_[l]) (y : ℕ → n → ℂ_[l]) (K : ℝ),
  (∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => EntriesNormLe₁₆ (U σ - 1) ε) → (∀ i, ‖y i‖ ≤ K) →
  (∀ ε > (0 : ℝ), ∃ N, ∀ i ≥ N, ∀ σ, IsIsometryFixingField k σ → ‖σ ∘ (y i - y N) - (y i - y N) ᵥ* U σ‖ ≤ ε) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (y ∘ φ)
def PeriodRingSharpMapStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) θ X u (n : Type) [Fintype n] [DecidableEq n] (U : Au l → Matrix n n ℂ_[l])
    (y : ℕ → n → R) (s : ℕ), D.PeriodLimitHypotheses θ X u → IsRationalFamilyNearIdentity k U → (∀ i, ‖y i‖ ≤ 1) →
  (∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ σ, IsIsometryFixingField k σ → ‖D.ac σ ∘ y i - y i ᵥ* (U σ).map D.cl‖ ≤ ε) →
  ∃ (φ : ℕ → ℕ) (w : ℕ → n → R), StrictMono φ ∧ CauchySeq fun i => y (φ i) - X ^ s • w i
def PeriodRingFirstStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) θ X u (n : Type) [Fintype n] [DecidableEq n] (w : Matrix n n ℂ_[l]),
  D.PeriodLimitHypotheses θ X u → IsUnit w → HasEntriesInSubfield k w → ∃ (s : ℕ) (K : ℝ), ∀ y z : n → R, ‖y‖ ≤ K * max ‖D.Φ ∘ y - y ᵥ* w.map D.cl‖ ‖y - X ^ s • z‖
def PeriodRingSecondStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) (I n : Type) [Fintype I] [Fintype n] (y : I → n → R), D.RowsLinearIndependent y →
  ∃ w : Matrix I I k.1, ∀ c : I → k.1, ‖∑ i, D.al (c i) • ∑ i', D.al (w i i') • y i'‖ = ‖fun i => (c i : ℂ_[l])‖
def L1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) θ X u (I n : Type) [Fintype I] [Fintype n] [DecidableEq n]
    (U : ℕ → Au l → Matrix n n ℂ_[l]) U₀ (w : ℕ → Matrix n n ℂ_[l]) w₀, D.PeriodLimitHypotheses θ X u → IsRationalFamilyNearIdentity k U₀ → IsUnit w₀ → HasEntriesInSubfield k w₀ → Cv (IsIsometryFixingField k) U U₀ →
  Tendsto w atTop (nhds w₀) → (∀ i, HasEntriesInSubfield k (w i) ∧ (∀ σ, IsIsometryFixingField k σ → HasEntriesInSubfield k (U i σ)) ∧ ∃ y : I → n → R, D.RowsLinearIndependent y ∧ ∀ a, D.IsPeriodRow (U i) (w i) (y a)) →
  ∃ y : I → n → R, D.RowsLinearIndependent y ∧ ∀ a, D.IsPeriodRow U₀ w₀ (y a)
def L2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) θ X u (J : Type) [Fintype J] [DecidableEq J] ρ r (w : Matrix J J ℂ_[l]) v
    (y : J → Fin 2 × J → R), D.PeriodLimitHypotheses θ X u → IsNonscalarDeformation k (IsIsometryFixingField k) ρ r w v → D.RowsLinearIndependent y →
  (∀ a, D.IsPeriodRow (fun σ => bl (ρ σ)) (bl (diagonal fun _ => w)) (y a)) → D.HasTwoPeriods r
def L3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) θ X u r, D.PeriodLimitHypotheses θ X u → (∀ σ, IsIsometryFixingField k σ → HasEntriesInSubfield k (r σ)) → D.HasTwoPeriods r →
  HasPureHodgeTateWeight (fun σ => !![(r σ).det]) 0 → HasPureHodgeTateWeight r 0
end PadicSections.G.HilbertFormsHodgeTate
