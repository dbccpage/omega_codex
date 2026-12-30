import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.IdempotentLifting
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
open RealQuadraticModularity (Fx)
section D
def wa {G A : Type} [Group G] [Ring A] (t : G → A) (g₀ : G) (x' s : A) (g : G) : A := s * (t (g₀ * g) - x' * t g)
def wz {G A : Type} [Group G] [Ring A] (a : G → A) (g h : G) : A := a (g * h) - a g * a h
def wr {G A : Type} [Group G] [Ring A] (t a : G → A) (g₁ h₁ : G) (s' : A) (g : G) : Matrix (Fin 2) (Fin 2) A :=
  !![a g, wz a g h₁ * s'; wz a g₁ g, t g - a g]
variable {l : ℕ} [Fact l.Prime]
def FrobeniusPowersDense₃ (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (N : ℕ) (W₂ : Subgroup AbsoluteGaloisGroupRat₄) : Prop :=
  ∀ g ∈ W₂, g ∈ closure {g' | ∃ h ∈ W₂, ∃ i > 0, g' = h ^ i ∧ ∃ π : 𝓞 (Fx W), IsFrobeniusAtDegreeOnePrime N h π}
def IsOddCyclotomicDeterminantRep (W : Subgroup AbsoluteGaloisGroupRat₄) (m : ℕ) (ρ : AbsoluteGaloisGroupRat₄ → M2 l) : Prop := IsOpenSubgroupMatrixRep W ρ ∧ ∀ g ∈ W, (ρ g).det = cc l g ^ (1 + 2 * m) ∧ ‖cc l g - 1‖ < 1
def okG (W : Subgroup AbsoluteGaloisGroupRat₄) (m : ℕ → ℕ) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) (n : ℕ) (la : ℂ_[l]) (e : AbsoluteGaloisGroupRat₄ → ℂ_[l]) : Prop :=
  ∃ ρ, IsOddCyclotomicDeterminantRep W (m n) ρ ∧ (∀ g ∈ W, (ρ g).trace = e g) ∧ L la ρ
def HasTraceOfRepresentationWith (k : FinitePadicSubfield l) (W : Subgroup AbsoluteGaloisGroupRat₄) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) (la : ℂ_[l]) (ρ : AbsoluteGaloisGroupRat₄ → M2 l) : Prop := la ∈ k.1 ∧ IsOpenSubgroupMatrixRep W ρ ∧
  (HasNoInvariantLine W ρ ∨ ∀ g ∈ W, (ρ g).IsDiag) ∧ ∃ ρ', L la ρ' ∧ ∀ g ∈ W, HasEntriesInSubfield k (ρ g) ∧ (ρ g).trace = (ρ' g).trace
def GaloisRepLocalCondition (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) (k₁ : FinitePadicSubfield l) (η : Au l → ℂ_[l]) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) : Prop :=
  IsCharacterCocycleOver k₁ η ∧ HasPureHodgeTateWeight (fun σ => !![η σ ^ 2 * chi σ]) 0 ∧ (∀ σ, IsIsometryFixingField k₁ σ → ProLSectionsOverRationals.rs ι σ ∈ W) ∧ ∀ (k : FinitePadicSubfield l) (q : ℕ), k₁.1 ≤ k.1 →
    ∃ (i : ℕ) (c : ℂ_[l]), 0 < i ∧ c ≠ 0 ∧ c ∈ k.1 ∧ ∀ la ρ, HasTraceOfRepresentationWith k W L la ρ →
      (∃ y ≠ 0, ∀ σ, IsIsometryFixingField k σ → σ ∘ y = y ᵥ* (η σ • ρ (ProLSectionsOverRationals.rs ι σ))) ∧
      ∀ (B : Type) [Field B] (O : ValuationSubring B) sh ϖ (R : Type) [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R),
        ∃ y ≠ 0, D.IsPeriodRow (fun σ => η σ • ρ (ProLSectionsOverRationals.rs ι σ)) ((c * la ^ i) • 1) y
def IsLimitOfSystems (k : FinitePadicSubfield l) (W : Subgroup AbsoluteGaloisGroupRat₄) (m : ℕ → ℕ) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) (r : AbsoluteGaloisGroupRat₄ → M2 l) {R : ℕ}
    (Z : EigensystemLimitData k (· ∈ W) (okG W m L) (fun g => (r g).trace) R) : Prop :=
  l ≠ 2 ∧ IsOddCyclotomicDeterminantRep W 0 r ∧ (∀ n, l ^ n ∣ m n) ∧ ∀ g ∈ W, HasEntriesInSubfield k (r g) ∧ IsNilpotent (Z.T₀ g - (r g).trace • 1)
end D
def Kf : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (R : ℕ), ∃ k' : FinitePadicSubfield l, k.1 ≤ k'.1 ∧ ∀ (P : Polynomial ℂ_[l]) z, P ≠ 0 → P.natDegree ≤ R →
  (∀ i, P.coeff i ∈ k.1) → P.eval z = 0 → z ∈ k'.1
def CoefficientExtensionExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (R : ℕ), ∃ k' : FinitePadicSubfield l, k.1 ≤ k'.1 ∧ ∀ (P : Type) (T : P → Matrix (Fin R) (Fin R) ℂ_[l]) (e : P → Fin R → ℂ_[l]) B,
  IsUnit B → (∀ p, HasEntriesInSubfield k (T p) ∧ T p * B = B * diagonal (e p)) → ∃ B', IsUnit B' ∧ HasEntriesInSubfield k' B' ∧ ∀ p, T p * B' = B' * diagonal (e p)
def FixedFieldEmbeddingStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)], TwoAdicTraceWeights.IsOpenContainingConjugations W →
  IsTotallyReal (Fx W) ∧ (∃! τ, InducesRealEmbedding j ι W τ) ∧ ∀ V τ, MultivariableSenOperator V → V τ = 1 → InducesRealEmbedding j ι W τ → 2 ≤ Module.finrank ℚ (Fx W) ∧
    ∃ ω : 𝓞 (Fx W), Pp l ω ∧ ‖ι (ω : Fx W)‖ < 1 ∧ 1 < ‖j (pw (V - 2) ω)‖
def Lo : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]), (∀ σ, Iso σ → (∀ c, ι (ProLSectionsOverRationals.rs ι σ c) = σ (ι c)) ∧ cc l (ProLSectionsOverRationals.rs ι σ) = chi σ ∧
    ∀ τ, Iso τ → ProLSectionsOverRationals.rs ι (σ * τ) = ProLSectionsOverRationals.rs ι σ * ProLSectionsOverRationals.rs ι τ) ∧ ∀ N ∈ nhds (1 : AbsoluteGaloisGroupRat₄), HoldsOnOpenSubgroup₂ fun σ => ProLSectionsOverRationals.rs ι σ ∈ N
def OpenSubgroupExistenceStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (W W₁ : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → N ≠ 0 → IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) →
  ∃ W₂ ≤ W₁, IsOpen (W₂ : Set AbsoluteGaloisGroupRat₄) ∧ FrobeniusPowersDense₃ W N W₂ ∧ ∀ g ∈ W₂, ‖cc l g - 1‖ < 1
def G1p : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (W₀ W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W₀)] (N R : ℕ) m L r ok (x : 𝓞 (Fx W₀) → ℂ_[l]) (Z : EigensystemLimitData k (IsPositiveDegreeOnePrimeOneMod N) ok x R),
  l ≠ 2 → FrobeniusPowersDense₃ W₀ N W → IsOddCyclotomicDeterminantRep W 0 r → (∀ n, l ^ n ∣ m n) → (∀ g ∈ W, HasEntriesInSubfield k (r g) ∧ ∀ π, IsFrobeniusAtDegreeOnePrime N g π → (r g).trace = x π) →
  (∀ π, IsPositiveDegreeOnePrimeOneMod N π → IsNilpotent (Z.T₀ π - x π • 1)) →
  (∀ n la e, ok n la e → ∃ ρ, IsOddCyclotomicDeterminantRep W (m n) ρ ∧ L la ρ ∧ ∀ g ∈ W, ∀ π, IsFrobeniusAtDegreeOnePrime N g π → (ρ g).trace = e π) → ∃ Z', IsLimitOfSystems (R := R) k W m L r Z'
def FixedFieldNormStatement : Prop := ∀ (W W' : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] [NumberField (Fx W')] (i : Fx W →+* Fx W') (N : ℕ) (π' : 𝓞 (Fx W')), TwoAdicTraceWeights.IsOpenContainingConjugations W' →
  (∀ c, (i c : HE.Cl ℚ) = c) → ∃ π : 𝓞 (Fx W), (∀ τ : HilbertQuasimodularForms.T (Fx W), τ (π : Fx W) = ∏ τ' : HilbertQuasimodularForms.T (Fx W') with τ'.comp i = τ, τ' (π' : Fx W')) ∧
    (∀ V : HilbertQuasimodularForms.T (Fx W) → ℤ, pw (fun τ => V (τ.comp i)) π' = pw V π ∧ (MultivariableSenOperator V → MultivariableSenOperator fun τ : HilbertQuasimodularForms.T (Fx W') => V (τ.comp i))) ∧ ∀ g, IsFrobeniusAtDegreeOnePrime N g π' → IsFrobeniusAtDegreeOnePrime N g π
def PartialWeightOneLimitReduction : Prop := SolubleBaseChangeStatement → HilbertGaloisRepExists → ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) ι W r, HasPartialWeightOneForm j ι W r → ∀ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) →
  ∃ W₂ ≤ W₁, ∃ k m L η R Z, GaloisRepLocalCondition ι W₂ k η L ∧ IsLimitOfSystems (R := R) k W₂ m L r Z
def DistinctEigenvaluesRepStatement : Prop := ∀ (G A : Type) [Group G] [Field A] (ρ : G →* Matrix (Fin 2) (Fin 2) A) (g₀ : G) (x x' : A), x ≠ x' → (ρ g₀).trace = x + x' →
  (ρ g₀).det = x * x' → ∀ a, a = wa (fun g => (ρ g).trace) g₀ x' (x - x')⁻¹ →
  ((∀ g h, wz a g h = 0) ↔ ∃ v ≠ 0, ∀ g, ∃ c : A, ρ g *ᵥ v = c • v) ∧
  ((∀ g h, wz a g h = 0) → ∀ g h, wz (fun g => (ρ g).trace - a g) g h = 0) ∧ ∀ g₁ h₁, wz a g₁ h₁ ≠ 0 →
    ∃ P : Matrix (Fin 2) (Fin 2) A, IsUnit P ∧ ∀ g, ρ g * P = P * wr (fun g => (ρ g).trace) a g₁ h₁ (wz a g₁ h₁)⁻¹ g
def IrreducibleHasRegularElement : Prop := ∀ (l : ℕ) [Fact l.Prime] (W : Subgroup AbsoluteGaloisGroupRat₄) (r : AbsoluteGaloisGroupRat₄ → M2 l), IsOpenSubgroupMatrixRep W r → HasNoInvariantLine W r → ∃ g ∈ W, (r g).trace ^ 2 ≠ 4 * (r g).det
def SquareRootsNearUnipotent : Prop := ∀ (l : ℕ) [Fact l.Prime] (R : ℕ) (k : FinitePadicSubfield l) (A : ℕ → Matrix (Fin R) (Fin R) ℂ_[l]) A₀, l ≠ 2 → (∀ n, HasEntriesInSubfield k (A n)) → Tendsto A atTop (nhds A₀) →
  IsNilpotent (A₀ - 1) → ∃ (S : ℕ → _) (S₀ : _), Tendsto S atTop (nhds S₀) ∧ IsNilpotent (S₀ - 1) ∧ (∀ v, A₀ *ᵥ v = v → S₀ *ᵥ v = v) ∧
    ∀ᶠ n in atTop, S n * S n = A n ∧ HasEntriesInSubfield k (S n) ∧ S n ∈ Algebra.adjoin ℂ_[l] {A n}
def G2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) W m L r (R : ℕ) (Z : EigensystemLimitData k (· ∈ W) (okG W m L) (fun g => (r g).trace) R), IsLimitOfSystems k W m L r Z → HasNoInvariantLine W r →
  ∃ (k' : FinitePadicSubfield l) (ρ : ℕ → AbsoluteGaloisGroupRat₄ → Matrix (Fin 2) (Fin 2) (Matrix (Fin R) (Fin R) ℂ_[l])) (ρ₀ : _) (r' : AbsoluteGaloisGroupRat₄ → M2 l) (P : M2 l), k.1 ≤ k'.1 ∧ IsUnit P ∧ HasEntriesInSubfield k' P ∧
    (∀ g ∈ W, r g * P = P * r' g) ∧ IsOpenSubgroupMatrixRep W (fun g => bl (ρ₀ g)) ∧ Cv (· ∈ W) (fun n g => bl (ρ n g)) (fun g => bl (ρ₀ g)) ∧
    IsNonscalarDeformation k' (· ∈ W) ρ₀ r' Z.u₀ Z.v ∧ ∀ᶠ n in atTop, ∃ (B : _) (la : Fin R → ℂ_[l]) (s : Fin R → AbsoluteGaloisGroupRat₄ → M2 l), IsUnit B ∧ HasEntriesInSubfield k' B ∧
      Z.u n * B = B * diagonal la ∧ (∀ g ∈ W, ∀ a b, ρ n g a b * B = B * diagonal fun z => s z g a b) ∧ ∀ z, HasTraceOfRepresentationWith k' W L (la z) (s z)
def G3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) W m L r (R : ℕ) (Z : EigensystemLimitData k (· ∈ W) (okG W m L) (fun g => (r g).trace) R), IsLimitOfSystems k W m L r Z → ∀ ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l], IsOpenSubgroupMatrixRep W (fun g => diagonal (ψ g)) →
  (∀ g ∈ W, (r g).trace = ψ g 0 + ψ g 1) → (∃ g ∈ W, ψ g 0 ≠ ψ g 1) → (∀ g ∈ W, ψ g 0 * ψ g 1 = cc l g) ∧
  ∃ (k' : FinitePadicSubfield l) (la : ℕ → ℂ_[l]) (s : ℕ → AbsoluteGaloisGroupRat₄ → M2 l), k.1 ≤ k'.1 ∧ Cv (· ∈ W) s (fun g => diagonal (ψ g)) ∧ ∀ n, HasTraceOfRepresentationWith k' W L (la n) (s n)
def HBa : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) W m L r (R : ℕ) (Z : EigensystemLimitData k (· ∈ W) (okG W m L) (fun g => (r g).trace) R), IsLimitOfSystems k W m L r Z → ∀ ι η, GaloisRepLocalCondition ι W k η L → HasNoInvariantLine W r → IsProjectivelyTrivial fun σ => r (ProLSectionsOverRationals.rs ι σ)
def HBb : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) W m L r (R : ℕ) (Z : EigensystemLimitData k (· ∈ W) (okG W m L) (fun g => (r g).trace) R), IsLimitOfSystems k W m L r Z → ∀ ι η, GaloisRepLocalCondition ι W k η L → ∀ ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l], IsOpenSubgroupMatrixRep W (fun g => diagonal (ψ g)) →
  (∀ g ∈ W, (r g).trace = ψ g 0 + ψ g 1) → HasPureHodgeTateWeight (fun σ => !![ψ (ProLSectionsOverRationals.rs ι σ) 0 / ψ (ProLSectionsOverRationals.rs ι σ) 1]) 0
def O1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) ι W r, HasPartialWeightOneForm j ι W r → ∀ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) →
  ∃ g ∈ W ⊓ W₁, (r g).trace ^ 2 ≠ 4 * (r g).det
def NotStronglyIrreducibleCase : Prop := ∀ (l : ℕ) [Fact l.Prime] (W : Subgroup AbsoluteGaloisGroupRat₄) (k : FinitePadicSubfield l) (r : AbsoluteGaloisGroupRat₄ → M2 l), IsOpenSubgroupMatrixRep W r → (∀ g ∈ W, HasEntriesInSubfield k (r g)) → ¬ IsStronglyIrreducible₂ r →
  (∀ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) → ∃ g ∈ W ⊓ W₁, (r g).trace ^ 2 ≠ 4 * (r g).det) →
  ∃ W₂ ≤ W, ∃ (k' : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]), IsOpenSubgroupMatrixRep W₂ (fun g => diagonal (ψ g)) ∧ (∀ g ∈ W₂, (∀ i, ψ g i ∈ k'.1) ∧
    (r g).trace = ψ g 0 + ψ g 1 ∧ (r g).det = ψ g 0 * ψ g 1) ∧ (W₂ = W ∨ ∃ P, IsUnit P ∧ HasEntriesInSubfield k' P ∧ ∀ g ∈ W₂, r g * P = P * diagonal (ψ g))
def WeightZeroCharacterFinite : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → ℂ_[l]), l ≠ 2 →
  (∀ g, g ∈ W ↔ (l : ℤ_[l]) ^ (m + 1) ∣ PrimeExponentGaloisCohomology.cyc l g ^ 2 - 1) → IsOpenSubgroupMatrixRep W (fun g => !![ψ g]) → (∀ g ∈ W, ψ g ∈ k.1) →
  HasPureHodgeTateWeight (fun σ => !![ψ (ProLSectionsOverRationals.rs ι σ)]) 0 → ∃ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) ∧ ∀ g ∈ W₁, ψ g = 1
def SenOperatorScalar : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (U : Au l → M2 l), Coc k U → IsProjectivelyTrivial U → ∃ a : ℂ_[l], IsSen U (a • 1)
def FixedFieldTraceStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* PadicAlgCl l) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (N N' : ℕ) x V a, l ≠ 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W → l ∣ N → N ∣ N' →
  PadicProModularity.IsNormMultiplicativeIdealSystem W N x → PadicProModularity.IsSupportedCoefficientFamily l j W N x V ⊤ 1 a → a 1 = 1 ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N' π → HeckeTOperator V π (ct N' a) = a π • ct N' a ∧
    jc j (a π) = (x (Ideal.span {π}) : ℂ_[l]) * rt (jc j) V π
def NodeTraceRepresentationStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : HE.Cl ℚ →+* ℂ_[l]) e (X : F4 E e) U, PrimeExponentGaloisCohomology.PI l → PadicProModularity.FiniteSystemStatement l → ProLSectionsOverRationals.IsOddPrimeMatrixDatum ι X U → ∀ S s x, ProLSectionsOverRationals.IsUnramifiedWithFrobeniusPoints S s → ¬ Wall x →
  sm x < 1 ∨ 2 < sm x → ∃ (m : ℕ) (W W' : Subgroup AbsoluteGaloisGroupRat₄) (k : FinitePadicSubfield l) (r : AbsoluteGaloisGroupRat₄ → M2 l) (j : _), W' ≤ W ∧
    (∀ g, g ∈ W ↔ (l : ℤ_[l]) ^ (m + 1) ∣ PrimeExponentGaloisCohomology.cyc l g ^ 2 - 1) ∧ IsOpenSubgroupMatrixRep W r ∧ (∀ g ∈ W, HasEntriesInSubfield k (r g)) ∧ HasPartialWeightOneForm j ι W' r ∧
    Coc k (fun σ => U (ProLSectionsOverRationals.sg s (ProLSectionsOverRationals.rs ι σ)) x) ∧ HoldsOnOpenSubgroup₂ fun σ => ∃ c : ℂ_[l], U (ProLSectionsOverRationals.sg s (ProLSectionsOverRationals.rs ι σ)) x = c • r (ProLSectionsOverRationals.rs ι σ)
def JordanBlockEigensystemExistence : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), Nonempty (EigensystemLimitData k (fun _ : Unit => True) (fun n la _ => ‖la - 1‖ ≤ ((l : ℝ) ^ n)⁻¹) 1 2) ∧
  IsNonscalarDeformation k (fun _ : Unit => True) (fun _ => 1) (fun _ => 1) !![1, 1; 0, 1] ![0, 1]
def NonparallelWeightFormExistence : Prop := ∃ (W : Subgroup AbsoluteGaloisGroupRat₄) (_ : NumberField (Fx W)) (V : HilbertQuasimodularForms.T (Fx W) → ℤ) (M : ℕ) (a : 𝓞 (Fx W) → Qc),
  TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ MultivariableSenOperator V ∧ M ≠ 0 ∧ a ≠ 0 ∧ IsHilbertModularFormCoeffs (HilbertQuasimodularForms.Γ (Fx W) M) V a
end PadicSections.G.HilbertFormsHodgeTate
