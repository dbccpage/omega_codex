import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.TraceFunctions.FrobeniusSquares
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.FrobeniusTraceCharacters
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
section D
variable {l : ℕ} [Fact l.Prime]
def IsCyclotomicLevelSubgroup (l : ℕ) [Fact l.Prime] (m : ℕ) (H : Subgroup AbsoluteGaloisGroupRat₄) : Prop := l ≠ 2 ∧ ∀ g, g ∈ H ↔ (l : ℤ_[l]) ^ (m + 2) ∣ PrimeExponentGaloisCohomology.cyc l g - 1
def em (H : Subgroup AbsoluteGaloisGroupRat₄) (γ : AbsoluteGaloisGroupRat₄) : Fx H →+* HE.Cl ℚ := (γ : HE.Cl ℚ →+* HE.Cl ℚ).comp (algebraMap (Fx H) (HE.Cl ℚ))
def IsDegreeOneFrobenius (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (N : ℕ) (g : AbsoluteGaloisGroupRat₄) (u : ValuationSubring (HE.Cl ℚ)) (π : 𝓞 (Fx H)) : Prop :=
  g ∈ H ∧ IsFrobeniusAtValuationSubring H g u ∧ pu H u = Ideal.span {π} ∧ (nm π).Prime ∧ (N : 𝓞 (Fx H)) ∣ π - 1
def IsCharacterOfType (ι : HE.Cl ℚ →+* ℂ_[l]) (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (θ : AbsoluteGaloisGroupRat₄ → ℂ_[l]) (n : (Fx H →+* HE.Cl ℚ) → ℤ) : Prop :=
  IsOpenSubgroupMatrixRep H (fun g => !![θ g]) ∧ ∃ N i : ℕ, N ≠ 0 ∧ 0 < i ∧ ∀ g u π, IsDegreeOneFrobenius H N g u π → θ g ^ i = ι (∏ τ, τ (π : Fx H) ^ n τ) ^ i
def W0 (ι : HE.Cl ℚ →+* ℂ_[l]) (θ : AbsoluteGaloisGroupRat₄ → ℂ_[l]) : Prop := HasPureHodgeTateWeight (fun σ => !![θ (ProLSectionsOverRationals.rs ι σ)]) 0
def HasSmallIntegralTraceSquares (ι : HE.Cl ℚ →+* ℂ_[l]) (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (t : AbsoluteGaloisGroupRat₄ → ℂ_[l]) : Prop := FrobeniusTraceSquares.Xq ι H t ∧ (∀ g ∈ H, t g ≠ 0) ∧
  ∃ N : ℕ, N ≠ 0 ∧ ∀ g u π (b : HE.Cl ℚ), IsDegreeOneFrobenius H N g u π → t g ^ 2 = ι b → u.valuation b ≤ u.valuation (nm π : HE.Cl ℚ)
def Two (H : Subgroup AbsoluteGaloisGroupRat₄) (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]) : Prop :=
  IsOpenSubgroupMatrixRep H (fun g => diagonal (ψ g)) ∧ ∀ g ∈ H, ψ g 0 ∈ k.1 ∧ ψ g 0 * ψ g 1 = cc l g
def LocalCharacterCondition (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) (k₁ : FinitePadicSubfield l) (η : Au l → ℂ_[l]) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) : Prop :=
  IsCharacterCocycleOver k₁ η ∧ HasPureHodgeTateWeight (fun σ => !![η σ ^ 2 * chi σ]) 0 ∧ (∀ σ, IsIsometryFixingField k₁ σ → ProLSectionsOverRationals.rs ι σ ∈ W) ∧ ∀ (k : FinitePadicSubfield l) (q : ℕ), k₁.1 ≤ k.1 →
    ∃ (i : ℕ) (c : ℂ_[l]), 0 < i ∧ c ≠ 0 ∧ c ∈ k.1 ∧ ∀ la ρ, HasTraceOfRepresentationWith k W L la ρ → HasNoInvariantLine W ρ →
      ∀ (B : Type) [Field B] (O : ValuationSubring B) sh ϖ (R : Type) [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R),
        ∃ y ≠ 0, D.IsPeriodRow (fun σ => η σ • ρ (ProLSectionsOverRationals.rs ι σ)) ((c * la ^ i) • 1) y
end D
def GR' : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)]
    (V : HilbertQuasimodularForms.T (Fx W) → ℤ) (τ₀ : HilbertQuasimodularForms.T (Fx W)) (M : ℕ) (ω : 𝓞 (Fx W)), l ≠ 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W → MultivariableSenOperator V → V τ₀ = 1 → InducesRealEmbedding j ι W τ₀ → IsAdmissibleLevel₄ (Fx W) l M →
    Pp l ω → ‖ι (ω : Fx W)‖ < 1 →
  ∃ (N : ℕ) (W₁ : Subgroup AbsoluteGaloisGroupRat₄) (k₁ : FinitePadicSubfield l) (η : Au l → ℂ_[l]), N ≠ 0 ∧ M ∣ N ∧ W₁ ≤ W ∧ IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) ∧ IsCharacterCocycleOver k₁ η ∧
    HasPureHodgeTateWeight (fun σ => !![η σ ^ 2 * chi σ]) 0 ∧ (∀ m : ℕ, 1 ≤ m → HeckeSemisimplicity j M N (fun τ => V τ + 2 * m) ω) ∧
    ∀ (k : FinitePadicSubfield l) (q : ℕ), k₁.1 ≤ k.1 → ∃ (i : ℕ) (c : ℂ_[l]), 0 < i ∧ c ≠ 0 ∧ c ∈ k.1 ∧
      ∀ (m : ℕ) la a, 2 ≤ m → ‖ι (ω : Fx W)‖ ^ m < ‖j la‖ → IsSmallSlopeEigenform j M N (fun τ => V τ + 2 * m) ω la a → ∃ r, Tq j W₁ N m V a r ∧
        ∀ W₂ ≤ W₁, ∀ ρ, IsOpenSubgroupMatrixRep W₂ ρ → (∀ g ∈ W₂, HasEntriesInSubfield k (ρ g) ∧ (ρ g).trace = (r g).trace) → HasNoInvariantLine W₂ ρ →
          (∀ σ, IsIsometryFixingField k σ → ProLSectionsOverRationals.rs ι σ ∈ W₂) → j la ∈ k.1 →
          ∀ (B : Type) [Field B] (O : ValuationSubring B) sh ϖ (R : Type) [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R),
            ∃ y ≠ 0, D.IsPeriodRow (fun σ => η σ • ρ (ProLSectionsOverRationals.rs ι σ)) ((c * j la ^ i) • 1) y
def WeakFormImplication : Prop := HilbertGaloisRepExists → GR'
def OpenSubgroupForModulusExists : Prop := ∀ (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (N : ℕ), IsOpen (H : Set AbsoluteGaloisGroupRat₄) → N ≠ 0 → ∃ H₂ ≤ H, IsOpen (H₂ : Set AbsoluteGaloisGroupRat₄) ∧
  ∀ g ∈ H₂, g ∈ closure {g' | ∃ h ∈ H₂, ∃ i > (0 : ℕ), g' = h ^ i ∧ ∃ u π, IsDegreeOneFrobenius H N h u π}
def KillsCongruenceUnits (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (n : (Fx H →+* HE.Cl ℚ) → ℤ) : Prop := ∃ N : ℕ, N ≠ 0 ∧
  ∀ ε : (𝓞 (Fx H))ˣ, (N : 𝓞 (Fx H)) ∣ (ε : 𝓞 (Fx H)) - 1 → ∏ τ, τ ((ε : 𝓞 (Fx H)) : Fx H) ^ n τ = 1
def A1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]), l ≠ 2 → Two H k ψ →
  FrobeniusTraceSquares.Xq ι H (fun g => ψ g 0 + ψ g 1) → ∃ (I : ℕ) (n : _), 0 < I ∧ IsCharacterOfType ι H (fun g => (ψ g 0 / ψ g 1) ^ I) n ∧ KillsCongruenceUnits H n
def K3 : Prop := ∀ (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] n (c : AbsoluteGaloisGroupRat₄), KillsCongruenceUnits H n → TwoAdicTraceWeights.IsComplexConjugation₇ c → ∃ w : ℤ, ∀ γ, n (em H γ) + n (em H (c * γ)) = w
def TraceFunctionAuxProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (m I : ℕ) (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]) n, IsCyclotomicLevelSubgroup l m H → Two H k ψ →
  HasSmallIntegralTraceSquares ι H (fun g => ψ g 0 + ψ g 1) → IsCharacterOfType ι H (fun g => (ψ g 0 / ψ g 1) ^ I) n → n (em H 1) = 0
def N0 {l : ℕ} [Fact l.Prime] (m : ℕ) (y : PruferNode l 3) : Prop := ¬ Wall y ∧ l ^ (m + 2) • y = 0 ∧ CyclicCoverCharacterSums.ty y = 0
def NodeTypesSpan : Prop := ∀ (l m : ℕ) [Fact l.Prime] (H : Subgroup AbsoluteGaloisGroupRat₄) (ν : AbsoluteGaloisGroupRat₄ → ℤ) (c : AbsoluteGaloisGroupRat₄) (w : ℤ), IsCyclotomicLevelSubgroup l m H → TwoAdicTraceWeights.IsComplexConjugation₇ c → (∀ γ, ∀ h ∈ H, ν (γ * h) = ν γ) →
  (∀ γ, ν γ + ν (c * γ) = w) → ν 1 = 0 → ∃ (d : ℕ) (T : Finset (PruferNode l 3)) (a : PruferNode l 3 → ℤ), 0 < d ∧ (∀ y ∈ T, N0 m y) ∧
    ∀ γ, d * ν γ = ∑ y ∈ T, a y * CyclicCoverCharacterSums.ty (CyclicCoverCharacterSums.mv γ⁻¹ y)
def HasJacobiCharacters {l : ℕ} [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) : Prop := ∀ (m : ℕ) (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (y : PruferNode l 3), IsCyclotomicLevelSubgroup l m H → N0 m y →
  ∃ θ n, IsCharacterOfType ι H θ n ∧ (∀ γ, n (em H γ) = CyclicCoverCharacterSums.ty (CyclicCoverCharacterSums.mv γ⁻¹ y)) ∧ W0 ι θ
def JacobiCharacterExample : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : HE.Cl ℚ →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), ProLSectionsOverRationals.IsOddPrimeMatrixDatum ι X U → ∀ S (s : ProLSectionsOverRationals.ProLSectionHom l ⊤), ProLSectionsOverRationals.IsUnramifiedWithFrobeniusPoints S s → HasJacobiCharacters ι
def W1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (H : Subgroup AbsoluteGaloisGroupRat₄) (θ θ' : AbsoluteGaloisGroupRat₄ → ℂ_[l]) (i : ℕ), 0 < i → IsOpenSubgroupMatrixRep H (fun g => !![θ g]) →
  (∀ g ∈ H, θ g ^ i = θ' g) → W0 ι θ' → W0 ι θ
def JacobiCharacterConsequence : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (m : ℕ) θ n, HasJacobiCharacters ι → IsCyclotomicLevelSubgroup l m H → IsCharacterOfType ι H θ n → KillsCongruenceUnits H n → n (em H 1) = 0 → W0 ι θ
def C2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup AbsoluteGaloisGroupRat₄) (k : FinitePadicSubfield l) (r : AbsoluteGaloisGroupRat₄ → M2 l), IsOpenSubgroupMatrixRep H r → ¬ IsStronglyIrreducible₂ r →
  (∀ g ∈ H, HasEntriesInSubfield k (r g) ∧ (r g).det = cc l g ∧ (r g).trace ≠ 0) →
  (∀ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) → ∃ g ∈ H ⊓ W₁, (r g).trace ^ 2 ≠ 4 * (r g).det) →
  ∃ k' ψ, Two H k' ψ ∧ ∀ g ∈ H, (r g).trace = ψ g 0 + ψ g 1
def TraceConditionAtNodes : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (m : ℕ) (k : FinitePadicSubfield l) (r : AbsoluteGaloisGroupRat₄ → M2 l), HasJacobiCharacters ι → IsCyclotomicLevelSubgroup l m H → IsOpenSubgroupMatrixRep H r → ¬ IsStronglyIrreducible₂ r →
  (∀ g ∈ H, HasEntriesInSubfield k (r g) ∧ (r g).det = cc l g) → HasSmallIntegralTraceSquares ι H (fun g => (r g).trace) →
  ∀ (W₂ : Subgroup AbsoluteGaloisGroupRat₄) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]), IsOpenSubgroupMatrixRep W₂ (fun g => diagonal (ψ g)) → (∀ g ∈ W₂, (r g).trace = ψ g 0 + ψ g 1) →
    W0 ι fun g => ψ g 0 / ψ g 1
def TraceFunctionAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : HE.Cl ℚ →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), PrimeExponentGaloisCohomology.PI l → PadicProModularity.FiniteSystemStatement l → ProLSectionsOverRationals.IsOddPrimeMatrixDatum ι X U → ∀ S s x, ProLSectionsOverRationals.IsUnramifiedWithFrobeniusPoints S s → ¬ Wall x →
  sm x < 1 ∨ 2 < sm x → ∃ (m : ℕ) (W W' H : Subgroup AbsoluteGaloisGroupRat₄) (_ : NumberField (Fx H)) (k : FinitePadicSubfield l) (r : AbsoluteGaloisGroupRat₄ → M2 l) (j : Qc →+* ℂ_[l]), W' ≤ W ∧
    (∀ g, g ∈ W ↔ (l : ℤ_[l]) ^ (m + 1) ∣ PrimeExponentGaloisCohomology.cyc l g ^ 2 - 1) ∧ IsOpenSubgroupMatrixRep W r ∧ (∀ g ∈ W, HasEntriesInSubfield k (r g) ∧ (r g).det = cc l g) ∧ HasPartialWeightOneForm j ι W' r ∧
    Coc k (fun σ => U (ProLSectionsOverRationals.sg s (ProLSectionsOverRationals.rs ι σ)) x) ∧ (HoldsOnOpenSubgroup₂ fun σ => ∃ c : ℂ_[l], U (ProLSectionsOverRationals.sg s (ProLSectionsOverRationals.rs ι σ)) x = c • r (ProLSectionsOverRationals.rs ι σ)) ∧
    IsCyclotomicLevelSubgroup l m H ∧ HasSmallIntegralTraceSquares ι H fun g => (r g).trace
def OpenSubgroupTraceReduction : Prop := SolubleBaseChangeStatement → GR' → ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) ι W r, HasPartialWeightOneForm j ι W r → ∀ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) →
  ∃ W₂ ≤ W₁, ∃ k m L η R Z, LocalCharacterCondition ι W₂ k η L ∧ IsLimitOfSystems (R := R) k W₂ m L r Z
def HBa : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) W m L r (R : ℕ) (Z : EigensystemLimitData k (· ∈ W) (okG W m L) (fun g => (r g).trace) R), IsLimitOfSystems k W m L r Z →
  ∀ ι η, LocalCharacterCondition ι W k η L → HasNoInvariantLine W r → IsProjectivelyTrivial fun σ => r (ProLSectionsOverRationals.rs ι σ)
def TraceFunctionMainReduction : Prop := SolubleBaseChangeStatement → GR' → (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → PrimeExponentGaloisCohomology.PI l ∧ PadicProModularity.FiniteSystemStatement l) → ProLSectionsOverRationals.H1
end PadicSections.G.FrobeniusTraceCharacters
