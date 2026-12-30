import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedSections.PointMinusOne
import Gln.AnabelianGeometry.Foundations.Statements.TraceFunctions.Part01
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.RepresentationFromTrace
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.FrobeniusTraceSquares
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
section D
variable {l : ℕ} [Fact l.Prime]
def Xq (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (t : AbsoluteGaloisGroupRat₄ → ℂ_[l]) : Prop :=
  ∃ (N c : ℕ) (E : IntermediateField ℚ (HE.Cl ℚ)), N ≠ 0 ∧ l ∣ N ∧ FiniteDimensional ℚ E ∧ ∀ g ∈ W, ∀ u : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ →
    (N : 𝓞 (Fx W)) ∉ pu W u → (HE.InertAt g u → t g = 2) ∧
      (IsFrobeniusAtValuationSubring W g u → ∃ b, HenniartAlgebraicCharacters.IsIntegerWithBoundedConjugates E ((Ideal.absNorm (pu W u) : ℝ) ^ c) b ∧ t g ^ 2 = ι b)
def IsRankTwoRealization (U : TripodTowerAut l → NodeMatrixFamily l 3) {W₀ : Subgroup AbsoluteGaloisGroupRat₄} (s : ProLSectionsOverRationals.ProLSectionHom l W₀) (x : PruferNode l 3) (W : Subgroup AbsoluteGaloisGroupRat₄) (r : W →* GL (Fin 2) (PadicAlgCl l)) : Prop :=
  (∀ g, g ∈ W ↔ g ∈ W₀ ∧ CyclicCoverCharacterSums.FixesNodeUpToSign x g) ∧ ∀ g : W, (r g).1.det = PadicProModularity.cy l g.1 ∧ (CyclicCoverCharacterSums.mv g.1 x = x → ∃ θ : ℂ_[l], ‖θ - 1‖ < 1 ∧
    (r g).1.map (fun c => (c : ℂ_[l])) = θ • U (UnramifiedSectionData.sectionExtendedByOne s g.1) x)
def Two (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]) : Prop := l ≠ 2 ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W ∧
  IsOpenSubgroupMatrixRep W (fun g => diagonal (ψ g)) ∧ (∀ g ∈ W, ψ g 0 ∈ k.1 ∧ ψ g 0 * ψ g 1 = cc l g) ∧ Xq ι W fun g => ψ g 0 + ψ g 1
end D
def WeakArtinReciprocity : Prop := ∀ (l r N : ℕ) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (ψ : W →* Multiplicative (ZMod (l ^ r))), l.Prime → l ≠ 2 →
  IsOpen (W : Set AbsoluteGaloisGroupRat₄) → IsOpen (ψ.ker : Set W) → N ≠ 0 → l ∣ N →
  (∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), u ≠ ⊤ → (N : 𝓞 (Fx W)) ∉ pu W u → HE.InertAt g.1 u → ψ g = 1) →
  ∃ d : Ideal (𝓞 (Fx W)) → Multiplicative (ZMod (l ^ r)), (∀ (g : W) u, IsFrobeniusAtValuationSubring W g.1 u → (N : 𝓞 (Fx W)) ∉ pu W u → d (pu W u) = ψ g) ∧
    ∀ ν : 𝓞 (Fx W), (N : 𝓞 (Fx W)) ^ (r + 2) ∣ ν - 1 → ((CyclicCoverCharacterSums.fa W ν).map d).prod = 1
def FrobeniusSquaresFirstPart : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : HE.Cl ℚ →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), ProLSectionsOverRationals.IsOddPrimeMatrixDatum ι X U →
  ∀ (W₀ : Subgroup AbsoluteGaloisGroupRat₄) (S : Set (ValuationSubring ℚ)) (s : ProLSectionsOverRationals.ProLSectionHom l W₀) (x : PruferNode l 3), UnramifiedSectionData.IsUnramifiedWithFrobeniusPoints₂ S s → ¬ Wall x → sm x < 1 ∨ 2 < sm x →
  ∃ (W : Subgroup AbsoluteGaloisGroupRat₄) (_ : NumberField (Fx W)) (r : W →* GL (Fin 2) (PadicAlgCl l)) (j : Qc →+* PadicAlgCl l), IsRankTwoRealization U s x W r ∧ PadicProModularity.IsEisensteinTraceRep l W S r ∧
    Xq ι W (fun g => if h : g ∈ W then (((r ⟨g, h⟩).1.trace : PadicAlgCl l) : ℂ_[l]) else 0) ∧ ∀ W' ≤ W, ∀ [NumberField (Fx W')], TwoAdicTraceWeights.IsOpenContainingConjugations W' →
    ∃ (V : HilbertQuasimodularForms.T (Fx W') → ℤ) (τ₀ : HilbertQuasimodularForms.T (Fx W')) (N₀ : ℕ), MultivariableSenOperator V ∧ V τ₀ = 1 ∧ InducesRealEmbedding (jc j) ι W' τ₀ ∧ N₀ ≠ 0 ∧
      ∀ N : ℕ, N ≠ 0 → N₀ ∣ N → ∀ y, PadicProModularity.IsNormMultiplicativeIdealSystem W' N y → PadicProModularity.IdealSystemTraceCondition l W W' r N y → ∃ a, PadicProModularity.IsSupportedCoefficientFamily l j W' N y V ⊤ 1 a
def K1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]), Two ι W k ψ →
  ∃ (N c i : ℕ) (E : IntermediateField ℚ (HE.Cl ℚ)) (φ : Ideal (𝓞 (Fx W)) →* HE.Cl ℚ), N ≠ 0 ∧ l ∣ N ∧ 0 < i ∧ FiniteDimensional ℚ E ∧
    (∀ g ∈ W, ∀ u, IsFrobeniusAtValuationSubring W g u → (N : 𝓞 (Fx W)) ∉ pu W u → ι (φ (pu W u)) = ψ g 0 ^ (2 * i)) ∧
    HenniartAlgebraicCharacters.IsCongruenceCharacter N (fun ν : 𝓞 (Fx W) => ι (φ (Ideal.span {ν}))) ∧ ∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 →
      ι (φ 𝔭) ∈ k.1 ∧ HenniartAlgebraicCharacters.IsIntegerWithBoundedConjugates ⊤ ((Ideal.absNorm 𝔭 : ℝ) ^ c) (φ 𝔭) ∧ ∃ s ∈ E, ∃ t ∈ E, φ 𝔭 ^ 2 = s * φ 𝔭 + t
def K2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (n : (L →+* HE.Cl ℚ) → ℤ), IsTotallyReal L → N ≠ 0 →
  (∀ ε : (𝓞 L)ˣ, (N : 𝓞 L) ∣ (ε : 𝓞 L) - 1 → ∏ τ, τ ((ε : 𝓞 L) : L) ^ n τ = 1) → ∀ τ τ', n τ = n τ'
def CharacterPairProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]), Two ι W k ψ →
  HasPureHodgeTateWeight (fun σ => !![ψ (ProLSectionsOverRationals.rs ι σ) 0 / ψ (ProLSectionsOverRationals.rs ι σ) 1]) 0 → ∃ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) ∧ ∀ g ∈ W₁, ψ g 0 = ψ g 1
def FrobeniusSquaresAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : HE.Cl ℚ →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), PrimeExponentGaloisCohomology.PI l → PadicProModularity.FiniteSystemStatement l →
  ProLSectionsOverRationals.IsOddPrimeMatrixDatum ι X U → ∀ (W₀ : Subgroup AbsoluteGaloisGroupRat₄) (S : Set (ValuationSubring ℚ)) (s : ProLSectionsOverRationals.ProLSectionHom l W₀) (x : PruferNode l 3), UnramifiedSectionData.IsUnramifiedWithFrobeniusPoints₂ S s → ¬ Wall x → sm x < 1 ∨ 2 < sm x →
  ∃ (W W' : Subgroup AbsoluteGaloisGroupRat₄) (_ : NumberField (Fx W)) (k : FinitePadicSubfield l) (r : AbsoluteGaloisGroupRat₄ → M2 l) (j : Qc →+* ℂ_[l]), W' ≤ W ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ IsOpenSubgroupMatrixRep W r ∧
    (∀ g ∈ W, HasEntriesInSubfield k (r g) ∧ (r g).det = cc l g) ∧ Xq ι W (fun g => (r g).trace) ∧ HasPartialWeightOneForm j ι W' r ∧
    Coc k (fun σ => U (UnramifiedSectionData.sectionExtendedByOne s (ProLSectionsOverRationals.rs ι σ)) x) ∧ HoldsOnOpenSubgroup₂ fun σ => ∃ c : ℂ_[l], U (UnramifiedSectionData.sectionExtendedByOne s (ProLSectionsOverRationals.rs ι σ)) x = c • r (ProLSectionsOverRationals.rs ι σ)
def FrobeniusSquaresExample : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (k : FinitePadicSubfield l), l ≠ 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W →
  Two ι W k fun g => ![1, cc l g]
end PadicSections.G.FrobeniusTraceSquares
