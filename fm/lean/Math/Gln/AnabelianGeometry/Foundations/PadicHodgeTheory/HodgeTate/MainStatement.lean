import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.RealCyclicChains
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.Part01
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.CharacterOnNorm
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
abbrev Qc := RealQuadraticModularity.Qb
abbrev AbsoluteGaloisGroupRat₄ := HE.GK ℚ
section F
variable {F : Type} [Field F] [NumberField F]
def G1 (F : Type) [Field F] [NumberField F] (M : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) F) :=
  Subgroup.closure {γ | (∃ a d : 𝓞 F, γ 0 0 = 1 + M * (a : F) ∧ γ 1 1 = 1 + M * (d : F)) ∧ γ 0 1 ∈ HilbertQuasimodularForms.dual (⊤ : Ideal (𝓞 F)) ∧
    ∀ ξ ∈ HilbertQuasimodularForms.dual (⊤ : Ideal (𝓞 F)), ∃ c : 𝓞 F, γ 1 0 * ξ = M * (c : F)}
def IsPolyGrowthPositiveCoeffs (A : 𝓞 F → Qc) : Prop := (∀ ν, A ν ≠ 0 → ν = 0 ∨ HilbertQuasimodularForms.Pos ν) ∧
  ∃ (C : ℝ) (c : ℕ), ∀ ν, ‖(A ν : ℂ)‖ ≤ (C * (1 + |((HilbertQuasimodularForms.Tr ν : ℤ) : ℝ)|)) ^ c
def IsHilbertModularFormCoeffs (Δ : Subgroup (SpecialLinearGroup (Fin 2) F)) (κ : HilbertQuasimodularForms.T F → ℤ) (A : 𝓞 F → Qc) : Prop :=
  IsPolyGrowthPositiveCoeffs A ∧ HilbertQuasimodularForms.IsHilbertModular Δ κ (HilbertQuasimodularForms.ev fun ν => (A ν : ℂ))
def pw (κ : HilbertQuasimodularForms.T F → ℤ) (ν : 𝓞 F) : Qc := epsilon fun b : Qc => (b : ℂ) = ∏ τ : HilbertQuasimodularForms.T F, ((τ (ν : F) : ℝ) : ℂ) ^ κ τ
def HeckeUOperator {R : Type} (μ : 𝓞 F) (A : 𝓞 F → R) : 𝓞 F → R := fun ν => A (μ * ν)
def HeckeVOperator {R : Type} [Zero R] (μ : 𝓞 F) (A : 𝓞 F → R) : 𝓞 F → R := fun ν => if h : μ ∣ ν then A h.choose else 0
def HeckeTOperator (κ : HilbertQuasimodularForms.T F → ℤ) (π : 𝓞 F) (A : 𝓞 F → Qc) : 𝓞 F → Qc := HeckeUOperator π A + pw (κ - 1) π • HeckeVOperator π A
def nm (π : 𝓞 F) : ℕ := Ideal.absNorm (Ideal.span {π})
def IsPositiveDegreeOnePrimeOneMod (N : ℕ) (π : 𝓞 F) : Prop := HilbertQuasimodularForms.Pos π ∧ (N : 𝓞 F) ∣ π - 1 ∧ (nm π).Prime
def Pp (l : ℕ) (ω : 𝓞 F) : Prop := HilbertQuasimodularForms.Pos ω ∧
  ∃ (𝔭 : Ideal (𝓞 F)) (a : ℕ), 𝔭.IsMaximal ∧ (l : 𝓞 F) ∈ 𝔭 ∧ Ideal.span {ω} = 𝔭 ^ (a + 1)
def MultivariableSenOperator (V : HilbertQuasimodularForms.T F → ℤ) : Prop := (∀ τ, V τ = 1 ∨ V τ = 2) ∧ (∃ τ, V τ = 1) ∧ ∃ τ, V τ = 2
def IsAdmissibleLevel₄ (F : Type) [Field F] [NumberField F] (l M : ℕ) : Prop := M ≠ 0 ∧ 4 * l * (discr F).natAbs ∣ M
variable {l : ℕ} [Fact l.Prime] (j : Qc →+* ℂ_[l])
def IsBoundedCoeffsOver (Ω : IntermediateField ℚ Qc) (A : 𝓞 F → Qc) : Prop := (∀ ν, A ν ∈ Ω) ∧ ∃ K : ℝ, ∀ ν, ‖j (A ν)‖ ≤ K
def rt (V : HilbertQuasimodularForms.T F → ℤ) (π : 𝓞 F) : ℂ_[l] := epsilon fun s => s ^ 2 = j (pw (V - 2) π) ∧ ‖s - 1‖ < 1
def IsSmallSlopeEigenform (M N : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) (la : Qc) (a : 𝓞 F → Qc) : Prop := ‖j (pw (κ - 2) ω)‖ < ‖j la‖ ^ 2 ∧
  ∃ A ≠ 0, IsHilbertModularFormCoeffs (G1 F M) κ A ∧ HeckeUOperator ω A = la • A ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π A = a π • A
def HeckeSemisimplicity (M N : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) : Prop := ∀ A (c : Qc), IsHilbertModularFormCoeffs (G1 F M) κ A →
  (∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π (HeckeTOperator κ π A - c • A) = c • (HeckeTOperator κ π A - c • A) → HeckeTOperator κ π A = c • A) ∧
  (‖j (pw (κ - 2) ω)‖ < ‖j c‖ ^ 2 → HeckeUOperator ω (HeckeUOperator ω A - c • A) = c • (HeckeUOperator ω A - c • A) → HeckeUOperator ω A = c • A)
structure B0 (V : HilbertQuasimodularForms.T F → ℤ) (M : ℕ) (A a : 𝓞 F → Qc) : Prop where
  fm : IsAdmissibleLevel₄ F l M ∧ A ≠ 0 ∧ IsHilbertModularFormCoeffs (G1 F M) V A ∧ ∃ Ω : IntermediateField ℚ Qc, FiniteDimensional ℚ Ω ∧ IsBoundedCoeffsOver j Ω A
  tp : ∀ π, IsPositiveDegreeOnePrimeOneMod M π → HeckeTOperator V π A = a π • A
  fs : ∃ p : Polynomial Qc, p.coeff 0 ≠ 0 ∧ ∀ ν, (p.sum fun i c => c * A ((l : 𝓞 F) ^ i * ν)) = 0
  ns : ∀ ω (μ : Qc), Pp l ω → HeckeUOperator ω A = μ • A → ∃ m > 0, μ ^ (2 * m) = pw (V - 2) ω ^ m
end F
section G
variable {l : ℕ} [Fact l.Prime]
abbrev M2 (l : ℕ) [Fact l.Prime] := Matrix (Fin 2) (Fin 2) ℂ_[l]
def cc (l : ℕ) [Fact l.Prime] (g : AbsoluteGaloisGroupRat₄) : ℂ_[l] := zc (PrimeExponentGaloisCohomology.cyc l g)
def IsOpenSubgroupMatrixRep {n : Type} [Fintype n] [DecidableEq n] (W : Subgroup AbsoluteGaloisGroupRat₄) (ρ : AbsoluteGaloisGroupRat₄ → Matrix n n ℂ_[l]) : Prop :=
  IsOpen (W : Set AbsoluteGaloisGroupRat₄) ∧ ρ 1 = 1 ∧ (∀ g ∈ W, ∀ h ∈ W, ρ (g * h) = ρ g * ρ h) ∧ ContinuousOn ρ W
def HasNoInvariantLine (W : Subgroup AbsoluteGaloisGroupRat₄) (ρ : AbsoluteGaloisGroupRat₄ → M2 l) : Prop := ¬ ∃ v ≠ 0, ∀ g ∈ W, ∃ c : ℂ_[l], ρ g *ᵥ v = c • v
def HasEntriesInSubfield {m n : Type} (k : FinitePadicSubfield l) (A : Matrix m n ℂ_[l]) : Prop := ∀ a b, A a b ∈ k.1
def IsFrobeniusAtDegreeOnePrime {W : Subgroup AbsoluteGaloisGroupRat₄} [NumberField (Fx W)] (N : ℕ) (g : AbsoluteGaloisGroupRat₄) (π : 𝓞 (Fx W)) : Prop := IsPositiveDegreeOnePrimeOneMod N π ∧
  ∃ u ≠ ⊤, HE.Fr (nm π) g u 1 ∧ u.valuation ((π : Fx W) : HE.Cl ℚ) < 1
def InducesRealEmbedding (j : Qc →+* ℂ_[l]) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) (τ : HilbertQuasimodularForms.T (Fx W)) : Prop :=
  ∀ (a : Fx W) (b : Qc), (b : ℂ) = ((τ a : ℝ) : ℂ) → ι a = j b
def Tq (j : Qc →+* ℂ_[l]) {W : Subgroup AbsoluteGaloisGroupRat₄} [NumberField (Fx W)] (W₁ : Subgroup AbsoluteGaloisGroupRat₄) (N m : ℕ) (V : HilbertQuasimodularForms.T (Fx W) → ℤ)
    (a : 𝓞 (Fx W) → Qc) (ρ : AbsoluteGaloisGroupRat₄ → M2 l) : Prop := IsOpenSubgroupMatrixRep W₁ ρ ∧ ∀ g ∈ W₁, (ρ g).det = cc l g ^ (1 + 2 * m) ∧
  ∀ π : 𝓞 (Fx W), IsFrobeniusAtDegreeOnePrime N g π → (ρ g).trace * rt j V π = j (a π)
def IsCharacterCocycleOver (k : FinitePadicSubfield l) (η : Au l → ℂ_[l]) : Prop := Coc k (fun σ => !![η σ]) ∧ ∀ σ, IsIsometryFixingField k σ → η σ ∈ k.1
end G
section B
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B]
def IsUniformizerWithResiduePower (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) : Prop := ϖ ≠ 0 ∧ ‖(ϖ : ℂ_[l])‖ < 1 ∧ (∃ f > 0, q = l ^ f) ∧
  ∀ a ∈ k.1, (‖a‖ < 1 → ‖a‖ ≤ ‖(ϖ : ℂ_[l])‖) ∧ (‖a‖ ≤ 1 → ‖a ^ q - a‖ < 1)
structure BmaxPeriodRing (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type) [NormedCommRing R] where
  al : k.1 →+* R
  A : Subring R
  pr : A →+* O
  ac : Au l → R →+* R
  Φ : R →+* R
  uf : IsUniformizerWithResiduePower k ϖ q ∧ (∃ θ : WittVector l O →+* ℂ_[l], IsTiltOf O sh θ) ∧ CompleteSpace R ∧ IsUltrametricDist R
  nr : ∀ y : R, (∀ c, ‖al c * y‖ = ‖(c : ℂ_[l])‖ * ‖y‖) ∧ (y ≠ 0 → ∃ i : ℤ, ‖y‖ = ‖(ϖ : ℂ_[l])‖ ^ i) ∧
    ∀ ε > (0 : ℝ), ∃ a ∈ A, ∃ c, ‖y - al c * a‖ ≤ ε
  cst : ∀ c : k.1, ‖(c : ℂ_[l])‖ ≤ 1 → ∃ h : al c ∈ A, ‖sh (pr ⟨_, h⟩) - c‖ < 1
  str : Function.Surjective pr ∧ (∀ a, pr a = 0 ↔ ∃ b ∈ A, a.1 = al ϖ * b) ∧
    ∀ a : ℕ → A, ∃ s : R, ∀ N, ∃ b ∈ A, s = ∑ n ∈ Finset.range N, al ϖ ^ n * a n + al ϖ ^ N * b
  idl : ∀ (a : A) (n : ℕ), ‖a.1‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n ↔ a ∈ Ideal.span {b : A | ‖sh (pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} ^ n
  act : ∀ σ, IsIsometryFixingField k σ → Continuous (ac σ) ∧ (∀ c, ac σ (al c) = al c) ∧ ∃ g : B ≃+* B, (∀ b, sh (g b) = σ (sh b)) ∧
    ∀ a : A, ∃ h : ac σ a ∈ A, (pr ⟨_, h⟩ : B) = g (pr a)
  frb : Continuous Φ ∧ (∀ c, Φ (al c) = al c) ∧ ∀ a : A, ∃ h : Φ a ∈ A, pr ⟨_, h⟩ = pr a ^ q
variable {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R : Type} [NormedCommRing R]
def BmaxPeriodRing.cl (D : BmaxPeriodRing O sh k ϖ q R) (c : ℂ_[l]) : R := if h : c ∈ k.1 then D.al ⟨c, h⟩ else 0
def BmaxPeriodRing.IsPeriodRow (D : BmaxPeriodRing O sh k ϖ q R) {n : Type} [Fintype n] (U : Au l → Matrix n n ℂ_[l]) (u : Matrix n n ℂ_[l]) (y : n → R) : Prop :=
  D.Φ ∘ y = y ᵥ* u.map D.cl ∧ ∀ σ, IsIsometryFixingField k σ → D.ac σ ∘ y = y ᵥ* (U σ).map D.cl
end B
def SolubleBaseChangeStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (V : HilbertQuasimodularForms.T (Fx W) → ℤ) (N M : ℕ)
    (a : 𝓞 (Fx W) → Qc), l ≠ 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W → MultivariableSenOperator V → N ≠ 0 → M ≠ 0 → a ≠ 0 → IsHilbertModularFormCoeffs (HilbertQuasimodularForms.Γ (Fx W) M) V a → (∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator V π a = a π • a) →
  ∃ (W' : Subgroup AbsoluteGaloisGroupRat₄) (_ : NumberField (Fx W')) (i : Fx W →+* Fx W') (M' : ℕ) (A a' : 𝓞 (Fx W') → Qc),
    W' ≤ W ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W' ∧ (∀ c, (i c : HE.Cl ℚ) = c) ∧ N ∣ M' ∧ B0 j (fun τ => V (τ.comp i)) M' A a' ∧
    ∀ (π' : 𝓞 (Fx W')) (π : 𝓞 (Fx W)), IsPositiveDegreeOnePrimeOneMod M' π' →
      (∀ τ : HilbertQuasimodularForms.T (Fx W), τ (π : Fx W) = ∏ τ' : HilbertQuasimodularForms.T (Fx W') with τ'.comp i = τ, τ' (π' : Fx W')) → a' π' = a π
def HilbertGaloisRepExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)]
    (V : HilbertQuasimodularForms.T (Fx W) → ℤ) (τ₀ : HilbertQuasimodularForms.T (Fx W)) (M : ℕ) (ω : 𝓞 (Fx W)), l ≠ 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W → MultivariableSenOperator V → V τ₀ = 1 → InducesRealEmbedding j ι W τ₀ → IsAdmissibleLevel₄ (Fx W) l M →
    Pp l ω → ‖ι (ω : Fx W)‖ < 1 →
  ∃ (N : ℕ) (W₁ : Subgroup AbsoluteGaloisGroupRat₄) (k₁ : FinitePadicSubfield l) (η : Au l → ℂ_[l]), N ≠ 0 ∧ M ∣ N ∧ W₁ ≤ W ∧ IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) ∧ IsCharacterCocycleOver k₁ η ∧
    HasPureHodgeTateWeight (fun σ => !![η σ ^ 2 * chi σ]) 0 ∧ (∀ m : ℕ, 1 ≤ m → HeckeSemisimplicity j M N (fun τ => V τ + 2 * m) ω) ∧
    ∀ (k : FinitePadicSubfield l) (q : ℕ), k₁.1 ≤ k.1 → ∃ (i : ℕ) (c : ℂ_[l]), 0 < i ∧ c ≠ 0 ∧ c ∈ k.1 ∧
      ∀ (m : ℕ) la a, 1 ≤ m → IsSmallSlopeEigenform j M N (fun τ => V τ + 2 * m) ω la a → ∃ r, Tq j W₁ N m V a r ∧
        ∀ W₂ ≤ W₁, ∀ ρ, IsOpenSubgroupMatrixRep W₂ ρ → (∀ g ∈ W₂, HasEntriesInSubfield k (ρ g) ∧ (ρ g).trace = (r g).trace) → (HasNoInvariantLine W₂ ρ ∨ ∀ g ∈ W₂, (ρ g).IsDiag) →
          (∀ σ, IsIsometryFixingField k σ → ProLSectionsOverRationals.rs ι σ ∈ W₂) → j la ∈ k.1 →
          (∃ y ≠ 0, ∀ σ, IsIsometryFixingField k σ → σ ∘ y = y ᵥ* (η σ • ρ (ProLSectionsOverRationals.rs ι σ))) ∧
          ∀ (B : Type) [Field B] (O : ValuationSubring B) sh ϖ (R : Type) [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R),
            ∃ y ≠ 0, D.IsPeriodRow (fun σ => η σ • ρ (ProLSectionsOverRationals.rs ι σ)) ((c * j la ^ i) • 1) y
section H
variable {l : ℕ} [Fact l.Prime]
def jc (j : Qc →+* PadicAlgCl l) : Qc →+* ℂ_[l] := (algebraMap (PadicAlgCl l) ℂ_[l]).comp j
def ct {F : Type} [Field F] (N : ℕ) (a : 𝓞 F → Qc) : 𝓞 F → Qc := fun ν => if (N : 𝓞 F) ∣ ν - 1 then a ν else 0
def HasPartialWeightOneForm (j : Qc →+* ℂ_[l]) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) (r : AbsoluteGaloisGroupRat₄ → M2 l) : Prop :=
  ∃ (_ : NumberField (Fx W)) (V : HilbertQuasimodularForms.T (Fx W) → ℤ) (τ₀ : HilbertQuasimodularForms.T (Fx W)) (N M : ℕ) (a : 𝓞 (Fx W) → Qc) (k : FinitePadicSubfield l)
    (Ω : IntermediateField ℚ Qc), l ≠ 2 ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ MultivariableSenOperator V ∧ V τ₀ = 1 ∧ InducesRealEmbedding j ι W τ₀ ∧ N ≠ 0 ∧ l ∣ N ∧ M ≠ 0 ∧ a ≠ 0 ∧
    IsHilbertModularFormCoeffs (HilbertQuasimodularForms.Γ (Fx W) M) V a ∧ (∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator V π a = a π • a) ∧ Tq j W N 0 V a r ∧ (∀ g ∈ W, HasEntriesInSubfield k (r g)) ∧
    FiniteDimensional ℚ Ω ∧ ∀ ν, a ν ∈ Ω
def IsStronglyIrreducible₂ (r : AbsoluteGaloisGroupRat₄ → M2 l) : Prop := ∀ W : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W : Set AbsoluteGaloisGroupRat₄) → HasNoInvariantLine W r
def IsProjectivelyTrivial (U : Au l → M2 l) : Prop := ∃ B : M2 l, IsUnit B ∧ HoldsOnOpenSubgroup₂ fun σ => ∃ c : ℂ_[l], U σ * B.map σ = c • B
end H
def NodeRepresentationStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : HE.Cl ℚ →+* ℂ_[l]) e (X : F4 E e) U, ProLSectionsOverRationals.IsOddPrimeMatrixDatum ι X U → ∀ S s x, ProLSectionsOverRationals.IsUnramifiedWithFrobeniusPoints S s → ¬ Wall x →
  sm x < 1 ∨ 2 < sm x → ∃ W r j, CyclicCoverCharacterSums.LiftsProjectiveActionAtNode U s x W r ∧ PadicProModularity.IsEisensteinTraceRep l W S r ∧ ∀ W' ≤ W, ∀ [NumberField (Fx W')], TwoAdicTraceWeights.IsOpenContainingConjugations W' →
    ∃ (V : HilbertQuasimodularForms.T (Fx W') → ℤ) (τ₀ : _) (N₀ : ℕ), MultivariableSenOperator V ∧ V τ₀ = 1 ∧ InducesRealEmbedding (jc j) ι W' τ₀ ∧ N₀ ≠ 0 ∧
      ∀ N ≠ 0, N₀ ∣ N → ∀ y, PadicProModularity.IsNormMultiplicativeIdealSystem W' N y → PadicProModularity.IdealSystemTraceCondition l W W' r N y → ∃ a, PadicProModularity.IsSupportedCoefficientFamily l j W' N y V ⊤ 1 a
def RayClassSubgroupExists : Prop := ∀ (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → N ≠ 0 → ∃ (W₁ : Subgroup AbsoluteGaloisGroupRat₄) (b : ℕ), W₁ ≤ W ∧
  IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) ∧ ∀ p > b, ∀ g ∈ W₁, ∀ u ≠ ⊤, p.Prime → HE.Fr p g u 1 →
    ∃ π : 𝓞 (Fx W), IsPositiveDegreeOnePrimeOneMod N π ∧ nm π = p ∧ u.valuation ((π : Fx W) : HE.Cl ℚ) < 1
def CGm : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* PadicAlgCl l) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (N : ℕ) x V a, l ≠ 2 →
  TwoAdicTraceWeights.IsOpenContainingConjugations W → MultivariableSenOperator V → N ≠ 0 → 4 * l ∣ N → PadicProModularity.IsNormMultiplicativeIdealSystem W N x → PadicProModularity.IsSupportedCoefficientFamily l j W N x V ⊤ 1 a → (∀ π, Prime π → PadicProModularity.IsPositiveOneModInIdeal ⊤ N π → a π ≠ 0) →
  PadicProModularity.IsModularCoefficientSeries V 0 (fun ν => (a ν : ℂ)) → ∃ N' M : ℕ, N' ≠ 0 ∧ N ∣ N' ∧ M ≠ 0 ∧ IsHilbertModularFormCoeffs (HilbertQuasimodularForms.Γ (Fx W) M) V (ct N' a)
def LeopoldtRealCyclotomic : Prop := ∀ (l m : ℕ) [Fact l.Prime] (W : Subgroup AbsoluteGaloisGroupRat₄) (f : W →* Multiplicative ℤ_[l]), l ≠ 2 →
  (∀ g, g ∈ W ↔ (l : ℤ_[l]) ^ (m + 1) ∣ PrimeExponentGaloisCohomology.cyc l g ^ 2 - 1) → Continuous f → ∀ g : W, PrimeExponentGaloisCohomology.cyc l g.1 = 1 → f g = 1
def PartialWeightOneProjectivelyTrivial : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) ι W r, HasPartialWeightOneForm j ι W r → (IsStronglyIrreducible₂ r → IsProjectivelyTrivial fun σ => r (ProLSectionsOverRationals.rs ι σ)) ∧
  ∀ W₂ ≤ W, ∀ ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l], IsOpenSubgroupMatrixRep W₂ (fun g => diagonal (ψ g)) → (∀ g ∈ W₂, (r g).trace = ψ g 0 + ψ g 1) →
    HasPureHodgeTateWeight (fun σ => !![ψ (ProLSectionsOverRationals.rs ι σ) 0 / ψ (ProLSectionsOverRationals.rs ι σ) 1]) 0
def HodgeTateMainReduction : Prop := SolubleBaseChangeStatement → HilbertGaloisRepExists → PartialWeightOneProjectivelyTrivial
def HodgeTateMainImplication : Prop := SolubleBaseChangeStatement → HilbertGaloisRepExists → (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → PrimeExponentGaloisCohomology.PI l ∧ PadicProModularity.FiniteSystemStatement l) → ProLSectionsOverRationals.H1
end PadicSections.G.HilbertFormsHodgeTate
