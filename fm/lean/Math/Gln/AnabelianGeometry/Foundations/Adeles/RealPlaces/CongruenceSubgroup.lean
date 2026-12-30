import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Automorphic.Basic
import Gln.AnabelianGeometry.Foundations.Statements.Automorphic.RepresentationAndForm
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.HilbertFormsSmallSlope
open PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HilbertFormsHodgeTate hiding G1 IsSmallSlopeEigenform HeckeSemisimplicity B0 BoundedFormsSpan IsLimitOfFiniteSlopeForms okF BoundedFormsFiltration LevelSubgroupInclusion TotallyRealLevelStatement₂ BoundedFormsStatement TotallyRealLevelStatement TotallyRealFormExists X1 X2 Z0 Z2 Z1 HilbertGaloisRepExists PartialWeightOneLimitReduction HodgeTateMainImplication GaloisRepLocalCondition HBa
open RealQuadraticModularity (Fx)
def G1 (F : Type) [Field F] [NumberField F] (M : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) F) :=
  Subgroup.closure {γ | (∃ a d : 𝓞 F, γ 0 0 = a ∧ γ 1 1 = d ∧ (M : 𝓞 F) ∣ a ^ 2 - 1) ∧ γ 0 1 ∈ HilbertQuasimodularForms.dual (⊤ : Ideal (𝓞 F)) ∧
    ∀ ξ ∈ HilbertQuasimodularForms.dual (⊤ : Ideal (𝓞 F)), ∃ c : 𝓞 F, γ 1 0 * ξ = M * (c : F)}
section F2
variable {F : Type} [Field F] [NumberField F]
variable {l : ℕ} [Fact l.Prime] (j : Qc →+* ℂ_[l])
def IsSmallSlopeEigensystem (M N : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) (la : Qc) (a : 𝓞 F → Qc) : Prop := ‖j (pw (κ - 2) ω)‖ < ‖j la‖ ^ 2 ∧
  ∃ A ≠ 0, IsHilbertModularFormCoeffs (G1 F M) κ A ∧ HeckeUOperator ω A = la • A ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π A = a π • A
def HeckeOperatorsSemisimple (M N : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) : Prop := ∀ A (c : Qc), IsHilbertModularFormCoeffs (G1 F M) κ A →
  (∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π (HeckeTOperator κ π A - c • A) = c • (HeckeTOperator κ π A - c • A) → HeckeTOperator κ π A = c • A) ∧
  (‖j (pw (κ - 2) ω)‖ < ‖j c‖ ^ 2 → HeckeUOperator ω (HeckeUOperator ω A - c • A) = c • (HeckeUOperator ω A - c • A) → HeckeUOperator ω A = c • A)
structure B0 (V : HilbertQuasimodularForms.T F → ℤ) (M : ℕ) (A a : 𝓞 F → Qc) : Prop where
  fm : IsAdmissibleLevel₄ F l M ∧ A ≠ 0 ∧ IsHilbertModularFormCoeffs (G1 F M) V A ∧ ∃ Ω : IntermediateField ℚ Qc, FiniteDimensional ℚ Ω ∧ IsBoundedCoeffsOver j Ω A
  tp : ∀ π, IsPositiveDegreeOnePrimeOneMod M π → HeckeTOperator V π A = a π • A
  fs : ∃ p : Polynomial Qc, p.coeff 0 ≠ 0 ∧ ∀ ν, (p.sum fun i c => c * A ((l : 𝓞 F) ^ i * ν)) = 0
  ns : ∀ ω (μ : Qc), Pp l ω → HeckeUOperator ω A = μ • A → ∃ m > 0, μ ^ (2 * m) = pw (V - 2) ω ^ m
end F2
section D6
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime]
variable (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc)
def BoundedFormsSpan₂ (M : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) : Submodule k.1 (𝓞 F → ℂ_[l]) := Submodule.span k.1 {f | ∃ A, IsHilbertModularFormCoeffs (G1 F M) κ A ∧ IsBoundedCoeffsOver j Ω A ∧ f = j ∘ A}
def LiesInPadicFormFamily (M : ℕ) (V : HilbertQuasimodularForms.T F → ℤ) (A : 𝓞 F → Qc) : Prop := ∃ (R e : ℕ) (r t : ℝ) (m : ℕ → ℕ) (f : ℕ → Fin R → 𝓞 F → ℂ_[l]) (f₀ : Fin R → 𝓞 F → ℂ_[l]),
  0 < e ∧ 0 < r ∧ j ∘ A ∈ Submodule.span k.1 (Set.range f₀) ∧ (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ a, SupNormLe (f n a - f₀ a) ε) ∧
  (∀ (c : Fin R → ℂ_[l]) s, SupNormLe (∑ a, c a • f₀ a) s → ‖c‖ ≤ s) ∧ (∀ a, SupNormLe (f₀ a) 1) ∧ ∀ n, 0 < m n ∧ l ^ n ∣ m n ∧
    (Submodule.span k.1 (Set.range (f n)) : Set _) = BoundedHeckeUBackwardOrbitSet k ((l : 𝓞 F) ^ e) r (BoundedFormsSpan₂ j k Ω M fun τ => V τ + 2 * m n) ∧
    ∀ g ∈ Submodule.span k.1 (Set.range (f n)), ∀ s, SupNormLe (HeckeUOperator ((l : 𝓞 F) ^ e) g) s → SupNormLe g (t * s)
def okF (M N : ℕ) (V : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) (m : ℕ → ℕ) (n : ℕ) (la : ℂ_[l]) (e : 𝓞 F → ℂ_[l]) : Prop :=
  ∃ la' a, IsSmallSlopeEigensystem j M N (fun τ => V τ + 2 * m n) ω la' a ∧ la = j la' ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N π → e π * rt j V π = j (a π)
end D6
def ShiftedWeightFormsSpan {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc)
    {K 𝓔 : Type} [Field K] [Field 𝓔] [Algebra K 𝓔] (i : K →+* ℂ_[l]) (s : (𝓞 F → K) → 𝓔) (Θ : 𝓞 F → K) (M t : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (n : ℕ) :
    Submodule K 𝓔 := Submodule.span K {x | ∃ A, i ∘ A ∈ BoundedFormsSpan₂ j k Ω M (fun τ => κ τ + 2 * t * n) ∧ x = s A / s Θ ^ n}
def CongruenceSubgroupProperties : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ M n : ℕ, G1 F (M * n) ≤ G1 F M ∧ HilbertQuasimodularForms.Γ F (M * (discr F).natAbs) ≤ G1 F M ∧
  ∀ κ A (μ : 𝓞 F), IsHilbertModularFormCoeffs (G1 F M) κ A → HilbertQuasimodularForms.Pos μ →
    (μ ∣ (n : 𝓞 F) → IsHilbertModularFormCoeffs (G1 F (M * n)) κ (HeckeVOperator μ A)) ∧ (μ ∣ (M : 𝓞 F) ^ n → IsHilbertModularFormCoeffs (G1 F M) κ (HeckeUOperator μ A))
def TotallyRealLevelStatement₃ : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (l M : ℕ) κ A (π : 𝓞 F), IsAdmissibleLevel₄ F l M → IsHilbertModularFormCoeffs (G1 F M) κ A → IsPositiveDegreeOnePrimeOneMod M π → IsHilbertModularFormCoeffs (G1 F M) κ (HeckeTOperator κ π A)
def BoundedFormsProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ M ≠ 0, ∃ C : ℕ, ∀ (w : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ), (∀ τ, 0 ≤ κ τ ∧ κ τ ≤ w) →
  ∃ (n : ℕ) (A : Fin n → 𝓞 F → Qc), n ≤ C * (w + 1) ^ Module.finrank ℚ F ∧ (∀ a, IsHilbertModularFormCoeffs (G1 F M) κ (A a) ∧ IsBoundedCoeffsOver j Ω (A a)) ∧
    LinearIndependent ℂ_[l] (fun a => j ∘ A a) ∧ ∀ B, IsHilbertModularFormCoeffs (G1 F M) κ B → IsBoundedCoeffsOver j Ω B → ∃ c : Fin n → Ω, B = ∑ a, (c a : Qc) • A a
def TotallyRealAuxiliaryLemma : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (s n : ℕ) (m : Fin s → ℕ) (C : Set (Fin s → 𝓞 F)), n ≠ 0 → (∀ i, m i ≠ 0) →
  (∀ X ∈ C, ∀ Y, X + n • Y ∈ C) → (∀ X ∈ C, ∀ a : 𝓞 F, (n : 𝓞 F) ∣ a ^ 2 - 1 → a • X ∈ C) → ∃ M ≠ 0, IsHilbertModularFormCoeffs (G1 F M) (fun _ => 4 * s) fun ν =>
    ({X : Fin 8 → Fin s → 𝓞 F | (∀ a, X a ∈ C) ∧ ∑ a, ∑ i, m i * X a i ^ 2 = ν}.ncard : Qc)
def ExistsAuxiliaryHilbertForm : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ l : ℕ, l.Prime → (∃ (M : ℕ) (A : 𝓞 F → ℤ), M ≠ 0 ∧
    IsHilbertModularFormCoeffs (G1 F M) (fun _ => 4 * (l - 1)) (fun ν => (A ν : Qc)) ∧ A 0 = 1 ∧ ∀ ν ≠ 0, (l : ℤ) ∣ A ν) ∧
  ∀ b : ℝ, ∃ (M : ℕ) (A : 𝓞 F → ℤ), M ≠ 0 ∧ IsHilbertModularFormCoeffs (G1 F M) (fun _ => 4 * (l - 1)) (fun ν => (A ν : Qc)) ∧ A (8 * (l - 1)) = 256 ∧
    ∀ ν : 𝓞 F, ν ≠ 8 * (l - 1) → A ν ≠ 0 → ∃ τ : HilbertQuasimodularForms.T F, b ≤ τ (ν : F)
def X1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ (K : Type) [NontriviallyNormedField K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d e : ℕ) (ϖ : K) V U δ s (i : K →+* ℂ_[l]) (β : Fin d → F) φ μ (M t : ℕ) Θ, HodgeTateEtaleChartDefinitions.IsFrobeniusDerivationField (d := d) (𝓔 := 𝓔) (l ^ e) ϖ V U δ → HodgeTateEtaleChartDefinitions.IsBoundedSeriesEmbedding (l ^ e) V U δ s →
    (∀ c, ‖i c‖ = ‖c‖) → Set.range i = k.1 → IsPrimeToLIndexCoordinates l β φ μ → IsAdmissibleLevel₄ F l M → i ∘ Θ ∈ BoundedFormsSpan₂ j k Ω M (fun _ => 2 * t) → ‖s (se φ Θ) - 1‖ < 1 → 0 < t →
  ∀ κ, (0 ≤ κ → HodgeTateEtaleChartDefinitions.IsPolynomialGrowthFiltration d (ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t κ)) ∧ ∀ n, ∀ x ∈ ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t κ n,
    U ((s (se φ Θ) / V (s (se φ Θ))) ^ n * x) ∈ ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t κ n ∧
    ∀ κ' n', ∀ x' ∈ ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t κ' n', x * x' ∈ ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t (κ + κ') (n + n')
def X2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ (K : Type) [NontriviallyNormedField K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d e : ℕ) (ϖ : K) V U δ s (i : K →+* ℂ_[l]) (β : Fin d → F) φ μ (M t : ℕ) Θ, HodgeTateEtaleChartDefinitions.IsFrobeniusDerivationField (d := d) (𝓔 := 𝓔) (l ^ e) ϖ V U δ → HodgeTateEtaleChartDefinitions.IsBoundedSeriesEmbedding (l ^ e) V U δ s →
    (∀ c, ‖i c‖ = ‖c‖) → Set.range i = k.1 → IsPrimeToLIndexCoordinates l β φ μ → IsAdmissibleLevel₄ F l M → i ∘ Θ ∈ BoundedFormsSpan₂ j k Ω M (fun _ => 2 * t) → ‖s (se φ Θ) - 1‖ < 1 → 0 < t →
  ∀ y κ, 0 ≤ κ → HodgeTateEtaleChartDefinitions.HasUnitJacobian δ y → (∀ a, y a ∈ ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t 0 1) → HodgeTateEtaleChartDefinitions.IsFilteredWithConnection y (ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t κ)
def Z0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ V M (A a : 𝓞 F → Qc), MultivariableSenOperator V → B0 j V M A a → IsBoundedCoeffsOver j Ω A →
  ∃ M' ≠ 0, M ∣ M' ∧ LiesInPadicFormFamily j k Ω M' V A
def Z2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ (M N R e : ℕ) κ (ω : 𝓞 F) (r : ℝ) (f : Fin R → 𝓞 F → ℂ_[l]), IsAdmissibleLevel₄ F l M → M ∣ N → 0 ≤ κ → Pp l ω →
  HeckeOperatorsSemisimple j M N κ ω → LinearIndependent ℂ_[l] f → (Submodule.span k.1 (Set.range f) : Set _) = BoundedHeckeUBackwardOrbitSet k ((l : 𝓞 F) ^ e) r (BoundedFormsSpan₂ j k Ω M κ) →
  (∀ c : ℂ_[l], ∀ g ∈ Submodule.span ℂ_[l] (Set.range f), g ≠ 0 → HeckeUOperator ω g = c • g → ‖j (pw (κ - 2) ω)‖ < ‖c‖ ^ 2) →
  ∃ (B : Matrix (Fin R) (Fin R) ℂ_[l]) (A a : Fin R → 𝓞 F → Qc) (la : Fin R → Qc), IsUnit B ∧ ∀ z, j ∘ A z = ∑ b, B b z • f b ∧
    IsHilbertModularFormCoeffs (G1 F M) κ (A z) ∧ HeckeUOperator ω (A z) = la z • A z ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π (A z) = a z π • A z
def Z1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ V (M M' N : ℕ) (A a : 𝓞 F → Qc) ω, MultivariableSenOperator V → B0 j V M A a → M' ≠ 0 → M ∣ M' → M' ∣ N →
  LiesInPadicFormFamily j k Ω M' V A → Pp l ω → 1 < ‖j (pw (V - 2) ω)‖ → (∀ m : ℕ, 1 ≤ m → HeckeOperatorsSemisimple j M' N (fun τ => V τ + 2 * m) ω) →
  ∃ (m : ℕ → ℕ) (R : ℕ), (∀ n, 0 < m n ∧ l ^ n ∣ m n) ∧ Nonempty (EigensystemLimitData k (IsPositiveDegreeOnePrimeOneMod N) (okF j M' N V ω m) (fun π => j (a π) / rt j V π) R)
def EvenDegreeTwoPrimesParity {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] (j : Qc →+* ℂ_[l]) (V : HilbertQuasimodularForms.T F → ℤ) : Prop := Even (Module.finrank ℚ F) ∧
  (∃ 𝔭 𝔮 : CompatibleSystemConstruction.FinitePrime₆ F, 𝔭 ≠ 𝔮 ∧ (l : 𝓞 F) ∈ 𝔭.asIdeal ⊓ 𝔮.asIdeal) ∧ ∀ ν : 𝓞 F, (l : 𝓞 F) ∣ ν ^ 2 - 1 → ‖j (pw V ν) - 1‖ < 1
section P
variable {l : ℕ} [Fact l.Prime]
def IsStableUnderIsometries (k : FinitePadicSubfield l) : Prop := ∀ σ : Au l, Iso σ → ∀ c ∈ k.1, σ c ∈ k.1
def IsTwistingCharacterPair (k : FinitePadicSubfield l) (η η₂ : Au l → ℂ_[l]) : Prop := IsCharacterCocycleOver k η ∧ IsCharacterCocycleOver k η₂ ∧ (∀ σ, IsIsometryFixingField k σ → ‖η₂ σ - 1‖ < 1) ∧ HasPureHodgeTateWeight (fun σ => !![η σ ^ 2 * chi σ]) 0
def PeriodRingCondition (k : FinitePadicSubfield l) (q : ℕ) (U : Au l → M2 l) (α : ℂ_[l]) : Prop := ∀ (B : Type) [Field B] (O : ValuationSubring B) sh ϖ (R : Type) [NormedCommRing R]
  (D : BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ → ∃ y ≠ 0, D.IsPeriodRow U (α • 1) y
def LocalTwistCondition (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) (k₁ : FinitePadicSubfield l) (η η₂ : Au l → ℂ_[l]) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) : Prop :=
  IsTwistingCharacterPair k₁ η η₂ ∧ (∀ σ, IsIsometryFixingField k₁ σ → ProLSectionsOverRationals.rs ι σ ∈ W) ∧ ∀ (k : FinitePadicSubfield l) (q : ℕ), k₁.1 ≤ k.1 → IsStableUnderIsometries k → ∃ (i : ℕ) (c c₂ : ℂ_[l]),
    0 < i ∧ c ≠ 0 ∧ c ∈ k.1 ∧ c₂ ∈ k.1 ∧ ‖c₂ - 1‖ < 1 ∧ ∀ (m : ℕ) la ρ, HasTraceOfRepresentationWith k W L la ρ → HasNoInvariantLine W ρ → (∀ g ∈ W, (ρ g).det = cc l g ^ (1 + 2 * m)) →
      PeriodRingCondition k q (fun σ => (η σ * η₂ σ ^ m) • ρ (ProLSectionsOverRationals.rs ι σ)) (c * c₂ ^ m * la ^ i)
end P
def SmallSlopeGaloisRepProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)]
    (V : HilbertQuasimodularForms.T (Fx W) → ℤ) (τ₀ : HilbertQuasimodularForms.T (Fx W)), l ≠ 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W → MultivariableSenOperator V → V τ₀ = 1 → InducesRealEmbedding j ι W τ₀ → EvenDegreeTwoPrimesParity j V →
  ∃ M₁ ≠ 0, ∀ (M : ℕ) (ω : 𝓞 (Fx W)), M₁ ∣ M → IsAdmissibleLevel₄ (Fx W) l M → Pp l ω → ‖ι (ω : Fx W)‖ < 1 →
  ∃ (N : ℕ) (W₁ : Subgroup AbsoluteGaloisGroupRat₄) (k₁ : FinitePadicSubfield l) (η η₂ : Au l → ℂ_[l]), N ≠ 0 ∧ M ∣ N ∧ W₁ ≤ W ∧ IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) ∧ IsTwistingCharacterPair k₁ η η₂ ∧
    (∀ m : ℕ, 1 ≤ m → HeckeOperatorsSemisimple j M N (fun τ => V τ + 2 * m) ω) ∧
    ∀ (k : FinitePadicSubfield l) (q : ℕ), k₁.1 ≤ k.1 → IsStableUnderIsometries k → ∃ (i : ℕ) (c c₂ : ℂ_[l]), 0 < i ∧ c ≠ 0 ∧ c ∈ k.1 ∧ c₂ ∈ k.1 ∧ ‖c₂ - 1‖ < 1 ∧
      ∀ (m : ℕ) la a, 2 ≤ m → ‖ι (ω : Fx W)‖ ^ m < ‖j la‖ → IsSmallSlopeEigensystem j M N (fun τ => V τ + 2 * m) ω la a → ∃ r, Tq j W₁ N m V a r ∧
        ∀ W₂ ≤ W₁, ∀ ρ, IsOpenSubgroupMatrixRep W₂ ρ → (∀ g ∈ W₂, HasEntriesInSubfield k (ρ g) ∧ (ρ g).trace = (r g).trace) → HasNoInvariantLine W₂ ρ →
          (∀ σ, IsIsometryFixingField k σ → ProLSectionsOverRationals.rs ι σ ∈ W₂) → j la ∈ k.1 →
          PeriodRingCondition k q (fun σ => (η σ * η₂ σ ^ m) • ρ (ProLSectionsOverRationals.rs ι σ)) (c * c₂ ^ m * j la ^ i)
def SmallSlopeGaloisRepReduction : Prop := FrobeniusTraceCharacters.GR' → SmallSlopeGaloisRepProperty
def ThetaTransformationLaw : Prop := CompatibleSystemConstruction.ForAllThetaData fun F _ _ a b s φ => ∃ M : ℕ, M ≠ 0 ∧ ∀ (γ : SpecialLinearGroup (Fin 2) F) (x : Fin 2 → Fin 2 → 𝓞 F), (∀ i k, γ i k = x i k) →
  (M : 𝓞 F) ∣ x 0 1 → (M : 𝓞 F) ∣ x 1 0 → (M : 𝓞 F) ∣ x 0 0 ^ 2 - 1 →
    (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl γ (fun _ => 2) (CompatibleSystemConstruction.th s φ 1)) (CompatibleSystemConstruction.th s (fun ξ => φ ((x 0 0 : F) • ξ)) 1)
def R0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : RealQuadraticModularity.Qb →+* ℂ_[l]) (F : Type) [Field F] [NumberField F] V N x ε a (Ω : IntermediateField ℚ RealQuadraticModularity.Qb), l ≠ 2 →
  IsTotallyReal F → HilbertFormsHodgeTate.MultivariableSenOperator V → CuspFormModules.IsRaySeriesForm (F := F) V N x ε a → FiniteDimensional ℚ Ω → (∀ ν, a ν ∈ Ω) → (∀ 𝔫, ‖j (x 𝔫)‖ ≤ 1) →
  (∀ 𝔭 : CompatibleSystemConstruction.FinitePrime₆ F, (l : 𝓞 F) ∈ 𝔭.asIdeal → ∃ κ ω, CuspFormModules.IsSystemExponentAndCentre V x ε 𝔭 κ ω ∧ ∀ i > 0, (∀ y, ((κ y : ℂ) ^ 2 / ω y / (‖(κ y : ℂ)‖ ^ 2 : ℝ)) ^ i = 1) →
    ∀ y, (κ y : ℂ) ^ 2 / ω y = (‖(κ y : ℂ)‖ ^ 2 : ℝ)) → (∃ N' ≠ 0, ∀ ν : 𝓞 F, HilbertQuasimodularForms.Pos ν → ((N' : ℕ) : 𝓞 F) ∣ ν ^ 2 - 1 → ε (Ideal.span {ν}) ^ 2 = 1) → ∃ (M : ℕ) (B : 𝓞 F → RealQuadraticModularity.Qb), N ∣ M ∧ B0 j V M B a
section Q
variable {l : ℕ} [Fact l.Prime]
def HasHilbertFormData (j : Qc →+* ℂ_[l]) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) (r : AbsoluteGaloisGroupRat₄ → M2 l) : Prop := ∃ (_ : NumberField (Fx W)) (V : HilbertQuasimodularForms.T (Fx W) → ℤ)
  (τ₀ : HilbertQuasimodularForms.T (Fx W)) (M : ℕ) (A a : 𝓞 (Fx W) → Qc) (k : FinitePadicSubfield l), l ≠ 2 ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ MultivariableSenOperator V ∧ V τ₀ = 1 ∧ InducesRealEmbedding j ι W τ₀ ∧ B0 j V M A a ∧ EvenDegreeTwoPrimesParity j V ∧
    Tq j W M 0 V a r ∧ ∀ g ∈ W, HasEntriesInSubfield k (r g)
end Q
def CongruenceRepresentationStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* PadicAlgCl l) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)]
  (r : W →* GL (Fin 2) (PadicAlgCl l)) (V : HilbertQuasimodularForms.T (Fx W) → ℤ), ParallelWeightSystems.UniformWeightData j ι W r V → PadicProModularity.FiniteSystemStatement l → ∀ (W' : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W')],
  W' ≤ W → TwoAdicTraceWeights.IsOpenContainingConjugations W' → AutomorphicCongruenceStatements.IsDefiniteQuaternionModular l W W' r → ∃ W'' ≤ W', HasHilbertFormData (jc j) ι W'' (ParallelWeightSystems.rm r)
def HilbertFormDataOpenSubgroup : Prop := SmallSlopeGaloisRepProperty → ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) ι W r, HasHilbertFormData j ι W r → ∀ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) →
  ∃ W₂ ≤ W₁, ∃ k m L η η₂ R Z, LocalTwistCondition ι W₂ k η η₂ L ∧ IsLimitOfSystems (R := R) k W₂ m L r Z
def HBa : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) W m L r (R : ℕ) (Z : EigensystemLimitData k (· ∈ W) (okG W m L) (fun g => (r g).trace) R), IsLimitOfSystems k W m L r Z →
  ∀ ι η η₂, LocalTwistCondition ι W k η η₂ L → HasNoInvariantLine W r → IsProjectivelyTrivial fun σ => r (ProLSectionsOverRationals.rs ι σ)
def RealQuadraticSplitStepExists : Prop := ∀ (l : ℕ) (W : Subgroup AbsoluteGaloisGroupRat₄), l.Prime → l ≠ 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W → ∃ (W₁ : Subgroup AbsoluteGaloisGroupRat₄) (_ : NumberField (Fx W₁)) (𝔭 𝔮 : CompatibleSystemConstruction.FinitePrime₆ (Fx W₁)),
  CuspFormModules.IsPrimeIndexNormalPair W W₁ ∧ 𝔭 ≠ 𝔮 ∧ (l : 𝓞 (Fx W₁)) ∈ 𝔭.asIdeal ⊓ 𝔮.asIdeal
def SmallSlopeMainImplication : Prop := SmallSlopeGaloisRepProperty → (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → AutomorphicCongruenceStatements.SystemsHaveRepAndForm l ∧ PadicProModularity.FiniteSystemStatement l) → ProLSectionsOverRationals.H1
end PadicSections.G.HilbertFormsSmallSlope
