import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.SecondStatement
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
section D
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime]
def dt (τ : HilbertQuasimodularForms.T F) (A : 𝓞 F → Qc) : 𝓞 F → Qc := fun ν => pw (Pi.single τ 1) ν * A ν
def tz (x₀ : 𝓞 F) (n : ℕ) (z : HilbertQuasimodularForms.T F → ℂ) : ℂ := ∑' x : 𝓞 F, HilbertQuasimodularForms.eF (((x₀ + n * x : 𝓞 F) : F) ^ 2) z
def IsPrimeToLIndexCoordinates (l : ℕ) {d : ℕ} (β : Fin d → F) (φ : 𝓞 F →+ (Fin d → ℤ)) (μ : Fin d → 𝓞 F) : Prop := d = Module.finrank ℚ F ∧
  (∀ i, HilbertQuasimodularForms.IsTotallyPositiveElement (β i) ∧ HilbertQuasimodularForms.Pos (μ i) ∧ ∀ ν, (φ ν i : ℚ) = Algebra.trace ℚ F (β i * ν)) ∧ ¬ (l : ℤ) ∣ (of fun i i' => φ (μ i') i).det
def se {K : Type} [Zero K] {d : ℕ} (φ : 𝓞 F →+ (Fin d → ℤ)) (A : 𝓞 F → K) : MvPowerSeries (Fin d) K :=
  fun n => if h : ∃ ν, φ ν = fun i => (n i : ℤ) then A h.choose else 0
def IsSupportedOnPositiveOrZero {K : Type} [Zero K] (A : 𝓞 F → K) : Prop := ∀ ν, A ν ≠ 0 → ν = 0 ∨ HilbertQuasimodularForms.Pos ν
variable (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc)
def BoundedFormsSpan (M : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) : Submodule k.1 (𝓞 F → ℂ_[l]) := Submodule.span k.1 {f | ∃ A, IsHilbertModularFormCoeffs (G1 F M) κ A ∧ IsBoundedCoeffsOver j Ω A ∧ f = j ∘ A}
def IsCoefficientField (F : Type) [Field F] [NumberField F] : Prop := FiniteDimensional ℚ Ω ∧ (∀ c ∈ Ω, j c ∈ k.1) ∧ ∀ κ (ν : 𝓞 F), pw κ ν ∈ Ω
def SupNormLe (f : 𝓞 F → ℂ_[l]) (t : ℝ) : Prop := ∀ ν, ‖f ν‖ ≤ t
def BoundedHeckeUBackwardOrbitSet (μ : 𝓞 F) (r : ℝ) (X : Submodule k.1 (𝓞 F → ℂ_[l])) : Set (𝓞 F → ℂ_[l]) :=
  {f | ∃ (t : ℝ) (z : ℕ → 𝓞 F → ℂ_[l]), z 0 = f ∧ ∀ i, z i ∈ X ∧ HeckeUOperator μ (z (i + 1)) = z i ∧ SupNormLe (z i) (t / r ^ i)}
def IsLimitOfFiniteSlopeForms (M : ℕ) (V : HilbertQuasimodularForms.T F → ℤ) (A : 𝓞 F → Qc) : Prop := ∃ (R e : ℕ) (r t : ℝ) (m : ℕ → ℕ) (f : ℕ → Fin R → 𝓞 F → ℂ_[l]) (f₀ : Fin R → 𝓞 F → ℂ_[l]),
  0 < e ∧ 0 < r ∧ j ∘ A ∈ Submodule.span k.1 (Set.range f₀) ∧ (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ a, SupNormLe (f n a - f₀ a) ε) ∧
  (∀ (c : Fin R → ℂ_[l]) s, SupNormLe (∑ a, c a • f₀ a) s → ‖c‖ ≤ s) ∧ (∀ a, SupNormLe (f₀ a) 1) ∧ ∀ n, 0 < m n ∧ l ^ n ∣ m n ∧
    (Submodule.span k.1 (Set.range (f n)) : Set _) = BoundedHeckeUBackwardOrbitSet k ((l : 𝓞 F) ^ e) r (BoundedFormsSpan j k Ω M fun τ => V τ + 2 * m n) ∧
    ∀ g ∈ Submodule.span k.1 (Set.range (f n)), ∀ s, SupNormLe (HeckeUOperator ((l : 𝓞 F) ^ e) g) s → SupNormLe g (t * s)
structure EigensystemLimitData {P : Type} (Q : P → Prop) (ok : ℕ → ℂ_[l] → (P → ℂ_[l]) → Prop) (x : P → ℂ_[l]) (R : ℕ) where
  u : ℕ → Matrix (Fin R) (Fin R) ℂ_[l]
  T : ℕ → P → Matrix (Fin R) (Fin R) ℂ_[l]
  u₀ : Matrix (Fin R) (Fin R) ℂ_[l]
  T₀ : P → Matrix (Fin R) (Fin R) ℂ_[l]
  v : Fin R → ℂ_[l]
  lim : Tendsto u atTop (nhds u₀) ∧ Cv Q T T₀ ∧ IsUnit u₀
  dg : ∀ n, HasEntriesInSubfield k (u n) ∧ (∀ p, Q p → HasEntriesInSubfield k (T n p) ∧ EntriesNormLe₁₆ (T n p) 1) ∧ ∃ (B : Matrix (Fin R) (Fin R) ℂ_[l]) (la : Fin R → ℂ_[l])
    (e : Fin R → P → ℂ_[l]), IsUnit B ∧ u n * B = B * diagonal la ∧ (∀ p, Q p → T n p * B = B * diagonal fun z => e z p) ∧ ∀ z, ok n (la z) (e z)
  vec : (∀ a, v a ∈ k.1) ∧ (∀ p, Q p → T₀ p *ᵥ v = x p • v) ∧ ∀ i > 0, ∀ μ : ℂ_[l], (u₀ ^ i) *ᵥ v ≠ μ • v
def okF (M N : ℕ) (V : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) (m : ℕ → ℕ) (n : ℕ) (la : ℂ_[l]) (e : 𝓞 F → ℂ_[l]) : Prop :=
  ∃ la' a, IsSmallSlopeEigenform j M N (fun τ => V τ + 2 * m n) ω la' a ∧ la = j la' ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N π → e π * rt j V π = j (a π)
end D
def BoundedFormsFiltration {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc)
    {K 𝓔 : Type} [Field K] [Field 𝓔] [Algebra K 𝓔] (i : K →+* ℂ_[l]) (s : (𝓞 F → K) → 𝓔) (Θ : 𝓞 F → K) (M t : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (n : ℕ) :
    Submodule K 𝓔 := Submodule.span K {x | ∃ A, i ∘ A ∈ BoundedFormsSpan j k Ω M (fun τ => κ τ + 2 * t * n) ∧ x = s A / s Θ ^ n}
def WeightPowerStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (κ : HilbertQuasimodularForms.T F → ℤ) (ν : 𝓞 F), l ≠ 2 → IsTotallyReal F →
  (pw κ ν : ℂ) = ∏ τ : HilbertQuasimodularForms.T F, ((τ (ν : F) : ℝ) : ℂ) ^ κ τ ∧ (0 ≤ κ → ‖j (pw κ ν)‖ ≤ 1) ∧ (HilbertQuasimodularForms.Pos ν → pw 1 ν = nm ν) ∧
  ((l : 𝓞 F) ∣ ν - 1 → ‖j (pw κ ν) - 1‖ ≤ (l : ℝ)⁻¹ ∧ ∀ s, s = rt j κ ν ↔ s ^ 2 = j (pw (κ - 2) ν) ∧ ‖s - 1‖ < 1) ∧
  ∀ Ω : IntermediateField ℚ Qc, FiniteDimensional ℚ Ω → ∃ Ω' ≥ Ω, ∃ k, IsCoefficientField j k Ω' F
def HilbertFormsPairStatement : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ Δ κ κ' (A B : 𝓞 F → Qc), IsHilbertModularFormCoeffs Δ κ A → IsHilbertModularFormCoeffs Δ κ' B →
  (κ = κ' → ∀ c : Qc, IsHilbertModularFormCoeffs Δ κ (c • A + B)) ∧ IsHilbertModularFormCoeffs Δ (κ + κ') (HilbertQuasimodularForms.cv A B) ∧
  ∀ τ, IsHilbertModularFormCoeffs Δ (κ + κ' + Pi.single τ 2) (κ' τ • HilbertQuasimodularForms.cv (dt τ A) B - κ τ • HilbertQuasimodularForms.cv A (dt τ B))
def LevelSubgroupInclusion : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ M n : ℕ, G1 F (M * n) ≤ G1 F M ∧ HilbertQuasimodularForms.Γ F (M * (discr F).natAbs) ≤ G1 F M ∧
  (∀ κ A, IsHilbertModularFormCoeffs (HilbertQuasimodularForms.Γ F M) κ A → IsHilbertModularFormCoeffs (G1 F (M * (discr F).natAbs)) κ A) ∧ ∀ κ A (μ : 𝓞 F), IsHilbertModularFormCoeffs (G1 F M) κ A → HilbertQuasimodularForms.Pos μ →
    (μ ∣ (n : 𝓞 F) → IsHilbertModularFormCoeffs (G1 F (M * n)) κ (HeckeVOperator μ A)) ∧ (μ ∣ (M : 𝓞 F) ^ n → IsHilbertModularFormCoeffs (G1 F M) κ (HeckeUOperator μ A))
def TotallyRealLevelStatement₂ : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (l M : ℕ) κ A (π : 𝓞 F), IsAdmissibleLevel₄ F l M → IsHilbertModularFormCoeffs (G1 F M) κ A → IsPositiveDegreeOnePrimeOneMod M π → IsHilbertModularFormCoeffs (G1 F M) κ (HeckeTOperator κ π A)
def BoundedFormsStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ M ≠ 0, ∃ C : ℕ, ∀ (w : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ), (∀ τ, 0 ≤ κ τ ∧ κ τ ≤ w) →
  ∃ (n : ℕ) (A : Fin n → 𝓞 F → Qc), n ≤ C * (w + 1) ^ Module.finrank ℚ F ∧ (∀ a, IsHilbertModularFormCoeffs (G1 F M) κ (A a) ∧ IsBoundedCoeffsOver j Ω (A a)) ∧
    LinearIndependent ℂ_[l] (fun a => j ∘ A a) ∧ ∀ B, IsHilbertModularFormCoeffs (G1 F M) κ B → IsBoundedCoeffsOver j Ω B → ∃ c : Fin n → Ω, B = ∑ a, (c a : Qc) • A a
def CongruenceLevelExists : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ n ≠ 0, ∃ M ≠ 0, ∀ γ ∈ HilbertQuasimodularForms.Γ F M, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, ∃ c : ℂ,
  c ^ 8 = HilbertQuasimodularForms.AutomorphyFactorProduct γ z (fun _ => 4) ∧ ∀ x₀, tz x₀ n (HilbertQuasimodularForms.moebiusActionAtEmbeddings γ z) = c * tz x₀ n z
def TotallyRealLevelStatement : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (s n : ℕ) (m : Fin s → ℕ) (C : Set (Fin s → 𝓞 F)), n ≠ 0 → (∀ i, m i ≠ 0) →
  (∀ X ∈ C, ∀ Y, X + n • Y ∈ C) → ∃ M ≠ 0, IsHilbertModularFormCoeffs (HilbertQuasimodularForms.Γ F M) (fun _ => 4 * s) fun ν =>
    ({X : Fin 8 → Fin s → 𝓞 F | (∀ a, X a ∈ C) ∧ ∑ a, ∑ i, m i * X a i ^ 2 = ν}.ncard : Qc)
def TotallyRealFormExists : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ l : ℕ, l.Prime → (∃ (M : ℕ) (A : 𝓞 F → ℤ), M ≠ 0 ∧
    IsHilbertModularFormCoeffs (HilbertQuasimodularForms.Γ F M) (fun _ => 4 * (l - 1)) (fun ν => (A ν : Qc)) ∧ A 0 = 1 ∧ ∀ ν ≠ 0, (l : ℤ) ∣ A ν) ∧
  ∀ b : ℝ, ∃ (M : ℕ) (A : 𝓞 F → ℤ), M ≠ 0 ∧ IsHilbertModularFormCoeffs (HilbertQuasimodularForms.Γ F M) (fun _ => 4 * (l - 1)) (fun ν => (A ν : Qc)) ∧ A (8 * (l - 1)) = 1 ∧
    ∀ ν : 𝓞 F, ν ≠ 8 * (l - 1) → A ν ≠ 0 → ∃ τ : HilbertQuasimodularForms.T F, b ≤ τ (ν : F)
def C0 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ l : ℕ, l.Prime → (∃ d β φ μ, IsPrimeToLIndexCoordinates (F := F) (d := d) l β φ μ) ∧ ∀ d β φ μ, IsPrimeToLIndexCoordinates (F := F) (d := d) l β φ μ →
  Function.Injective φ ∧ (∀ ν, HilbertQuasimodularForms.Pos ν → 0 ≤ φ ν) ∧ (∀ n ν, φ ν = l • n → (l : 𝓞 F) ∣ ν) ∧
  ∀ (K : Type) [CommRing K] (A B : 𝓞 F → K), IsSupportedOnPositiveOrZero A → IsSupportedOnPositiveOrZero B → IsSupportedOnPositiveOrZero (HilbertQuasimodularForms.cv A B) ∧ se φ (HilbertQuasimodularForms.cv A B) = se φ A * se φ B
def DerivationFieldLemmaJ : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), HodgeTateEtaleChartDefinitions.IsFrobeniusDerivationField Q ϖ V U δ → ∀ s (f : Fin d → MvPowerSeries (Fin d) K)
    (n : Fin d → Fin d →₀ ℕ) (θ : 𝓔), HodgeTateEtaleChartDefinitions.IsBoundedSeriesEmbedding Q V U δ s → ‖θ - 1‖ < 1 → ‖(of fun i i' => (n i' i : K)).det‖ = 1 →
  (∀ i, f i (n i) = 1 ∧ ∀ n', ‖f i n'‖ ≤ 1 ∧ (n' ≠ n i → f i n' ≠ 0 → (n i).degree < n'.degree)) → HodgeTateEtaleChartDefinitions.HasUnitJacobian δ fun i => s (f i) / θ
def X1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ (K : Type) [NontriviallyNormedField K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d e : ℕ) (ϖ : K) V U δ s (i : K →+* ℂ_[l]) (β : Fin d → F) φ μ (M t : ℕ) Θ, HodgeTateEtaleChartDefinitions.IsFrobeniusDerivationField (d := d) (𝓔 := 𝓔) (l ^ e) ϖ V U δ → HodgeTateEtaleChartDefinitions.IsBoundedSeriesEmbedding (l ^ e) V U δ s →
    (∀ c, ‖i c‖ = ‖c‖) → Set.range i = k.1 → IsPrimeToLIndexCoordinates l β φ μ → IsAdmissibleLevel₄ F l M → i ∘ Θ ∈ BoundedFormsSpan j k Ω M (fun _ => 2 * t) → ‖s (se φ Θ) - 1‖ < 1 → 0 < t →
  ∀ κ, (0 ≤ κ → HodgeTateEtaleChartDefinitions.IsPolynomialGrowthFiltration d (BoundedFormsFiltration j k Ω i (fun A => s (se φ A)) Θ M t κ)) ∧ ∀ n, ∀ x ∈ BoundedFormsFiltration j k Ω i (fun A => s (se φ A)) Θ M t κ n,
    U ((s (se φ Θ) / V (s (se φ Θ))) ^ n * x) ∈ BoundedFormsFiltration j k Ω i (fun A => s (se φ A)) Θ M t κ n ∧
    ∀ κ' n', ∀ x' ∈ BoundedFormsFiltration j k Ω i (fun A => s (se φ A)) Θ M t κ' n', x * x' ∈ BoundedFormsFiltration j k Ω i (fun A => s (se φ A)) Θ M t (κ + κ') (n + n')
def X2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ (K : Type) [NontriviallyNormedField K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d e : ℕ) (ϖ : K) V U δ s (i : K →+* ℂ_[l]) (β : Fin d → F) φ μ (M t : ℕ) Θ, HodgeTateEtaleChartDefinitions.IsFrobeniusDerivationField (d := d) (𝓔 := 𝓔) (l ^ e) ϖ V U δ → HodgeTateEtaleChartDefinitions.IsBoundedSeriesEmbedding (l ^ e) V U δ s →
    (∀ c, ‖i c‖ = ‖c‖) → Set.range i = k.1 → IsPrimeToLIndexCoordinates l β φ μ → IsAdmissibleLevel₄ F l M → i ∘ Θ ∈ BoundedFormsSpan j k Ω M (fun _ => 2 * t) → ‖s (se φ Θ) - 1‖ < 1 → 0 < t →
  ∀ y κ, 0 ≤ κ → HodgeTateEtaleChartDefinitions.HasUnitJacobian δ y → (∀ a, y a ∈ BoundedFormsFiltration j k Ω i (fun A => s (se φ A)) Θ M t 0 1) → HodgeTateEtaleChartDefinitions.IsFilteredWithConnection y (BoundedFormsFiltration j k Ω i (fun A => s (se φ A)) Θ M t κ)
def Z0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ V M (A a : 𝓞 F → Qc), MultivariableSenOperator V → B0 j V M A a → IsBoundedCoeffsOver j Ω A →
  ∃ M' ≠ 0, M ∣ M' ∧ IsLimitOfFiniteSlopeForms j k Ω M' V A
def Z2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ (M N R e : ℕ) κ (ω : 𝓞 F) (r : ℝ) (f : Fin R → 𝓞 F → ℂ_[l]), IsAdmissibleLevel₄ F l M → M ∣ N → 0 ≤ κ → Pp l ω →
  HeckeSemisimplicity j M N κ ω → LinearIndependent ℂ_[l] f → (Submodule.span k.1 (Set.range f) : Set _) = BoundedHeckeUBackwardOrbitSet k ((l : 𝓞 F) ^ e) r (BoundedFormsSpan j k Ω M κ) →
  (∀ c : ℂ_[l], ∀ g ∈ Submodule.span ℂ_[l] (Set.range f), g ≠ 0 → HeckeUOperator ω g = c • g → ‖j (pw (κ - 2) ω)‖ < ‖c‖ ^ 2) →
  ∃ (B : Matrix (Fin R) (Fin R) ℂ_[l]) (A a : Fin R → 𝓞 F → Qc) (la : Fin R → Qc), IsUnit B ∧ ∀ z, j ∘ A z = ∑ b, B b z • f b ∧
    IsHilbertModularFormCoeffs (G1 F M) κ (A z) ∧ HeckeUOperator ω (A z) = la z • A z ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π (A z) = a z π • A z
def Z1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ V (M M' N : ℕ) (A a : 𝓞 F → Qc) ω, MultivariableSenOperator V → B0 j V M A a → M' ≠ 0 → M ∣ M' → M' ∣ N →
  IsLimitOfFiniteSlopeForms j k Ω M' V A → Pp l ω → 1 < ‖j (pw (V - 2) ω)‖ → (∀ m : ℕ, 1 ≤ m → HeckeSemisimplicity j M' N (fun τ => V τ + 2 * m) ω) →
  ∃ (m : ℕ → ℕ) (R : ℕ), (∀ n, 0 < m n ∧ l ^ n ∣ m n) ∧ Nonempty (EigensystemLimitData k (IsPositiveDegreeOnePrimeOneMod N) (okF j M' N V ω m) (fun π => j (a π) / rt j V π) R)
def IdempotentLiftingStatement : Prop := ∀ (l R : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (T : ℕ → Matrix (Fin R) (Fin R) ℂ_[l]) T₀ (x : ℂ_[l]), (∀ n, HasEntriesInSubfield k (T n)) → x ∈ k.1 →
  Tendsto T atTop (nhds T₀) → ∃ (e : ℕ → Matrix (Fin R) (Fin R) ℂ_[l]) (e₀ : _), Tendsto e atTop (nhds e₀) ∧ IsNilpotent ((T₀ - x • 1) * e₀) ∧
    (∀ v, T₀ *ᵥ v = x • v → e₀ *ᵥ v = v) ∧ ∀ n, e n * e n = e n ∧ HasEntriesInSubfield k (e n) ∧ e n ∈ Algebra.adjoin ℂ_[l] {T n}
def Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (P : Type) (Q : P → Prop) ok x R, EigensystemLimitData k Q ok x R →
  ∃ (n₀ R' : ℕ) (Z : EigensystemLimitData k Q (fun n => ok (n + n₀)) x R'), ∀ p, Q p → IsNilpotent (Z.T₀ p - x p • 1)
end PadicSections.G.HilbertFormsHodgeTate
