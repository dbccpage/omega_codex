import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def GlobalWhittakerConditions [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (S : Finset (Pl k)) (M : (Ad k)ˣ) (a : Sys k) (β : (k →+* ℂ) → List CharacterEntry) (ω : (Ad k)ˣ → ℂ) (r : ℕ) (Θ : G k n → ℂ) : Prop :=
  GodementJacquet.HasModerateGrowthOfOrder r Θ ∧ IsInvariantRationalUnipotentFromRow n Θ ∧ (∀ z g, Θ (blockScalarDiagonal n z * g) = ω z * Θ g) ∧ (∀ u ∉ S, Sat u Θ (a u)) ∧ (∀ τ, GG volume (jA A τ) (β τ) Θ) ∧ Lev Set.univ M Θ
def LocalWhittakerConditions (r : ℕ) (L : List CharacterEntry) (w : GL (Fin n) ℝ → ℂ) : Prop := Continuous w ∧ (∀ y g, Uni y → w (y * g) = ek (((1 : ℤ) : ℝ) * sup 0 y) * w g) ∧ (∃ C : ℝ, ∀ x, ‖w x‖ ≤ C * bn x ^ r) ∧
  (∃ ω : ℝˣ → ℂ, ∀ z g, w (blockScalarDiagonal n z * g) = ω z * w g) ∧ GG volume (MonoidHom.id _) L w

def StabilityUnderRealConvolution : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n r : ℕ), ∃ r' : ℕ, ∀ (S : Finset (Pl k)) M a β ω (Θ : G k n → ℂ), GlobalWhittakerConditions A S M a β ω r Θ →
  (∀ τ x₀, GlobalWhittakerConditions A S M a β ω r fun g : G k n => Θ (g * jA A τ x₀)) ∧ (∀ g : G k n, ∃ C : ℝ, ∀ τ x, ‖co 1 0 Θ (g * jA A τ x)‖ ≤ C * bn x ^ r') ∧
  ∀ τ (κ₁ : GL (Fin n) ℝ → ℂ), Measurable κ₁ → IGc volume (fun x => κ₁ x * (bn x ^ r' : ℝ)) → GlobalWhittakerConditions A S M a β ω r (cJ A τ κ₁ Θ) ∧
    (∀ g, co 1 0 (cJ A τ κ₁ Θ) g = GeneralLinearIntegral volume fun x => co 1 0 Θ (g * jA A τ x) * κ₁ x) ∧
    ∀ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, glInfiniteComponent y = 1) → cJ A τ κ₁ (act μ Θ) = act μ (cJ A τ κ₁ Θ)
def GodementJacquetEquationOfWhittaker : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n r : ℕ) (τ : k →+* ℂ) (L : List CharacterEntry) (Θ : G k n → ℂ), GodementJacquet.HasModerateGrowthOfOrder r Θ → GG volume (jA A τ) L Θ →
  GG volume (jA A τ) L (co 1 0 Θ) ∧ ∀ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, glInfiniteComponent y = 1) → GG volume (jA A τ) L (act μ Θ)
def RamifiedCutoffCombinationExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (M : (Ad k)ˣ), S.Nonempty → IsModulus₂ S M → ∃ (μ : G k (m + 1) →₀ ℂ) (M' : (Ad k)ˣ) (aS : G k m → ℂ),
  IsModulus₂ S M' ∧ (∀ y ∈ μ.support, IsTrivialOffPlaces S y) ∧ aS 1 ≠ 0 ∧ ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ → Lev Set.univ M' (act μ Θ) ∧ ColumnMeansVanishOn 1 {g | ∀ u ∈ S, HasLastRowZeroOffDiagonal (gv u g)} (act μ Θ) ∧
    ∀ h y, IsTrivialOffPlaces S h → Ofs S y → co 1 0 (act μ Θ) (uh h * y) = aS h * co 1 0 Θ y
def WhittakerFactorsAlongLowerBlock : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (S : Finset (Pl k)) a β (Φ₀ : G k (m + 1) → ℂ), (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) →
  HasLocalGodementJacquetData A S a β Φ₀ → ∃ (M : (Ad k)ˣ) (ω : (Ad k)ˣ → ℂ) (r : ℕ) (Θ₁ : G k (m + 1) → ℂ), ∃ ai : (k →+* ℂ) → GL (Fin m) ℝ → ℂ, IsModulus₂ S M ∧ GlobalWhittakerConditions A S M a β ω r Θ₁ ∧ co 1 0 Θ₁ 1 ≠ 0 ∧
    ∀ τ h g, gA A τ g = 1 → co 1 0 Θ₁ (jA A τ (up m.le_succ h) * g) = ai τ h * co 1 0 Θ₁ g
def WhittakerFactorsAtOneRealPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (S : Finset (Pl k)) M a β ω r (Θ₁ : G k (m + 1) → ℂ) (ai : (k →+* ℂ) → GL (Fin m) ℝ → ℂ),
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → S.Nonempty → IsUnramifiedCharacterOff (1 : k) S → (∀ u ∉ S, (0 : ℂ) ∉ a u) → IsModulus₂ S M → GlobalWhittakerConditions A S M a β ω r Θ₁ → co 1 0 Θ₁ 1 ≠ 0 →
  (∀ τ h g, gA A τ g = 1 → co 1 0 Θ₁ (jA A τ (up m.le_succ h) * g) = ai τ h * co 1 0 Θ₁ g) → ∃ (M' : (Ad k)ˣ) (Θ : G k (m + 1) → ℂ), IsModulus₂ S M' ∧ GlobalWhittakerConditions A S M' a β ω r Θ ∧ co 1 0 Θ 1 ≠ 0 ∧
    ∀ τ x y, gA A τ y = 1 → co 1 0 Θ (y * jA A τ x) * co 1 0 Θ 1 = co 1 0 Θ (jA A τ x) * co 1 0 Θ y
def WhittakerProductOverRealPlaces : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n : ℕ) (S : Finset (Pl k)) M a β ω r (Θ : G k n → ℂ), GlobalWhittakerConditions A S M a β ω r Θ → co 1 0 Θ 1 ≠ 0 →
  (∀ τ x y, gA A τ y = 1 → co 1 0 Θ (y * jA A τ x) * co 1 0 Θ 1 = co 1 0 Θ (jA A τ x) * co 1 0 Θ y) → ∃ r' κ w, WhittakerFactorsAtInfinity A 1 Θ κ w ∧ κ 1 ≠ 0 ∧ ∀ τ, LocalWhittakerConditions r' (β τ) (w τ) ∧ w τ 1 ≠ 0
def FactorisableVectorOfFactorisation : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (S : Finset (Pl k)) M a β ω r r' κ w (Θ : G k (m + 1) → ℂ), IsModulus₂ S M → (∀ u ∉ S, (0 : ℂ) ∉ a u) → GlobalWhittakerConditions A S M a β ω r Θ →
  WhittakerFactorsAtInfinity A 1 Θ κ w → κ 1 ≠ 0 → (∀ τ, LocalWhittakerConditions r' (β τ) (w τ) ∧ w τ 1 ≠ 0) → ∃ w' Θ', IsFactorisableAutomorphic (n := m + 1) A S M a β κ w' Θ' ∧ ∀ τ, w' τ 1 ≠ 0

end GeneralLinearForms.ArchimedeanConverse
