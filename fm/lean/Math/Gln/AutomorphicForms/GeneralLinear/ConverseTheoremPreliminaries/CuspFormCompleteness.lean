import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion
import Gln.AutomorphicForms.GeneralLinear.SmoothVectors.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}
structure Ker (M : (Ad k)ˣ) (α : G k m → ℝ) : Prop where
  cont : Continuous α
  cpt : HasCompactSupport α
  pos : 0 < α 1 ∧ ∀ y, 0 ≤ α y
  inv : ∀ y, α y⁻¹ = α y
  lev : ∀ z y, Near Set.univ 0 M z → α (z * y) = α y
  cj : ∀ o y, transposeInverse₃ o = o → α ((jE o)⁻¹ * y * jE o) = α y
  fin : ∀ y, α y ≠ 0 → Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y)
  dif : ∀ N : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ (u : GL (Fin m) (EE k)) y, ‖u.val - 1‖ ≤ δ →
    |∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℝ) * α ((jE u ^ j)⁻¹ * y)| ≤ C * ‖u.val - 1‖ ^ N
def IsPositiveScalarInvariant (F : G k m → ℂ) : Prop := ∀ x g, F (blockScalarDiagonal m (zr k x) * g) = F g
variable [AdeleTopologyProperties k]
def cv (α : G k m → ℝ) (F : G k m → ℂ) (g : G k m) : ℂ := ∫ y, (α y : ℂ) * F (g * y) ∂Measure.haar
variable (k m) in
def mu0 : Measure (G k m) := (qm k m m).restrict {g | lnd g ∈ Set.Icc (0 : ℝ) 1}
def IsBoundedCuspidalOfLevel (M : (Ad k)ˣ) (φ : AdelicBoundedContinuous k m) : Prop := IsCuspidalFunction₂ φ ∧ IsPositiveScalarInvariant φ ∧ Lev Set.univ M φ
end

def St_ker : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (m : ℕ), ∀ U ∈ 𝓝 (1 : G k m),
  ∃ M α, IsModulus₂ Set.univ M ∧ Ker M α ∧ Function.support α ⊆ U
def SliceMeasureIntegration : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ), 0 < m → IsFiniteMeasure (mu0 k m) ∧ ∀ f : G k m → ℝ≥0∞, Measurable f → IsInvariantRationalUnipotentFromRow m f →
  ((∀ x g, f (blockScalarDiagonal m (zr k x) * g) = f g) → (∀ ρ : ℝ → ℝ≥0∞, Measurable ρ →
    ∫⁻ g, f g * ρ (lnd g) ∂qm k m m = (∫⁻ t, ρ t) * ∫⁻ g, f g ∂mu0 k m) ∧ ∀ y, ∫⁻ g, f (g * y) ∂mu0 k m = ∫⁻ g, f g ∂mu0 k m) ∧
  ∀ a b : ℝ, ∫⁻ g, ∫⁻ t in Set.Icc a b, f (blockScalarDiagonal m (zr k ((t - lnd g) / m)) * g) ∂volume ∂mu0 k m =
    ∫⁻ g in {g | lnd g ∈ Set.Icc a b}, f g ∂qm k m m
def St_cnt : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (K : Set (G k m)), IsCompact K → ∃ C r : ℝ, ∀ (x : Fin m → ℝ) (B : ℝ), 0 ≤ B → (∀ i j, x i - x j ≤ B) →
  ∃ s : Finset (GL (Fin m) k), (s.card : ℝ) ≤ C * Real.exp (r * B) ∧
    ∀ γ, (dg fun i => zr k (x i))⁻¹ * rat γ * dg (fun i => zr k (x i)) ∈ K → γ ∈ s
def IntegralOverTranslatedCompactBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (K : Set (G k m)), 0 < m → IsCompact K → ∃ C r : ℝ, ∀ (x : Fin m → ℝ) (B : ℝ), 0 ≤ B →
  (∀ i j, x i - x j ≤ B) → ∀ f : G k m → ℝ≥0∞, Measurable f → IsInvariantRationalUnipotentFromRow m f → (∀ x g, f (blockScalarDiagonal m (zr k x) * g) = f g) →
    ∫⁻ y in K, f (dg (fun i => zr k (x i)) * y) ∂Measure.haar ≤ ENNReal.ofReal (C * Real.exp (r * B)) * ∫⁻ g, f g ∂mu0 k m
def ConvolutionLevelProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) M (α : G k m → ℝ) (F : G k m → ℂ), Ker M α → Continuous F → Continuous (cv α F) ∧
  Lev Set.univ M (cv α F) ∧ (IsCuspidalFunction₂ F → IsCuspidalFunction₂ (cv α F)) ∧ (IsPositiveScalarInvariant F → IsPositiveScalarInvariant (cv α F)) ∧
  (∀ o g, transposeInverse₃ o = o → cv α (fun x => F (x * jE o)) g = cv α F (g * jE o)) ∧
  ∀ v ϖ, Unif v ϖ → ∀ i ≤ m, (∀ x ∈ KO v m, ∀ g, F (g * finitePlaceEmbedding v x) = F g) →
    cv α (hecke v (blockScalarDiagonal i ϖ) F) = hecke v (blockScalarDiagonal i ϖ) (cv α F)
def GodementBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) M (α : G k m → ℝ), 0 < m → Ker M α → ∃ C : ℝ, ∀ F : G k m → ℂ, Continuous F → IsCuspidalFunction₂ F → IsPositiveScalarInvariant F →
  ∀ g, ‖cv α F g‖ₑ ≤ ENNReal.ofReal C * ∫⁻ g, ‖F g‖ₑ ∂mu0 k m
def ConvolutionPairingAdjoint : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : G k m → ℂ) (φ : AdelicBoundedContinuous k m), 0 < m → Continuous F → IsInvariantRationalUnipotentFromRow m F → IsPositiveScalarInvariant F → Integrable F (mu0 k m) →
  IsInvariantRationalUnipotentFromRow m φ → IsPositiveScalarInvariant φ → (∀ y, ∫ g, F (g * y) * φ (g * y) ∂mu0 k m = ∫ g, F g * φ g ∂mu0 k m) ∧
    (∫ g, ‖φ g‖ ^ 2 ∂mu0 k m = 0 → φ = 0) ∧ ∀ M α, Ker M α → ∫ g, cv α F g * φ g ∂mu0 k m = ∫ g, F g * cv α φ g ∂mu0 k m
def St_hs : Prop := ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsFiniteMeasure μ] (V : Submodule ℂ (BoundedContinuousFunction X ℂ)) (A : V →ₗ[ℂ] V) (C : ℝ),
  IsClosed (V : Set (BoundedContinuousFunction X ℂ)) → (∀ φ : V, ‖(A φ).1‖ ≤ C * ∫ x, ‖φ.1 x‖ ∂μ) →
  (∀ φ ψ : V, ∫ x, (A φ).1 x * conj (ψ.1 x) ∂μ = ∫ x, φ.1 x * conj ((A ψ).1 x) ∂μ) →
  (∀ c ≠ 0, FiniteDimensional ℂ (Module.End.eigenspace A c)) ∧ ∀ φ : V,
    (∀ c ≠ 0, ∀ e ∈ Module.End.eigenspace A c, ∫ x, φ.1 x * conj (e.1 x) ∂μ = 0) → A (A φ) = 0
def JointEigenvectorsSpan : Prop := ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (b : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (𝒯 : Set (Module.End ℂ E)),
  (∀ x, b x x = 0 → x = 0) → (∀ S ∈ 𝒯, ∀ T ∈ 𝒯, Commute S T) →
  (∀ T ∈ 𝒯, ∃ S ∈ 𝒯, ∃ S' ∈ 𝒯, ∀ x y, b (T x) y = b x (S (S' y))) → Submodule.span ℂ {x | ∀ T ∈ 𝒯, ∃ c : ℂ, T x = c • x} = ⊤
def LocalCartanDecomposition : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (g : GL (Fin n) (v.adicCompletion k)), ∃ x ∈ KO v n, ∃ x' ∈ KO v n, ∃ t, g = x * dg t * x'
def SphericalHeckeGeneratorsCommute : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (v : Pl k) ϖ (i : ℕ) (φ : G k n → ℂ), Unif v ϖ → i ≤ n → (∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) →
  (∀ x ∈ KO v n, ∀ g, hecke v (blockScalarDiagonal i ϖ) φ (g * finitePlaceEmbedding v x) = hecke v (blockScalarDiagonal i ϖ) φ g) ∧
  (∀ ϖ', Unif v ϖ' → hecke v (blockScalarDiagonal i ϖ') φ = hecke v (blockScalarDiagonal i ϖ) φ) ∧
  ∀ j ≤ n, hecke v (blockScalarDiagonal i ϖ) (hecke v (blockScalarDiagonal j ϖ) φ) = hecke v (blockScalarDiagonal j ϖ) (hecke v (blockScalarDiagonal i ϖ) φ)
def HeckeOperatorTranspose : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (v : Pl k) ϖ (i : ℕ) (φ ψ : AdelicBoundedContinuous k m), 0 < m → Unif v ϖ → i ≤ m → IsInvariantRationalUnipotentFromRow m φ → IsPositiveScalarInvariant φ → IsInvariantRationalUnipotentFromRow m ψ → IsPositiveScalarInvariant ψ →
  (∀ x ∈ KO v m, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g ∧ ψ (g * finitePlaceEmbedding v x) = ψ g) → ∫ g, hecke v (blockScalarDiagonal i ϖ) φ g * ψ g ∂mu0 k m =
    ∫ g, φ g * hecke v (blockScalarDiagonal (m - i) ϖ) ψ (g * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹)) ∂mu0 k m
def St_eig : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (h : 0 < m) M (E : Submodule ℂ (AdelicBoundedContinuous k m)), FiniteDimensional ℂ E → IsModulus₂ Set.univ M → (∀ φ ∈ E, IsBoundedCuspidalOfLevel M φ) →
  (∀ φ ∈ E, (∀ o, transposeInverse₃ o = o → RightTranslationOperator₂ (jE o) φ ∈ E) ∧ (∀ z, RightTranslationOperator₂ (blockScalarDiagonal m z) φ ∈ E) ∧ ∀ v ϖ, ‖pv v M.val‖ = 1 → Unif v ϖ → ∀ i ≤ m,
    ∃ ψ ∈ E, ⇑ψ = hecke v (blockScalarDiagonal i ϖ) φ) → E ≤ Submodule.span ℂ {φ | φ ∈ E ∧ ∃ hφ, Pure ⟨m, h, φ, hφ⟩}
def CuspidalSpectralCompletenessStep : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (h : 0 < m) M (α : G k m → ℝ) (D : G k m → ℂ), IsModulus₂ Set.univ M → Ker M α → Continuous D → IsCuspidalFunction₂ D → IsPositiveScalarInvariant D →
  Integrable D (mu0 k m) → (∀ φ hφ, Pure ⟨m, h, φ, hφ⟩ → IsPositiveScalarInvariant φ → ∫ g, D g * φ g ∂mu0 k m = 0) → cv α (cv α (cv α D)) = 0
def St_nz : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : G k m → ℂ) g, Continuous F → F g ≠ 0 → ∃ U ∈ 𝓝 (1 : G k m), ∀ M α, Ker M α →
  Function.support α ⊆ U → cv α (cv α (cv α F)) g ≠ 0
def AveragingOverRealScalars : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (D : G k m → ℂ), 0 < m → Continuous D → IsCuspidalFunction₂ D → IntegrableOnDetBands D → D ≠ 0 → ∃ (a b : ℝ) (D₁ : G k m → ℂ),
  Continuous D₁ ∧ IsCuspidalFunction₂ D₁ ∧ IsPositiveScalarInvariant D₁ ∧ Integrable D₁ (mu0 k m) ∧ D₁ ≠ 0 ∧ ∀ φ : AdelicBoundedContinuous k m, IsInvariantRationalUnipotentFromRow m φ → IsPositiveScalarInvariant φ →
    ∫ g, D₁ g * φ g ∂mu0 k m = ∫ g in {g | lnd g ∈ Set.Icc a b}, D g * φ g ∂qm k m m
def St_spec : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], Spec k

end GeneralLinearForms.ConverseTheoremPreliminaries
