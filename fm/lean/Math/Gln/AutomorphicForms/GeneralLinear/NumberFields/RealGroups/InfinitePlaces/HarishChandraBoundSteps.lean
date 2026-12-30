import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.EigenformChoices
import Gln.GaussianModel.FormsAsCovers.Correspondence.Main
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.ArchimedeanWhittaker (IsUnitaryGL dd)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (E)
open FormsAsCovers.Infinity FormsAsCovers.Infinity.True.ResonantSeries RamanujanBound.Cusp.Spectrum

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def V (f : Form k) (w : G k f.n → ℂ) : Prop := w = 0 ∨ WhittakerRays.InCuspidalClass f w
def nm [AdeleTopologyProperties k] (w : G k n → ℂ) : ℝ := √(∫ g, ‖w g‖ ^ 2 ∂mu0 k n)
def XiTimesSizePower (Ξ : GL (Fin n) ℂ → ℝ) (ε : ℝ) (g : GL (Fin n) ℂ) : ℝ := Ξ g * AdaptedFunctions.sz g ^ ε
def IsUnitaryCartanDecomposition (g : GL (Fin n) ℂ) (t : Fin n → ℂˣ) : Prop := ∏ i, ‖(t i).val‖ = 1 ∧ ∃ x x', IsUnitaryGL x ∧ IsUnitaryGL x' ∧ g = x * dg t * x'
def IsComplexPlaceIdentification (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace k)) : Prop :=
  ∀ (v : {w : InfinitePlace k // w.IsComplex}) (g : GL (Fin n) ℂ) (a b : Fin n), ((ι g).val a b).2 v = g.val a b
end

def InfinitePlaceStep : Prop := ∀ (k : Type) [Field k] [NumberField k], (∀ f : Form k, f.Bounds) → HalfIntegralAtInfinity k
def St_space : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k), (∀ (c : ℂ) w w', V f w → V f w' → V f (c • w + w')) ∧
  ∀ M, IsModulus₂ Set.univ M → IsClosed {w : AdelicBoundedContinuous k f.n | V f w ∧ Lev Set.univ M w} ∧
    ∀ α w, KernelsHeckeCharacters.Ker M α → V f w → V f (ConverseTheoremPreliminaries.cv α w) ∧ Lev Set.univ M (ConverseTheoremPreliminaries.cv α w)
def St_theta : Prop := ∀ m : ℕ, ∃ Ξ : GL (Fin (m + 1)) ℂ → ℝ, HarishChandraFunctionProperties (dd ℂ) Ξ ∧ Measurable Ξ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
  (∀ ν Ω, IsBiInvariantHaarMeasure ν → IsCompact Ω → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ∫⁻ z in Ω, ENNReal.ofReal (XiTimesSizePower Ξ ε (x * z * y)) ∂ν ≤ ENNReal.ofReal (C * (XiTimesSizePower Ξ ε x * XiTimesSizePower Ξ ε y))) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g t, IsUnitaryCartanDecomposition g t → XiTimesSizePower Ξ ε g ≤ C * E t ^ (1 - 2 * ε) ∧ XiTimesSizePower Ξ ε g⁻¹ ≤ C * E t ^ (1 - 2 * ε)
def St_one : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (P : AdelicFactorPlace k ℂ) τ (m : ℕ) φ hφ (Ξ : GL (Fin (m + 1)) ℂ → ℝ), P.Inf → P.InfinitesimalCharacterCompatible τ → HalfIntegralAtInfinity k →
  Eigen ⟨m + 1, m.succ_pos, φ, hφ⟩ → HarishChandraFunctionProperties (dd ℂ) Ξ →
  ∃ ψ, WhittakerRays.InCuspidalClass ⟨m + 1, m.succ_pos, φ, hφ⟩ ψ ∧ AdaptedFunctions.XiB Ξ fun h => ip (fun g => ψ (g * P.j h)) ψ
def Dense : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) ψ w, WhittakerRays.InCuspidalClass f ψ → V f w → ∀ δ : ℝ, 0 < δ →
  ∃ v ∈ Submodule.span ℂ (Set.range fun x : G k f.n => fun g => ψ (g * x)), nm (w - v) < δ
def St_dense : Prop := St_space → Dense
def Chh : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (P : AdelicFactorPlace k ℂ) τ (m : ℕ) φ hφ (ν : Measure (GL (Fin (m + 1)) ℂ)) a b (ε : ℝ), P.Inf → P.InfinitesimalCharacterCompatible τ → HalfIntegralAtInfinity k →
  Eigen ⟨m + 1, m.succ_pos, φ, hφ⟩ → IsBiInvariantHaarMeasure ν → IsContinuousCompactSupport₅ a → IsContinuousCompactSupport₅ b → 0 < ε → ε < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ w g t, V ⟨m + 1, m.succ_pos, φ, hφ⟩ w → IsUnitaryCartanDecomposition g t →
    nm (AdaptedFunctions.cj ν P.j b fun y => AdaptedFunctions.cj ν P.j a w (y * P.j g)) ≤ C * E t ^ (1 - 2 * ε) * nm w
def CowlingHaagerupHoweImplication : Prop := St_space → St_theta → St_one → Dense → Chh

def St_smooth : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace k)) (ν : Measure (GL (Fin n) ℂ)) S α φ₀,
  ν.IsHaarMeasure → Grand.Cusp.IsForm S α φ₀ → φ₀ ≠ 0 → ∃ N ≠ 0, ∃ μ φ φ₁, φ ≠ 0 ∧ Grand.Cusp.IsForm S α φ ∧ True.IsSmoothCusp ι N μ φ ∧ IsCuspFormOfLevel N φ ∧
    φ₁ ≠ 0 ∧ Grand.Cusp.IsForm S α φ₁ ∧ IsCuspFormOfLevel N φ₁ ∧
    ∀ D ∈ Capelli.envelope n, ∀ ψ, Capelli.Takes ι D φ ψ → ∃ a, IsContinuousCompactSupport₅ a ∧ ∀ x, ψ x = ∫ h, a h * φ₁ (x * archGL (ι h)) ∂ν
def St_place : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] (n : ℕ), Module.finrank ℚ k = 2 →
  ∃ (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace k)) (P : AdelicFactorPlace k ℂ) (τ : k →+* ℂ), IsComplexPlaceIdentification ι ∧ P.Inf ∧ P.InfinitesimalCharacterCompatible τ ∧ ∀ g, archGL (ι g) = P.j g
def St_cls : Prop := ∀ (k : Type) [Field k] [NumberField k] (m N : ℕ) S α (φ : G k (m + 1) → ℂ), N ≠ 0 → φ ≠ 0 → Grand.Cusp.IsForm S α φ → IsCuspFormOfLevel N φ →
  ∃ hφ, WhittakerRays.InCuspidalClass ⟨m + 1, m.succ_pos, φ, hφ⟩ φ
def St_ker : Prop := ∀ n : ℕ, ∃ ν : Measure (GL (Fin n) ℂ), IsBiInvariantHaarMeasure ν ∧ ∀ b : Capelli.Mat n → ℂ, IsKernel 0 b → ∃ b', IsContinuousCompactSupport₅ b' ∧
  ∀ F : GL (Fin n) ℂ → ℂ, Continuous F → ∫ x, b x * F (toGL x)⁻¹ = ∫ x, b' x * F x ∂ν
def St_pair : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (ι : GL (Fin (m + 1)) ℂ ≃ₜ* GL (Fin (m + 1)) (mixedEmbedding.mixedSpace k)), ∃ C : ℝ, 0 ≤ C ∧
  ∀ (u w : G k (m + 1) → ℂ) b, RamanujanSelberg.IsCuspForm u → IsKernel 0 b → IsVector w →
    ‖∫ y, (u y * ∫ x, b x * w (y * lift ι x)) ∂(RamanujanBound.Change.vol (m + 1) k)‖ ≤ C * nm (smear ι b u)
def AllAllowed (k : Type) [Field k] [NumberField k] : Prop := ∀ n, 2 ≤ n → ∀ f : FormsOfAllRanks.Statement.Eigenform n k, FormsAsCovers.Summit.Main.Allowed f
def St_allowed : Prop := Chh → St_smooth → St_place → St_cls → St_ker → St_pair →
  ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k], Module.finrank ℚ k = 2 → HalfIntegralAtInfinity k → AllAllowed k
def St_ind : Prop := ∀ (k : Type) [Field k] [NumberField k] [AutomorphicGLn.Statement.IsImaginaryQuadratic k], WeakInduction ℚ k → ∀ γ : ℕ → Multiset ℂ, R.Sum (R.res k γ) →
  ∃ δ : Pl ℚ → Multiset ℂ, R.Sum δ ∧ ∀ᶠ p : Pl ℚ in cofinite, (δ p).sum = (1 + AutomorphicGLn.Statement.quadChar k (Weights.Statement.ResidueFieldSize p)) * (γ (Weights.Statement.ResidueFieldSize p)).sum

end GeneralLinearForms.Link.A
