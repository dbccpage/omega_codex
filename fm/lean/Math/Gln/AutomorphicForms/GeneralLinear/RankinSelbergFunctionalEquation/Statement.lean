import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SelfDualMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LevelFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LocalLevelBound GeneralLinearForms.LevelCuts

section
variable {k : Type} [Field k] [NumberField k] (S : Finset (Pl k))
def HasClassLevelOnPlaces (M : (Ad k)ˣ) (f : Form k) : Prop := ∀ v ∈ S, ∃ φ, InCuspidalClass f φ ∧ HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) φ
def HasModelOfLevel [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k) (M : (Ad k)ˣ) (b : Sys k) (L : (k →+* ℂ) → List CharacterEntry) (κ : G k f.n → ℂ) : Prop :=
  Par f S b ∧ (∀ τ, (L τ).length = f.n) ∧ κ 1 ≠ 0 ∧ ∃ 𝒰, IsClosedInvariantFormSpace f M 𝒰 ∧ (∀ v ∈ 𝒰, ∀ u ∉ S, Sat u v (b u)) ∧ MdK A L 𝒰 κ
def Eqv {m : ℕ} (N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (κ : G k m → ℂ) : Prop := ∀ y x, Uni y → IsTrivialOffPlaces S y → Near S 0 N x → κ (y * x) = conj (psi (sup 0 y)) * χ (GeneralLinearGroup.det x) * κ 1
def RSe (γ : Sys k) (D : ℕ) (B : ℝ) : Prop := ∃ (T : Multiset CharacterEntry) (Λ z : ℂ → ℂ) (C : ℝ), T.card = D ∧ Differentiable ℂ Λ ∧ (∀ s : ℂ, 1 ≤ s.re → ‖z s‖ ≤ C * Real.exp (B * s.re)) ∧
  ∀ Y Y', IsEuler S (fun u => eulerFactorPolynomial (γ u)) Y → IsEuler S (fun u => eulerFactorPolynomial ((γ u).map (·⁻¹))) Y' → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Λ s = Y s ∧ Λ (1 - s) * GaussianGammaProductRight ℝ T (1 - s) = GaussianGammaProductLeft ℝ T (1 - s) * z s * Y' s
def RSx (γ : Sys k) (T : Multiset CharacterEntry) : Prop := ∃ Λ z : ℂ → ℂ, Differentiable ℂ Λ ∧ IsFiniteExponentialSum z ∧
  ∀ Y Y', IsEuler S (fun u => eulerFactorPolynomial (γ u)) Y → IsEuler S (fun u => eulerFactorPolynomial ((γ u).map (·⁻¹))) Y' → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Λ s = Y s ∧ Λ (1 - s) * GaussianGammaProductRight ℝ T (1 - s) = GaussianGammaProductLeft ℝ T (1 - s) * z s * Y' s
def IsSmallLevelAtPlaces (n : ℕ) (N : (Ad k)ˣ) : Prop := ∀ D, IsDif D → ∀ u ∈ S, ∀ i : ℕ, 0 < i → i ≤ n → ‖pv u N.val‖ * ‖pv u D.val‖ < ‖(i : u.adicCompletion k)‖
end
def St_up : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) c (a : ℕ) φ (t : v.adicCompletion k) D, IsDif D → HasScalarZetaCoefficients v μ f c → Ord c a → InCuspidalClass f φ →
  HasLevelAlong v (finitePlaceEmbedding v) t φ → t ≠ 0 → ‖t‖ < 1 → q v ^ a ≤ (‖pv v D.val‖ / ‖t‖) ^ f.n
def ControlledLevelTwist : Prop := OnA fun k _ _ _ _ _ S M => ∀ (f : Form k) (ε : ℤ) (M₀ : (Ad k)ˣ), ε = 1 ∨ ε = -1 → HasClassLevelOnPlaces S M f → IsModulus₂ S M₀ → ∃ ν : G k f.n →₀ ℂ, (∀ y ∈ ν.support, IsTrivialOffPlaces S y) ∧
  ∀ φ, InCuspidalClass f φ → Lev Set.univ M₀ φ → Lev Set.univ (M ^ (2 * f.n)) (act ν φ) ∧ ∀ y, Ofs S y → co (ε : k) 0 (act ν φ) y = co (ε : k) 0 φ y
def ControlledLevelModelExists : Prop := OnA fun k _ _ _ _ A S M => ∀ (g : Form k) b, Par g S b → HasClassLevelOnPlaces S M g → ∃ L κ, HasModelOfLevel S A g (M ^ (2 * g.n)) b L κ ∧ IsArchimedeanParameterList volume A g L
def St_tw : Prop := OnA fun k _ _ _ _ A S M => ∀ (m : ℕ) h0 φ hφ b L κ N a χ e, HasModelOfLevel S A ⟨m, h0, φ, hφ⟩ M b L κ → MatrixZetaIntegrals.TwistingDatum S N a χ → (∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v)) → (∀ v, ‖pv v N.val‖ ≤ ‖pv v M.val‖) →
  ∃ φ' hφ' κ', HasModelOfLevel S A ⟨m, h0, φ', hφ'⟩ (N ^ 2) (tw b e) L κ' ∧ Eqv S N χ κ'
def PartialRankinSelbergFunctionalEquation : Prop := OnA fun k _ _ _ _ A S M => ∀ (m : ℕ) h0 φ hφ a b β L κ (Φ : G k (m + 1) → ℂ) M' N a' χ, (∀ τ, (β τ).length = m + 1) → HasLocalGodementJacquetData A S a β Φ → Lev Set.univ M Φ → (∀ u ∉ S, ∀ z ∈ a u, (q u)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q u) →
  HasModelOfLevel S A ⟨m, h0, φ, hφ⟩ M' b L κ → Eqv S N χ κ → MatrixZetaIntegrals.TwistingDatum S N a' χ → (∀ v, ‖pv v N.val‖ ≤ ‖pv v (M ^ 25 ^ m).val‖) → IsSmallLevelAtPlaces S m N →
  RSe S (fun u => ten (a u) (b u)) (Module.finrank ℚ k * ((m + 1) * m)) (-(m * (m + 1) * 2 * 5 ^ m) * ln N) ∧ RSx S (fun u => ten (a u) (b u)) (∑ τ, ArchimedeanWhittaker.entrySums (β τ) (L τ))
def St_set : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), ∃ K : ℕ, K ≠ 0 ∧ ∀ N : ℕ, N ≠ 0 → ∃ (S : Finset (Pl k)) (M : (Ad k)ˣ), DeepCharacters.IsPlacesOverModulus (2 * K * N) S ∧ IsModulusBelowDifferent S M ∧ WhittakerRays.IsUnramifiedCharacterOff (1 : k) S ∧ IsSmallLevelAtPlaces S n M ∧ (∀ v ∈ S, pv v M.val = (2 * K * N : ℕ)) ∧
  -ln M ≤ Module.finrank ℚ k * Real.log (2 * K * N : ℕ)

end GeneralLinearForms.LevelFunctionalEquation
