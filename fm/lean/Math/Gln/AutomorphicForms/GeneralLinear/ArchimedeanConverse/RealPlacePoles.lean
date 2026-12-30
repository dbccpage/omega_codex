import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ConverseData

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.GodementJacquet (shiftedSatakeUnion lsm MembersHaveParameters ArchimedeanParameterAssignment)

def Bth (β : List CharacterEntry) (p : Multiset ℂ) : Prop := (β : Multiset CharacterEntry).map (fun x => (x.1 % 2, x.2)) = p.bind fun z => {(0, z), (1, z)}

def St_outS : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (n : ℕ) (T S : Finset (Pl k)) (𝒲 : Set (G k n → ℂ)) Θ τ (s : ℂ) (L : Form k → ℂ → ℂ) (c : ℕ → ℕ × ℂ) (j : ℕ) (a : Sys k) (W' : G k n → ℂ),
  GodementJacquet.Bd c → 0 < j → j ≤ n → (∀ i, n - j ≤ i → i < n → c i = (0, -s)) → GodementJacquet.Ph T 𝒲 Θ → (∀ f, Differentiable ℂ (L f)) → (∀ f g, Same f g → L f = L g) →
  (∀ f : Form k, Pure f → ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, ∀ Ψ ∈ GodementJacquet.PolynomialGaussianFunctions f.n, GodementJacquet.Ent volume (infinitePlaceEmbedding _ e) Ψ f.φ (L f)) → W' 1 ≠ 0 → (∀ v ∉ S, Sat v W' (a v)) →
  (∀ g y, (∀ τ' ≠ τ, gr τ' y = 1) → (∀ v, gv v y = 1) → W' (g * y) = W' g) →
  (∀ (l : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] ℂ), IsBoundedByDerivativesOnOrthogonal (GodementJacquet.SmoothRealPrincipalSeries n c) l → (∀ f ∈ GodementJacquet.SmoothRealPrincipalSeries n c, ∀ y, Uni y → l (fun x => f (x * y)) = exp (2 * Real.pi * I * (sup 0 y : ℝ)) * l f) → ∀ f ∈ GodementJacquet.SmoothRealPrincipalSeries n c, (fun g => l (fun x => f (x * gr τ g)) * W' g) ∈ 𝒲) →
  GodementJacquet.Out L a s j fun _ => 1
def EntireClassFunctionOrderBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)) (τ : k →+* ℂ) T η κ (L : Form k → ℂ → ℂ) S (mm : Multiset (ℝ × Form k × Sys k)) (a : Sys k) (s : ℂ) (j : ℕ), IsOddCharacterWithParameters T η κ →
  (∀ f, Differentiable ℂ (L f)) → (∀ f g, Same f g → L f = L g) → (∀ f g, Eigen f → IsTwistAlmostEverywhere κ f g → ∀ s, analyticOrderAt (fun s => L f s * L g s) s ≤ pc (P f τ) s) → MembersHaveParameters mm S → (∀ᶠ v in cofinite, a v = dbl κ (shiftedSatakeUnion mm) v) →
  GodementJacquet.Out L a s j (fun _ => 1) → j ≤ pc (lsm mm P τ) s
def AuxiliaryAutomorphicStatement : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)) T η κ S (mm : Multiset (ℝ × Form k × Sys k)) (N : ℕ),
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → (∀ f L τ, Eigen f → IsArchimedeanParameterList volume A f L → pR (P f τ) = (L τ : Multiset CharacterEntry).map Prod.snd) → IsOddCharacterWithParameters T η κ → MembersHaveParameters mm S → mm ≠ 0 → (∀ v ∉ S, (dbl κ (shiftedSatakeUnion mm) v).card = N) →
  ∃ (β : (k →+* ℂ) → List CharacterEntry) (S₁ : Finset (Pl k)), (∀ τ, (β τ).length = N ∧ Bth (β τ) (pR (lsm mm P τ))) ∧ ∀ S' ⊇ S₁, IsUnramifiedCharacterOff (1 : k) S' → ∃ Φ : G k N → ℂ, HasLocalGodementJacquetData A S' (dbl κ (shiftedSatakeUnion mm)) β Φ

end GeneralLinearForms.ArchimedeanConverse
