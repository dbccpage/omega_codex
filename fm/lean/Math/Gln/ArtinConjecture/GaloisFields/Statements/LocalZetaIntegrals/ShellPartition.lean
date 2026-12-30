import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.AbsoluteConvergence
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGalois.ShellSumWhittakerSupport
def ShP : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x), 2 ≤ n →
  (∀ a : Fin n → ℤ, MeasurableSet {z : x.K × (Fin (n - 1) → x.K) | InSh D a (CompanionTorusMatrix (n := n) z.1 z.2)}) ∧
  (∀ (a b : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) x.K), InSh D a M → InSh D b M → a = b) ∧
  ∀ z : x.K × (Fin (n - 1) → x.K), z.1 ≠ 0 → ∃ a, InSh D a (CompanionTorusMatrix (n := n) z.1 z.2)
def CompanionIntegralEquivariant : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) (f : x.K → ℂ) (m : ℕ) (Φ : Fn x n), 2 ≤ n → IsElementaryFunction D f m Φ →
  (∀ v (M : Matrix (Fin n) (Fin n) x.K), M.det ≠ 0 → (∫ c, psiL D c * Φ (cm c * (unip v * M)) ∂Measure.pi fun _ => D.dx) =
    (psiN D v)⁻¹ * ∫ c, psiL D c * Φ (cm c * M) ∂Measure.pi fun _ => D.dx) ∧
  ∀ (M : Matrix (Fin n) (Fin n) x.K) (j : x.G n), M.det ≠ 0 → InPrincipalCongruenceSubgroup m j.val →
    (∫ c, psiL D c * Φ (cm c * (M * j.val)) ∂Measure.pi fun _ => D.dx) = ∫ c, psiL D c * Φ (cm c * M) ∂Measure.pi fun _ => D.dx
def WhittakerSupportAndGrowth : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) (W : x.G n → ℂ) (m : ℕ), 2 ≤ n → 0 < m → Mod W →
  (∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g) → (∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) →
  ∀ B : ℝ, ∃ (T R C : ℝ) (M : ℕ), ∀ (θ : x.K) (ρ : Fin (n - 1) → x.K), θ ≠ 0 → ‖r0 ρ‖ ≤ B → ev W (CompanionTorusMatrix θ ρ) ≠ 0 →
    ‖θ‖ ≤ T ∧ (∀ i, ‖ρ i‖ ≤ R) ∧ ‖ev W (CompanionTorusMatrix θ ρ)‖ ≤ C * ‖θ‖ ^ (-(M : ℤ))
def MultiplicativeHaarInCoordinates : Prop := ∀ (x : LF) (D : Ms x),
  (∀ g : x.K → ℝ≥0∞, Measurable g → ∫⁻ θ, g θ * ‖θ‖ₑ⁻¹ ∂D.dx =
    ENNReal.ofReal (vU D / (D.dk 1 Set.univ).toReal) * ∑' a : ℤ, ∫⁻ k, g ((D.ϖ ^ a).val * k.1.val 0 0) ∂D.dk 1) ∧
  ∀ g : x.K → ℂ, Integrable (fun θ => g θ * (‖θ‖⁻¹ : ℝ)) D.dx →
    HasSum (fun a : ℤ => ∫ k, g ((D.ϖ ^ a).val * k.1.val 0 0) ∂D.dk 1)
      ((((D.dk 1 Set.univ).toReal / vU D : ℝ) : ℂ) * ∫ θ, g θ * (‖θ‖⁻¹ : ℝ) ∂D.dx)
def ElementaryIdentityOfShellSum : Prop := ShP → ElementaryIdentityOfEquivariant
def ConvergenceOfShellSum : Prop := ShP → CompanionIntegralEquivariant → ConvergenceOfShellIdentity
def IntegrableOfWhittakerSupport : Prop := WhittakerSupportAndGrowth → MultiplicativeHaarInCoordinates → ElementaryIntegrable
end ArtinGalois.ShellSumWhittakerSupport
