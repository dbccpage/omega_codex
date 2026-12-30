import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.Defs

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def ex {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : Matrix (Fin n) (Fin n) 𝕜) : GL (Fin n) 𝕜 := (Matrix.isUnit_exp X).unit
def HS {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (F : ℂ → GL (Fin n) 𝕜 → ℂ) : Prop := Hol F ∧ ∀ s, Sm (F s)

def St_k1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (f f' : GL (Fin n) 𝕜 → ℂ), Sm f → Sm f' → Continuous f ∧
  (∀ g : GL (Fin n) 𝕜, Sm (fun x => f (x * g)) ∧ Sm fun x => f (g * x)) ∧ (∀ c : ℂ, Sm (c • f + f')) ∧ Sm (f * f') ∧ ∀ X, Sm (li X f)
def LieDerivativeRules : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (f f' : GL (Fin n) 𝕜 → ℂ), Sm f → Sm f' → ∀ X : Matrix (Fin n) (Fin n) 𝕜,
  (∀ Y (r : ℝ), li (r • X + Y) f = (r : ℂ) • li X f + li Y f) ∧
  (∀ g x : GL (Fin n) 𝕜, li X (fun x => f (x * g)) x = li (g⁻¹.val * X * g.val) f (x * g)) ∧
  (∀ g x : GL (Fin n) 𝕜, li X (fun x => f (g * x)) x = li X f (g * x)) ∧
  (∀ c : ℂ, li X (c • f + f') = c • li X f + li X f') ∧ li X (f * f') = li X f * f' + f * li X f'
def ChainRuleAlongCurve : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (f : GL (Fin n) 𝕜 → ℂ), Sm f → ∀ (z : ℝ → GL (Fin n) 𝕜) (Y : Matrix (Fin n) (Fin n) 𝕜) (s : ℝ),
  HasDerivAt (fun u => (z u).val) Y s → HasDerivAt (fun u => f (z u)) (li ((z s)⁻¹.val * Y) f (z s)) s
def InducedSpaceStability : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (f f' : GL (Fin n) 𝕜 → ℂ), f ∈ NormalisedPrincipalSeries L → f' ∈ NormalisedPrincipalSeries L → (∀ c : ℂ, c • f + f' ∈ NormalisedPrincipalSeries L) ∧ (∀ X, li X f ∈ NormalisedPrincipalSeries L) ∧
  (∀ a b, dH a b f ∈ NormalisedPrincipalSeries L) ∧ (∀ w, wordDerivative w f ∈ NormalisedPrincipalSeries L) ∧ ∀ g : GL (Fin n) 𝕜, (fun x => f (x * g)) ∈ NormalisedPrincipalSeries L
def St_k2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), IsCompact {x : GL (Fin n) 𝕜 | IsUnitaryGL x} ∧ (∀ x y : GL (Fin n) 𝕜, IsUnitaryGL x → IsUnitaryGL y → HasEntriesBoundedBy 1 x ∧ IsUnitaryGL x⁻¹ ∧ IsUnitaryGL (x * y)) ∧
  ∀ (g : GL (Fin n) 𝕜) C, HasEntriesBoundedBy C g → ∃ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (x : GL (Fin n) 𝕜), Uni y ∧ IsUnitaryGL x ∧ g = y * dg t * x ∧
    ∀ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ n * C
def SmoothNormPolynomialGrowth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (R : ℝ) (N : ℕ), ∃ (A : ℝ) (r : ℕ), ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M,
  (∃ B, PBk N f B) ∧ ∀ (B : ℝ) (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → PBk N f B → PBk N (fun x => f (x * g)) (A * C ^ r * B)
def SmoothNormTranslationLipschitz : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (R : ℝ) (N : ℕ), ∃ A δ : ℝ, 0 < δ ∧ ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B (y : GL (Fin n) 𝕜) (ε : ℝ),
  0 ≤ ε → ε ≤ δ → (∀ a b, ‖(y.val - 1) a b‖ ≤ ε) → PBk (N + 1) f B → PBk N (fun x => f (x * y) - f x) (A * ε * B)
def IwasawaModuliSmoothLog : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), ∃ τ : GL (Fin n) 𝕜 → Fin n → ℝ, (∀ g i, 0 < τ g i) ∧ (∀ i, Sm fun g => (Real.log (τ g i) : ℂ)) ∧
  ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜), Uni y → IsUnitaryGL o → ∀ i, τ (y * dg t * o) i = ‖(t i).val‖
def St_hs : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (F F' : ℂ → GL (Fin n) 𝕜 → ℂ) (a : ℂ → ℂ), HS F → HS F' → Differentiable ℂ a → HS (fun s => a s • F s + F' s) ∧
  (∀ X, HS fun s => li X (F s)) ∧ (∀ a b, HS fun s => dH a b (F s)) ∧ (∀ g : GL (Fin n) 𝕜, HS fun s x => F s (x * g)) ∧ ∀ u, Sm u → HS fun s => u * F s
def St_flat : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (v : Fin n → ℂ), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∃ F, HS F ∧ F 0 = f ∧ (∀ s, F s ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v))) ∧
  ∀ s (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜), Uni y → IsUnitaryGL o → F s (y * dg t * o) = f (y * dg t * o) * ∏ i, mp (t i).val (s * v i)
def ExponentListShiftRules : Prop := ∀ (n : ℕ) (L : List CharacterEntry) (z z' : Fin n → ℂ) (e e' : CharacterEntry), auxiliaryItem₄ (auxiliaryItem₄ L z) z' = auxiliaryItem₄ L (z + z') ∧
  (∀ i : Fin n, (auxiliaryItem₄ L z).getD i 0 = ((L.getD i 0).1, (L.getD i 0).2 + z i)) ∧ auxiliaryItem₄ (sh1 L n e) z = auxiliaryItem₄ L z ∧ (sh1 L n e).getD n 0 = L.getD n 0 + e ∧
  (∀ i < n, (sh1 L n e).getD i 0 = L.getD i 0) ∧ sh1 (sh1 L n e) n e' = sh1 L n (e + e') ∧
  ∀ (𝕜 : Type) [RCLike 𝕜] (L' : List CharacterEntry), (∀ i < n, L'.getD i 0 = L.getD i 0) → NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L' = NormalisedPrincipalSeries L

end GeneralLinearForms.JacquetFunctionals
