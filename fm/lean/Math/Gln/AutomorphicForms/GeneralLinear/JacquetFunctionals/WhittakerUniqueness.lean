import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerGrowth
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Statement

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def cx (g : GL (Fin (n + 1)) 𝕜) : Fin n → 𝕜 := fun j => g.val (Fin.last n) j.succ / g.val (Fin.last n) 0
def chh (g : GL (Fin (n + 1)) 𝕜) : GL (Fin n) 𝕜 := gm fun a b => (g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹).val a.castSucc b.castSucc
def TT (L : List CharacterEntry) (φ : GL (Fin n) 𝕜 → ℂ) (β : (Fin n → 𝕜) → ℂ) (g : GL (Fin (n + 1)) 𝕜) : ℂ := if h : g.val (Fin.last n) 0 = 0 then 0 else
  ch (L.getD n 0) (Units.mk0 _ h) * mp (g.val (Fin.last n) 0) (-(n : ℂ) / 2) * φ (chh g) * mp (chh g).val.det (1 / 2) * β (cx g)
def IsSmoothCompactlySupported {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (β : E → ℂ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β ∧ HasCompactSupport β

def St_cell : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry), ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ β : (Fin n → 𝕜) → ℂ, IsSmoothCompactlySupported β → TT L φ β ∈ NormalisedPrincipalSeries (n := n + 1) L ∧ (∀ x, res (TT L φ β) x = β x • φ) ∧
  (∀ X g, vv 0 g = 0 → li X (TT L φ β) g = 0) ∧ ∀ y, (fun g => TT L φ β (g * ur y)) = TT L φ fun x => β (x + y)
def CellSectionExtensionality : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry), ∀ F ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) L, ∀ F' ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) L, (∀ g, vv 0 g = 0 → F g = 0 ∧ F' g = 0) → (∀ x, res F x = res F' x) → F = F'
def CellSectionNormBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (R : ℝ) (N : ℕ) (β : (Fin n → 𝕜) → ℂ), IsSmoothCompactlySupported β → ∃ C : ℝ, ∀ M, IsNearExponentList (n + 1) L R M → ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B, PBk N φ B →
  PBk N (TT M φ β) (C * B)
def CellSectionDerivative : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry), ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ β : (Fin n → 𝕜) → ℂ, IsSmoothCompactlySupported β → ∀ (a b : Fin n) (z : 𝕜), a < b →
  li (single a.succ b.succ z) (TT L φ β) = TT L (li (single a b z) φ) β + TT L φ fun x => deriv (fun t : ℝ => β (x + t • (Pi.single b (x a * z) : Fin n → 𝕜))) 0
def DifferentiationUnderIntegralFamily : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] (ν : Measure Y) (M : List CharacterEntry) (N : ℕ)
  (Φ : Y → GL (Fin n) 𝕜 → ℂ) (b : Y → ℝ), (∀ y, Φ y ∈ NormalisedPrincipalSeries M) → Integrable b ν → (∀ y, PBk N (Φ y) (b y)) →
  (∀ y₀ (ε : ℝ), 0 < ε → ∀ᶠ y in 𝓝 y₀, PBk N (Φ y - Φ y₀) ε) → ∀ w : List (Fin n × Fin n × Bool), w.length ≤ N → ∀ g,
    Integrable (fun y => wordDerivative w (Φ y) g) ν ∧ wordDerivative w (fun g => ∫ y, Φ y g ∂ν) g = ∫ y, wordDerivative w (Φ y) g ∂ν
def FunctionalCommutesWithIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] (ν : Measure Y) (M : List CharacterEntry) (N : ℕ)
  (C : ℝ) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (Φ : Y → GL (Fin n) 𝕜 → ℂ) (b : Y → ℝ), (∀ f ∈ NormalisedPrincipalSeries M, ∀ B, PBk N f B → ‖l f‖ ≤ C * B) → (∀ y, Φ y ∈ NormalisedPrincipalSeries M) → Integrable b ν → (∀ y, PBk N (Φ y) (b y)) →
  (∀ y₀ (ε : ℝ), 0 < ε → ∀ᶠ y in 𝓝 y₀, PBk N (Φ y - Φ y₀) ε) → ∀ H ∈ NormalisedPrincipalSeries M, (∀ g, H g = ∫ y, Φ y g ∂ν) → Integrable (fun y => l (Φ y)) ν ∧ l H = ∫ y, l (Φ y) ∂ν
def St_u1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (c : 𝕜) (ι : Type) [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) (L : List CharacterEntry) (l : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsExponentLoweringOperator (c0 c) w k p 𝕜 → Ctk (NormalisedPrincipalSeries L) l → IsWhittakerFunctionalOn c (NormalisedPrincipalSeries L) l →
  ∀ (A : ℕ), ∀ f ∈ NormalisedPrincipalSeries L, l f = l fun g => vv 0 g ^ A * LoweringIterate w k p L A f g
def St_u3 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (L : List CharacterEntry) (l : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (b : (Fin n → 𝕜) → ℂ), IsSelfDualMeasure μ → Ctk (NormalisedPrincipalSeries L) l → IsWhittakerFunctionalOn c (NormalisedPrincipalSeries L) l → IsSmoothCompactlySupported b → ∫ x, b x ∂(Measure.pi fun _ => μ) = 1 →
  ∃ (N : ℕ) (K : ℝ), ∀ F ∈ NormalisedPrincipalSeries L, (∀ g, vv 0 g = 0 → F g = 0) → (∃ C, ∀ y, PBk N (res F y) (C * nx y ^ (-K))) →
    l F = ∫ y, l (TT L (res F y) fun x => b (-x) * ek (c * sup 0 (ur x))) * ek (-(c * sup 0 (ur y))) ∂Measure.pi fun _ => μ
def St_u4 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (L : List CharacterEntry) (l : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (b : (Fin n → 𝕜) → ℂ), IsSelfDualMeasure μ → Ctk (NormalisedPrincipalSeries L) l → IsWhittakerFunctionalOn c (NormalisedPrincipalSeries L) l → IsSmoothCompactlySupported b → ∫ x, b x ∂(Measure.pi fun _ => μ) = 1 →
  ∃ l₀ : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ, (∀ φ, l₀ φ = l (TT L φ fun x => b (-x) * ek (c * sup 0 (ur x)))) ∧ Ctk (NormalisedPrincipalSeries L) l₀ ∧ IsWhittakerFunctionalOn c (NormalisedPrincipalSeries L) l₀
def JacquetFunctionalUniqueness₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (l l' : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), IsSelfDualMeasure μ → IsLam μ c l → IsLam μ c l' → ∀ L, ∀ f ∈ NormalisedPrincipalSeries L, l L f = l' L f
def JacquetFunctionalRankRecursion : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (ι : Type) [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ), IsSelfDualMeasure μ → c ≠ 0 → IsExponentLoweringOperator (c0 c) w k p 𝕜 → IsLam (n := n) μ c (lam μ c) → IsLam (n := n + 1) μ c (lam μ c) →
  IsJacquetFunctionalExtension μ c (lam μ c) w k p (lam μ c)
def Unq (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) : Prop := ∀ (L : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ), Ctk (NormalisedPrincipalSeries L) l → IsWhittakerFunctionalOn c (NormalisedPrincipalSeries L) l →
  ∃ a : ℂ, ∀ f ∈ NormalisedPrincipalSeries L, l f = a * lam μ c L f
def St_u5 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜), IsSelfDualMeasure μ → c ≠ 0 → Unq 𝕜 μ n c → Unq 𝕜 μ (n + 1) c

end GeneralLinearForms.JacquetFunctionals
