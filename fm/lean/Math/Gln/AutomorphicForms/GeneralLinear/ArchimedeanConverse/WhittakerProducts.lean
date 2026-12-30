import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.OrthogonalVanishing
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ReducedGammaFactors
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

structure IsSphericalWhittakerOff (c : ℤ) (S : Finset (Pl k)) (a : Sys k) (sh : G k n → ℂ) : Prop where
  dep : ∀ g h, (∀ v ∉ S, gv v g = gv v h) → sh g = sh h
  typ : ∀ y g, Uni y → glInfiniteComponent y = 1 → (∀ v ∈ S, gv v y = 1) → sh (y * g) = psi (algebraMap k _ (c : k) * sup 0 y) * sh g
  sat : ∀ u ∉ S, Sat u sh (a u) ∧ ∀ z ∈ a u, (q u ^ 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q u ^ 2
  one : sh 1 = 1
  cont : Continuous sh
def WhittakerProduct₂ [IsTotallyReal k] (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (sh : G k n → ℂ) (g : G k n) : ℂ := (∏ τ, w τ (gr τ g)) * sh g
def IsWhittakerModerateUnderCentre (c : ℝ) (w : GL (Fin n) ℝ → ℂ) : Prop := IsWhittakerTypeWithGauges c w ∧ ∃ e : ℕ, ∀ (z : ℝˣ) g, ‖w (blockScalarDiagonal n z * g)‖ ≤ (‖z.val‖ + ‖z.val‖⁻¹) ^ e * ‖w g‖
def IsFiniteExponentialSum (z : ℂ → ℂ) : Prop := ∃ (N : ℕ) (c : Fin N → ℂ) (d : Fin N → ℝ), ∀ s, z s = ∑ j, c j * exp (d j * s)
def dl {R : Type} [CommRing R] {α : Type} (w : GL (Fin n) R → α) : GL (Fin n) R → α := fun g => w (wl n * transposeInverse₃ g)

def SphericalWhittakerFactorisation : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (S : Finset (Pl k)) a (sh : G k n → ℂ), IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff 1 S a sh → ∃ b : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k) → ℂ,
  (∀ v ∉ S, GodementJacquet.Sph v (a v) (b v) ∧ b v 1 = 1) ∧ ∀ g, sh g = ∏ᶠ v : {v // v ∉ S}, b v (gv v.1 g)
def WhittakerProductGauge : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (n : ℕ) (S : Finset (Pl k)) a (sh : G k n → ℂ) w, IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff 1 S a sh → (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) → IsDominatedByGauge S (WhittakerProduct₂ w sh) ∧ Fam S 1 (WhittakerProduct₂ w sh) ∧
  ∃ e : ℕ, ∀ (z : (EE k)ˣ) g, ‖WhittakerProduct₂ w sh (jE (blockScalarDiagonal n z) * g)‖ ≤ (‖z.val‖ + ‖z.inv‖) ^ e * ‖WhittakerProduct₂ w sh g‖
def WhittakerRestrictionGauge₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (m : ℕ) (S : Finset (Pl k)) a (sh : G k (m + 1) → ℂ) w a₁ b₁, IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff 1 S a sh → (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) → IsWhittakerTypeWeight S 1 a₁ → IsWhittakerTypeWeight S (-1) b₁ →
  IsGaugeDominated (rs (WhittakerProduct₂ w sh) a₁) ∧ IsUnipotentEquivariant₃ 1 (rs (WhittakerProduct₂ w sh) a₁) ∧ IsGaugeDominated (rs (du (WhittakerProduct₂ w sh)) b₁) ∧ IsUnipotentEquivariant₃ (-1) (rs (du (WhittakerProduct₂ w sh)) b₁)
def DualLocalIntegralEqIntegralOfDuals : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (r : ℕ) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (W : GL (Fin (r + 1)) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ),
  zd μ ν W W' (1 - s) = ze μ ν r.le_succ (dl W) (dl W') s ∧ (INi μ ν (archDualZetaIntegrand μ W W' (1 - s)) ↔ INi μ ν (archZetaIntegrand r.le_succ (dl W) (dl W') s))
def FiniteOrderInStripsOfMulExpType : Prop := ∀ D E : ℂ → ℂ, Differentiable ℂ D → Differentiable ℂ E → (∃ z, D z ≠ 0) → (∃ C : ℝ, ∀ s, ‖D s‖ ≤ C * Real.exp (C * ‖s‖)) → IsEntireFiniteOrderInStrips (fun s => E s * D s) → IsEntireFiniteOrderInStrips E

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]
def IsFormWithFactoredWhittaker (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : Sys k) (κ' : G k f.n → ℂ) (v : G k f.n → ℂ) (W' : (k →+* ℂ) → GL (Fin f.n) ℝ → ℂ) : Prop :=
  InCuspidalClass f v ∧ Lev Set.univ M v ∧ (∀ u ∉ S, Sat u v (b u)) ∧ WhittakerFactorsAtInfinity A (-1) v κ' W' ∧ ∀ τ, IsWhittakerTypeWithGauges (-1) (W' τ)
structure ZetaIntegralFiniteParts₃ (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (ν : Measure (GL (Fin m) ℝ)) (h0 : 0 < m) (φ : G k m → ℂ) (hφ : IsCuspForm φ) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : Sys k) (κ' : G k m → ℂ) (sh : G k (m + 1) → ℂ) (a₁ b₁ : G k m → ℂ)
    (ZA ZB : ℂ → ℂ) : Prop where
  ct : ∃ σ : ℝ, ContinuousOn ZA {s | σ < s.re} ∧ ContinuousOn ZB {s | σ < s.re}
  r : ∀ v W' w, IsFormWithFactoredWhittaker A ⟨m, h0, φ, hφ⟩ S M b κ' v W' → (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → (∀ τ, INi volume ν (archZetaIntegrand m.le_succ (w τ) (W' τ) s)) ∧
    zt (-1) (rs (WhittakerProduct₂ w sh) a₁) v (s - 1 / 2) = ZA s * ∏ τ, ze volume ν m.le_succ (w τ) (W' τ) s
  l : ∀ v W' w, IsFormWithFactoredWhittaker A ⟨m, h0, φ, hφ⟩ S M b κ' v W' → (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → (∀ τ, INi volume ν (archDualZetaIntegrand volume (w τ) (W' τ) (1 - s))) ∧
    zt 1 (rs (du (WhittakerProduct₂ w sh)) b₁) (v ∘ transposeInverse₃) (s - 1 / 2) = ZB s * ∏ τ, zd volume ν (w τ) (W' τ) (1 - s)
end

end GeneralLinearForms.ArchimedeanConverse
