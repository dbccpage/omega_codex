import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

open GeneralLinearForms.ArchimedeanWhittaker
def HaarMeasureAndTestFunctionsExist : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), (∃ ν : Measure (GL (Fin n) 𝕜), IsBiInvariantHaarMeasure ν) ∧ ∀ ν : Measure (GL (Fin n) 𝕜), IsBiInvariantHaarMeasure ν → ∀ U ∈ 𝓝 (1 : GL (Fin n) 𝕜), ∃ α : GL (Fin n) 𝕜 → ℝ,
  IsTestFunction₂ (fun x => (α x : ℂ)) ∧ (∀ x, 0 ≤ α x ∧ α x⁻¹ = α x) ∧ tsupport α ⊆ U ∧ ∫ x, α x ∂ν = 1
def St_der : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) α, IsBiInvariantHaarMeasure ν → IsTestFunction₂ α → (∀ w, Continuous w → SmoothAt (MonoidHom.id _) (cj ν (MonoidHom.id _) α w)) ∧
  ∀ (L : List (Fin n × Fin n)) Ω, IsCompact Ω → ∃ (C : ℝ) (Ω' : Set (GL (Fin n) 𝕜)), IsCompact Ω' ∧ ∀ w g B, Continuous w → (∀ o ∈ Ω', ‖w (g * o)‖ ≤ B) → ∀ x ∈ Ω,
    ‖AdaptedFunctions.wd L (fun y => cj ν (MonoidHom.id _) α w (y * x)) g‖ ≤ C * B
def WeakInfinitesimalCharacterTranslates : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (l : Multiset ℂ), IsBiInvariantHaarMeasure ν →
  (InfAt j φ l → WkI ν j l φ) ∧ (WkI ν j l φ → (∀ x y, (∀ h, y * j h = j h * y) → WkI ν j l fun g => φ (g * (j x * y))) ∧ ((∀ g, Continuous fun x => φ (g * j x)) →
    (∀ α, IsContinuousCompactSupport₅ α → WkI ν j l (cj ν j α φ)) ∧ (∀ α, IsTestFunction₂ α → InfAt j (cj ν j α φ) l) ∧ (∀ l', φ ≠ 0 → WkI ν j l' φ → l' = l) ∧ DeterminantOperators.WAt j φ l))
def TestFunctionConvolutionTransfer : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) α (u : List ℂ), IsBiInvariantHaarMeasure ν → IsTestFunction₂ α → ∃ α', IsTestFunction₂ α' ∧ IsKernelPair₂ ν u α α' ∧
  (∀ f, SmoothAt (MonoidHom.id _) f → cj ν (MonoidHom.id _) α' f = cj ν (MonoidHom.id _) α (caps u f)) ∧ ∀ w, Continuous w → caps u (cj ν (MonoidHom.id _) α w) = cj ν (MonoidHom.id _) α' w
def CapelliOperatorSmoothEquivariant : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (u : List ℂ) (f : GL (Fin n) 𝕜 → ℂ), SmoothAt (MonoidHom.id _) f → Continuous f ∧ SmoothAt (MonoidHom.id _) (caps u f) ∧ (TyN ek f → TyN ek (caps u f)) ∧
  ∀ x y, caps u (fun z => f (z * y)) x = caps u f (x * y) ∧ caps u (fun z => f (y * z)) x = caps u f (y * x)
def St_res : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (l : List ℂ) (κ : Fin m), ∃ (s : Finset ((Fin (m + 1) × Fin (m + 1)) × List (Fin (m + 1) × Fin (m + 1)))) (c : _ → ℂ), (∀ p ∈ s, p.1.1.val ≤ κ.val ∧ κ.val < p.1.2.val) ∧
  ∀ w : GL (Fin (m + 1)) 𝕜 → ℂ, InfAt (MonoidHom.id _) w l → ∀ h, caps (l.map fun z => -z - 1 / 2) (fun x => w (up m.le_succ x)) h = ∑ p ∈ s, c p * AdaptedFunctions.wd (p.1 :: p.2) w (up m.le_succ h)
def St_gain : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (ν : Measure (GL (Fin (m + 1)) 𝕜)) α (l : List ℂ) (N : ℕ) Ω, IsBiInvariantHaarMeasure ν → IsTestFunction₂ α → IsCompact Ω → ∃ (C : ℝ) (Ω' : Set (GL (Fin (m + 1)) 𝕜)), IsCompact Ω' ∧
  ∀ w, IsWeakWhittakerFunction ν l w → ∀ x ∈ Ω, ∀ f : GL (Fin m) 𝕜 → ℂ, (f = fun h => cj ν (MonoidHom.id _) α w (up m.le_succ h * x)) → SmoothAt (MonoidHom.id _) f ∧ TyN ek f ∧ ∀ t o B, IsUnitaryGL o → (∀ o' ∈ Ω', ‖w (up m.le_succ (dg t) * o')‖ ≤ B) →
    ∀ i κ : Fin m, ‖f (dg t * o)‖ * (1 + ‖(rt t i).val‖) ^ N ≤ C * B ∧ ‖caps (l.map fun z => -z - 1 / 2) f (dg t * o)‖ * (1 + ‖(rt t i).val‖) ^ N ≤ C * B * min 1 ‖(rt t κ).val‖
def LaplaceTransformODEBound : Prop := ∀ (a' a ε : ℝ) (ω : ℝ → ℝ) (r : Multiset ℂ) (d d' : ℝ → ℂ), 0 < ε → a' ≤ a → IsModerateWeight a' a ω → (∀ z ∈ r, z.re ≤ a' - ε ∨ a + ε ≤ z.re) → IsContinuousCompactSupport₅ d → IsContinuousCompactSupport₅ d' →
  (∀ s : ℂ, ∫ x, d' x * exp (s * x) = (r.map (· - s)).prod * ∫ x, d x * exp (s * x)) →
  ∫⁻ x, ‖d x‖ₑ ^ 2 * ENNReal.ofReal (ω x) ^ 2 ≤ ENNReal.ofReal (ε⁻¹ ^ (2 * r.card)) * ∫⁻ x, ‖d' x‖ₑ ^ 2 * ENNReal.ofReal (ω x) ^ 2
def St_low : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (ν lam : Measure (GL (Fin m) 𝕜)), IsBiInvariantHaarMeasure ν → UnipotentQuotientMeasureProperties lam → WeightedNormOperatorComparison ν lam → Low lam
def St_step : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (ν : Measure (GL (Fin (m + 1)) 𝕜)) (lam : Measure (GL (Fin m) 𝕜)) (l : Multiset ℂ) α₁ α₂ (Y : Type) (W : Y → GL (Fin (m + 1)) 𝕜 → ℂ) (σ σ' : ℝ), 0 < m → IsBiInvariantHaarMeasure ν → UnipotentQuotientMeasureProperties lam → Low lam →
  (∀ z ∈ l, HasHalfIntegerRealPart z) → IsTestFunction₂ α₁ → IsContinuousCompactSupport₅ α₂ → σ < 1 / 2 → 0 < σ' → σ' < 1 / 2 → σ - 1 / (4 * m ^ 2) ≤ σ' → (∀ y, IsWeakWhittakerFunction ν l (W y)) → UniformTorusBound (dd 𝕜) σ W →
  UniformTorusBound (dd 𝕜) σ' fun y => cj ν (MonoidHom.id _) α₂ (cj ν (MonoidHom.id _) α₁ (W y))
def ConvolutionImprovesBounds : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (ν : Measure (GL (Fin (m + 1)) 𝕜)) (l : Multiset ℂ), IsBiInvariantHaarMeasure ν → (∀ z ∈ l, HasHalfIntegerRealPart z) → (0 < m → ∃ lam : Measure (GL (Fin m) 𝕜), UnipotentQuotientMeasureProperties lam ∧ Low lam) → ∃ r, SmoothingImprovesBound ν l r

end GeneralLinearForms.ArchimedeanBounds
