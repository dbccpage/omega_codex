import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerUniqueness
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}
def lastColumnRestriction (F : GL (Fin (m + 1)) 𝕜 → ℂ) (x : Fin m → 𝕜) (h : GL (Fin m) 𝕜) : ℂ := F (dlo h * (sg (m + 1))⁻¹ * uc x) * mp h.val.det (1 / 2)
def lowerLeftBlock₆ (g : GL (Fin (m + 1)) 𝕜) : GL (Fin m) 𝕜 := gm fun a b => g.val a.succ b.castSucc
def cxp (g : GL (Fin (m + 1)) 𝕜) : Fin m → 𝕜 := (lowerLeftBlock₆ g)⁻¹.val.mulVec fun a => g.val a.succ (Fin.last m)
def cap (g : GL (Fin (m + 1)) 𝕜) : 𝕜 := g.val 0 (Fin.last m) - ∑ b, g.val 0 b.castSucc * cxp g b
def InLastColumnCell (g : GL (Fin (m + 1)) 𝕜) : Prop := IsUnit (of fun a b : Fin m => g.val a.succ b.castSucc)
def LastColumnCellFunction (x₁ : CharacterEntry) (φ : GL (Fin m) 𝕜 → ℂ) (ρ : (Fin m → 𝕜) → ℂ) (g : GL (Fin (m + 1)) 𝕜) : ℂ := if h : InLastColumnCell g ∧ cap g ≠ 0 then
  ch x₁ (Units.mk0 _ h.2) * mp (cap g) ((m : ℂ) / 2) * φ (lowerLeftBlock₆ g) * mp (lowerLeftBlock₆ g).val.det (-1 / 2) * ρ (cxp g) else 0
def IsSupportedInCellOver (S : Set (Fin m → 𝕜)) (F : GL (Fin (m + 1)) 𝕜 → ℂ) : Prop := ∀ g, F g ≠ 0 → InLastColumnCell g ∧ cxp g ∈ S

def HaarMeasureImageUnderLinearMap : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (m : ℕ), μ.IsAddHaarMeasure → ∀ g : GL (Fin m) 𝕜,
  (Measure.pi fun _ : Fin m => μ).map g.val.mulVec = ENNReal.ofReal (md g.val.det)⁻¹ • Measure.pi fun _ : Fin m => μ
def LastColumnRestrictionBounds : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (x₁ : CharacterEntry) (X : List CharacterEntry), (∀ F ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := m + 1) (x₁ :: X), ∀ x, lastColumnRestriction F x ∈ NormalisedPrincipalSeries X) ∧
  (∀ (F : ℂ → GL (Fin (m + 1)) 𝕜 → ℂ) x, HS F → HS fun s => lastColumnRestriction (F s) x) ∧ ∀ (R ϱ : ℝ) (N : ℕ), ∃ C : ℝ, ∀ M, IsNearExponentList (m + 1) (x₁ :: X) R M → ∀ F ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := m + 1) M, ∀ B,
    PBk (N + 1) F B → ∀ x, ‖x‖ ≤ ϱ → PBk N (lastColumnRestriction F x) (C * B) ∧ ∀ x', ‖x'‖ ≤ ϱ → PBk N (lastColumnRestriction F x - lastColumnRestriction F x') (C * B * ‖x - x'‖)
def St_Ndp : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (m : ℕ), μ.IsAddHaarMeasure →
  ∃ e : ({p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} → 𝕜) ≃ᵐ (Fin m → 𝕜) × ({p : Fin m × Fin m // p.1 < p.2} → 𝕜),
    MeasurePreserving e (Measure.pi fun _ => μ) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) ∧
    ∀ y, wl (m + 1) * nN y = dlo (wl m * nN (e y).2) * (sg (m + 1))⁻¹ * uc (e y).1 ∧ sup 0 (nN y) = sup 0 (nN (e y).2) + sup 0 (uc (e y).1)
def St_tr1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (m : ℕ) (c : 𝕜), IsSelfDualMeasure μ → c ≠ 0 → IsLam (n := m) μ c (lam μ c) → IsLam (n := m + 1) μ c (lam μ c) → ∀ (x₁ : CharacterEntry) (X : List CharacterEntry) (S : Set (Fin m → 𝕜)), X.length = m → IsCompact S →
  ∀ F ∈ NormalisedPrincipalSeries (n := m + 1) (x₁ :: X), IsSupportedInCellOver S F → lam μ c (x₁ :: X) F = ∫ x, lam μ c X (lastColumnRestriction F x) * ek (-(c * sup 0 (uc x))) ∂Measure.pi fun _ => μ
def LastColumnCellSection : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (x₁ : CharacterEntry) (X : List CharacterEntry), ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := m) X, ∀ ρ : (Fin m → 𝕜) → ℂ, IsSmoothCompactlySupported ρ →
  LastColumnCellFunction x₁ φ ρ ∈ NormalisedPrincipalSeries (n := m + 1) (x₁ :: X) ∧ IsSupportedInCellOver (tsupport ρ) (LastColumnCellFunction x₁ φ ρ) ∧ ∀ (a : 𝕜ˣ) (h : GL (Fin m) 𝕜) (x : Fin m → 𝕜) (q : GL (Fin (m + 1)) 𝕜),
    (∀ i j, q.val i.succ j.succ = h.val i j) → (∀ i : Fin m, q.val i.succ 0 = 0) → q.val 0 0 = a.val → InLastColumnCell (q * (sg (m + 1))⁻¹ * uc x) ∧ lowerLeftBlock₆ (q * (sg (m + 1))⁻¹ * uc x) = h ∧
      cxp (q * (sg (m + 1))⁻¹ * uc x) = x ∧ cap (q * (sg (m + 1))⁻¹ * uc x) = a.val
def CellStableUnderSmallTranslation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (S₀ : Set (Fin m → 𝕜)), IsCompact S₀ → ∃ (U : Set (GL (Fin (m + 1)) 𝕜)) (S : Set (Fin m → 𝕜)), IsOpen U ∧ 1 ∈ U ∧ IsCompact S ∧
  (∀ x ∈ S, ∀ η ∈ U, InLastColumnCell ((sg (m + 1))⁻¹ * uc x * η) ∧ cap ((sg (m + 1))⁻¹ * uc x * η) ≠ 0) ∧
  (∀ x ∉ S, ∀ η ∈ U, ¬ (InLastColumnCell ((sg (m + 1))⁻¹ * uc x * η) ∧ cxp ((sg (m + 1))⁻¹ * uc x * η) ∈ S₀)) ∧
  ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => (lowerLeftBlock₆ ((sg (m + 1))⁻¹ * uc p.1 * p.2), cxp ((sg (m + 1))⁻¹ * uc p.1 * p.2), cap ((sg (m + 1))⁻¹ * uc p.1 * p.2))) (S ×ˢ U)

end GeneralLinearForms.JacquetFunctionals
