import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.JointIntegrability
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
section Defs
variable {G : Glob F k} (Q : QS G)

abbrev MixedParameterSpace (n r j : ℕ) : Type := (Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) ×
  (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) ×
    ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))))

def MixedParameterMeasure (n r j : ℕ) : Measure (MixedParameterSpace Q n r j) :=
  (Measure.pi fun _ => Q.splitQuotientMeasure).prod ((Measure.pi fun _ => Q.splitQuotientMeasure).prod
    (((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)).prod
      ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))))

def MixedIntegrand (n r j : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : MixedParameterSpace Q n r j) : ℂ :=
  Φ ((Q.splitBlockSectionMatrix n r j p.1 p.2.1 p.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) p.2.2.1.2 *
        upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U) * a₁))⁻¹ *
      Q.sX n r (Q.shiftedIndicatorMatrix n r j) * (Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) p.2.2.2.2 * upperLeftBlockEmbed n a₂)) *
    conj (Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j p.1 p.2.1 p.2.2.1.1 (fun _ => 0))) * Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 (fun _ => 0))

def firstColumn {n r j : ℕ} (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) : Fin r → Q.x.K := fun i =>
  if h : 0 < n - (j - 1) - 1 then z (i, ⟨0, h⟩) else 0

def lastRow {r j : ℕ} (X : Fin (j - r) × Fin r → Q.x.K) : Fin r → Q.x.K := fun c =>
  if h : 0 < j - r then X (⟨j - r - 1, by omega⟩, c) else 0

def extendByZeroColumn {a b : ℕ} (hab : a + 1 = b) (U : QL.Tri a → Q.x.K) : QL.Tri b → Q.x.K := fun p =>
  if h : p.1.2.val < a then U ⟨(⟨p.1.1.val, by have := p.2; simp only [Fin.lt_def] at this; omega⟩, ⟨p.1.2.val, h⟩),
    by have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩ else 0

abbrev mu2 (r : ℕ) : Measure ((Fin r → Q.x.K) × (Fin r → Q.x.K)) :=
  (Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)

def SR (n r j : ℕ) (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (U : QL.Tri (j + r - n + 1) → Q.x.K) (ζ₁ ζ₂ : Fin r → Q.x.K) : ℂ :=
  ∫ y, η (y.1 ᵥ* (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U) * a₁), y.2 ᵥ* a₂) *
    (Q.D.ψ (-(∑ i, y.1 i * ζ₁ i) + ∑ i, y.2 i * ζ₂ i) : ℂ) ∂mu2 Q r

def SL (n r j : ℕ) (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K) (ξ ζ₁ ζ₂ : Fin r → Q.x.K) : ℂ :=
  ∫ y : (Fin r → Q.x.K) × (Fin (n - j) → Q.x.K),
    η (y.1 ᵥ* (Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) * a₁),
      (fun c => y.1 c - ξ c - (if c.val + 1 = j + r - n then 2 * Q.dv else 0) +
        (if h : j + r - n ≤ c.val then 2 * Q.dv * y.2 ⟨c.val - (j + r - n), by omega⟩ else 0)) ᵥ* a₂) *
    (Q.D.ψ (-(∑ i, y.1 i * ζ₁ i) + ∑ i, (y.1 i - ξ i - (if i.val + 1 = j + r - n then 2 * Q.dv else 0) +
        (if h : j + r - n ≤ i.val then 2 * Q.dv * y.2 ⟨i.val - (j + r - n), by omega⟩ else 0)) * ζ₂ i) : ℂ)
    ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))

end Defs

def RedCSt : Prop := SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) → ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → 0 < r → r < j → j < n → n < j + r →
  IsCompactMeasureNormalized Q.D → ∃ e : ℤ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ), Q.Test ω Φ →
  ∀ η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g₁ g₂ : Q.x.G r,
  ∀ h : j - 1 + r - n + 1 + 1 = j + r - n + 1,
    (∫ U : QL.Tri (j + r - n + 1) → Q.x.K, (∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val U q *
        SR Q n r j η g₁.val g₂.val U (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j) * conj (Q.splitUnipotentCharacter U)
      ∂Measure.pi fun _ => Q.splitQuotientMeasure) =
    ((‖(2 : Q.x.K) * Q.dv‖ ^ ((e : ℝ) - (j + r - n : ℕ) / 2) : ℝ) : ℂ) *
    ∫ U : QL.Tri (j - 1 + r - n + 1) → Q.x.K, (∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U) q *
        SL Q n r j η g₁.val g₂.val U (lastRow Q q.1) (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j) * conj (Q.splitUnipotentCharacter U)
      ∂Measure.pi fun _ => Q.splitQuotientMeasure


def XRedC : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], RedCSt (F := F) (k := k)
def SplitStepPosOfChangeOfVariables : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], RedCSt (F := F) (k := k) → SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) →
  SplitFactoredStepPos (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
