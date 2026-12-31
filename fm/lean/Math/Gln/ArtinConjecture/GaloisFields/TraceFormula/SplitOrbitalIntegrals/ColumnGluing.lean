import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.MixedParameters
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
section Defs
variable {G : Glob F k} (Q : QS G)

def extendByColumn {a b : ℕ} (hab : a + 1 = b) (U : QL.Tri a → Q.x.K) (c : Fin a → Q.x.K) : QL.Tri b → Q.x.K := fun p =>
  if h : p.1.2.val < a then U ⟨(⟨p.1.1.val, by have := p.2; simp only [Fin.lt_def] at this; omega⟩, ⟨p.1.2.val, h⟩),
    by have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩
  else c ⟨p.1.1.val, by have := p.2; have := p.1.2.2; simp only [Fin.lt_def] at *; omega⟩

def cHat {a : ℕ} (r : ℕ) (c : Fin a → Q.x.K) : Fin r → Q.x.K := fun i =>
  if h : i.val < a then c ⟨i.val, h⟩ / (2 * Q.dv) else 0

def cMat {a : ℕ} (r : ℕ) (c : Fin a → Q.x.K) : Matrix (Fin r) (Fin r) Q.x.K := of fun i m =>
  if i = m then 1 else if h : i.val < a ∧ m.val = a then c ⟨i.val, h.1⟩ else 0

def ColumnMoveWeight (n r j : ℕ) (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ)
    (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K) (ξ ζ₁ ζ₂ : Fin r → Q.x.K)
    (c : Fin (j - 1 + r - n + 1) → Q.x.K) : ℂ :=
  SR Q n r j η a₁ a₂ (extendByColumn Q h U c) (cMat Q r c *ᵥ (ζ₁ - cHat Q r c)) (ζ₂ - cHat Q r c) *
    (Q.D.ψ (-(∑ i, ξ i * cHat Q r c i)) : ℂ) *
    conj (if hc : 0 < j - 1 + r - n + 1 then (Q.D.ψ (c ⟨j - 1 + r - n, by omega⟩) : ℂ) else 1)
end Defs

def ColMoveSt : Prop := ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → 0 < r → r < j → j < n → n < j + r →
  ∀ (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
  (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K) (c : Fin (j - 1 + r - n + 1) → Q.x.K)
  (f : (Fin r → Q.x.K) → (Fin r → Q.x.K) → ℂ),
    ∫ q, MixedIntegrand Q n r j Φ a₁ a₂ (extendByColumn Q h U c) q * f (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j =
      ∫ q, MixedIntegrand Q n r j Φ a₁ a₂ (extendByZeroColumn Q h U) q * (Q.D.ψ (-(∑ i, lastRow Q q.1 i * cHat Q r c i)) : ℂ) *
        f (cMat Q r c *ᵥ (firstColumn Q q.2.2.1.2 - cHat Q r c)) (firstColumn Q q.2.2.2.2 - cHat Q r c) ∂MixedParameterMeasure Q n r j

def FourSt : Prop := ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → 0 < r → r < j → j < n → n < j + r →
  IsCompactMeasureNormalized Q.D → ∃ e : ℤ, ∀ η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η →
  ∀ g₁ g₂ : Q.x.G r, ∀ (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K)
  (ξ ζ₁ ζ₂ : Fin r → Q.x.K),
    (∫ c, ColumnMoveWeight Q n r j h η g₁.val g₂.val U ξ ζ₁ ζ₂ c ∂Measure.pi fun _ => Q.splitQuotientMeasure) =
      ((‖(2 : Q.x.K) * Q.dv‖ ^ ((e : ℝ) - (j + r - n : ℕ) / 2) : ℝ) : ℂ) * SL Q n r j η g₁.val g₂.val U ξ ζ₁ ζ₂

def MixIntSt : Prop := SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) → ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ),
  2 * r < n → 0 < r → r < j → j < n → n < j + r → IsCompactMeasureNormalized Q.D → ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ),
  Q.Test ω Φ → ∀ η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g₁ g₂ : Q.x.G r,
  ∀ h : j - 1 + r - n + 1 + 1 = j + r - n + 1,
    Integrable (fun U : QL.Tri (j + r - n + 1) → Q.x.K => (∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val U q *
        SR Q n r j η g₁.val g₂.val U (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j) * conj (Q.splitUnipotentCharacter U))
      (Measure.pi fun _ => Q.splitQuotientMeasure) ∧
    ∀ U : QL.Tri (j - 1 + r - n + 1) → Q.x.K,
      Integrable (fun x : MixedParameterSpace Q n r j × (Fin (j - 1 + r - n + 1) → Q.x.K) => MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U) x.1 *
        ColumnMoveWeight Q n r j h η g₁.val g₂.val U (lastRow Q x.1.1) (firstColumn Q x.1.2.2.1.2) (firstColumn Q x.1.2.2.2.2) x.2)
        ((MixedParameterMeasure Q n r j).prod (Measure.pi fun _ => Q.splitQuotientMeasure))

def XColMove : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], ColMoveSt (F := F) (k := k)
def XFour : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], FourSt (F := F) (k := k)
def XMixInt : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], MixIntSt (F := F) (k := k)
def XRedC2 : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  ColMoveSt (F := F) (k := k) → FourSt (F := F) (k := k) → MixIntSt (F := F) (k := k) → RedCSt (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
