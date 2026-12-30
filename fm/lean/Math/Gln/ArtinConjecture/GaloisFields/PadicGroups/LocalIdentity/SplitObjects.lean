import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSlices
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

structure QS (G : Glob F k) where
  v : RamanujanSelberg.Pl F
  w : RamanujanSelberg.Pl k
  e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)
  hover : e.Over
  deg1 : e.deg = 1
  D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)
  Dy : LocalCorrespondence.Ms (LocalCorrespondence.lf v)
  psiF : ∀ a, Dy.ψ a = D.ψ (2 * algebraMap k (LocalCorrespondence.lf w).K G.δ * e.f a)
  Dm : LocalCorrespondence.Ms (LocalCorrespondence.lf w)
  hDm : Dm.ψ = D.ψ⁻¹ ∧ Dm.dx = D.dx
  DF : LocalCorrespondence.Ms (LocalCorrespondence.lf w)
  hDF : ∀ a, DF.ψ a = D.ψ (2 * algebraMap k (LocalCorrespondence.lf w).K G.δ * a)

def kirD {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (W W₁ : x.G (m + 1) → ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ D fun h : x.G m => LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev W₁ (QL.d1 h.val))

namespace QS
variable {G : Glob F k} (Q : QS G) {n m : ℕ}
abbrev x : LocalCorrespondence.LF := LocalCorrespondence.lf Q.w
abbrev y : LocalCorrespondence.LF := LocalCorrespondence.lf Q.v
def dv : Q.x.K := algebraMap k Q.x.K G.δ
def uT (b : QL.Tri n → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if i = j then 1 else if h : i < j then b ⟨(i, j), h⟩ else 0
def splitUnipotentCharacter (b : QL.Tri n → Q.x.K) : ℂ :=
  (Q.D.ψ (∑ p : QL.Tri n, if p.1.1.val + 1 = p.1.2.val then b p else 0) : ℂ)
def splitQuotientMeasure : Measure Q.x.K := ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) • Q.D.dx
def SplitWhittakerOfTestFunction (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (g₁ g₂ : Q.x.G n) : ℂ :=
  ∫ b : QL.Tri n → Q.x.K, Φ ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) * conj (Q.splitUnipotentCharacter b) ∂Measure.pi fun _ => Q.splitQuotientMeasure
def up (h : Q.y.G m) : Q.x.G m := Matrix.GeneralLinearGroup.map Q.e.f h
def per (W₁ W₂ : Q.x.G (m + 1) → ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.Dy fun h : Q.y.G m => LocalCorrespondence.ev W₁ (QL.d1 (Q.up h).val) * LocalCorrespondence.ev W₂ (QL.d1 (Q.up h).val)
def SplitTestFunctionOfWhittaker (W₁ W₂ : Q.x.G (m + 1) → ℂ) (s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) : ℂ :=
  Q.per W₁ (fun a => LocalCorrespondence.ev W₂ (a.val * s))
def Dist (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) : Prop := ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, ∀ h : Q.y.G (m + 1),
  Q.per (fun a => W₁ (a * Q.up h)) (fun a => W₂ (a * Q.up h)) = Q.per W₁ W₂
def Test (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Prop :=
  (∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K), ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det →
    Φ (g₁⁻¹ * s * g₂) = Φ s) ∧
  (∃ C : Set (Matrix (Fin n) (Fin n) Q.x.K), IsCompact C ∧ (∀ s ∈ C, IsUnit s.det) ∧
    ∀ s, Φ s ≠ 0 → IsUnit s.det ∧ ∃ z : Q.x.Kˣ, (z : Q.x.K) • s ∈ C) ∧
  ∀ (z : Q.x.Kˣ) s, Φ ((z : Q.x.K) • s) = (ω z : ℂ) * Φ s
def haarIntegralModCenter (f : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun g : Q.x.G n => if (Q.x.q : ℝ) ^ (-(n : ℤ)) < ‖g.val.det‖ ∧ ‖g.val.det‖ ≤ 1 then
    ∫ b : QL.Tri n → Q.x.K, f (Q.uT b * g.val) ∂Measure.pi fun _ => Q.D.dx else 0
def Bv (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (b : ℂ) : Prop :=
  ∃ Wb₁ ∈ σ₁.Wh Q.D.ψ, ∃ Wb₂ ∈ σ₂.Wh Q.D.ψ⁻¹, (∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
    kirD Q.D Wb₁ W₁ * kirD Q.D Wb₂ W₂ = Q.haarIntegralModCenter fun s => Φ s * conj (Q.SplitTestFunctionOfWhittaker W₁ W₂ s)) ∧ Wb₁ 1 * Wb₂ 1 = b
end QS

open QS

def SplitWhittakerProductFormula : Prop := ∀ (G : Glob F k) (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∀ σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.SC → Q.Dist σ₁ σ₂ → ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
    ∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂

def SplitDeepPlaceWhittakerBound : Prop := ∀ (G : Glob F k) (Q : QS G) (m : ℕ), Odd (m + 1) → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ),
    ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → Q.Dist σ₁ σ₂ → ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧
      Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧ (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧
      (∃ b : ℝ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b ∧ c * (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ)) ≤ b ∧
        b ≤ C * (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ))) ∧
      ∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∀ (r : ℕ) (hr : r ≤ m + 1), 1 ≤ r → 2 * r < m + 1 →
        ‖ArtinGalois.KA.lowMinor s r hr‖ * ‖ArtinGalois.KA.lowMinor s⁻¹ r hr‖ ≤ C * (Q.y.q : ℝ) ^ (-(2 * e * r * (m + 1 - r) : ℝ))

def SplitFixedPlaceWhittakerVectors : Prop := ∀ (G : Glob F k) (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ), σ₁.SC → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → Q.Dist σ₁ σ₂ →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧
      (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧ ∃ b : ℝ, 0 < b ∧ Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b

def IsUnramifiedLocalCharacter {x : LocalCorrespondence.LF} (χ : x.Kˣ →* ℂˣ) : Prop := ∀ a : x.Kˣ, ‖(a : x.K)‖ = 1 → χ a = 1

def SplitAdditiveCharactersUnramified (G : Glob F k) (Q : QS G) : Prop :=
  ((∀ a : Q.x.K, ‖a‖ ≤ 1 → Q.D.ψ a = 1) ∧ ∃ a : Q.x.K, ‖a‖ ≤ Q.x.q ∧ Q.D.ψ a ≠ 1) ∧
  ((∀ a : Q.y.K, ‖a‖ ≤ 1 → Q.Dy.ψ a = 1) ∧ ∃ a : Q.y.K, ‖a‖ ≤ Q.y.q ∧ Q.Dy.ψ a ≠ 1)

def SplitUnramifiedWhittakerValue : Prop := ∀ (G : Glob F k) (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → SplitAdditiveCharactersUnramified G Q →
  ∀ ω : Q.x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter ω →
  let Φ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ := fun s =>
    if h : ∃ z : Q.x.Kˣ, (∀ i j, ‖((z : Q.x.K)⁻¹ • s) i j‖ ≤ 1) ∧ ‖((z : Q.x.K)⁻¹ • s).det‖ = 1 then (ω h.choose : ℂ) else 0
  (∀ (g₁ g₂ h₁ h₂ : Q.x.G (m + 1)), (∀ i j, ‖h₁.val i j‖ ≤ 1 ∧ ‖(h₁⁻¹).val i j‖ ≤ 1) →
    (∀ i j, ‖h₂.val i j‖ ≤ 1 ∧ ‖(h₂⁻¹).val i j‖ ≤ 1) → Q.SplitWhittakerOfTestFunction Φ₀ (g₁ * h₁) (g₂ * h₂) = Q.SplitWhittakerOfTestFunction Φ₀ g₁ g₂) ∧
  ∀ (μ ν : Fin (m + 1) → ℤ) (g₁ g₂ : Q.x.G (m + 1)),
    g₁.val = Matrix.diagonal (fun i => ((Q.D.ϖ ^ μ i : Q.x.Kˣ) : Q.x.K)) →
    g₂.val = Matrix.diagonal (fun i => ((Q.D.ϖ ^ ν i : Q.x.Kˣ) : Q.x.K)) →
    Q.SplitWhittakerOfTestFunction Φ₀ g₁ g₂ = if h : Antitone μ ∧ Antitone ν ∧ ∃ c : ℤ, ∀ i, μ i = ν i + c then
      (ω Q.D.ϖ : ℂ) ^ (-h.2.2.choose) *
      ∏ i : Fin (m + 1), ((Q.x.q : ℂ) ^ (-((((m : ℤ) - 2 * i.val) * (μ i + ν i)) : ℤ) : ℂ)) ^ (1 / 2 : ℂ) else 0
end ArtinGalois.EllipticWhittakerLocal
