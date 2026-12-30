import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.Unfolding
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z
open scoped Classical ENNReal
noncomputable section
namespace ArtinGalois.LocalZetaUnfolding
variable {x : LF} {n : ℕ}
def cm (c : Fin n → x.K) : Matrix (Fin n) (Fin n) x.K := of fun i j =>
  if j.val + 1 = n then c i else if i.val = j.val + 1 then 1 else 0
def psiL (D : Ms x) (c : Fin n → x.K) : ℂ := (D.ψ (∑ i, if i.val + 1 = n then c i else 0) : ℂ)
def HsF : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) (φ : Fn x n), 2 ≤ n → IsSchwartzVanishingIf false φ → ∀ g : x.G n,
  HessenbergTraceIntegral D φ g.val = ∫ c, psiL D c * PsiUnipotentIntegral D φ (cm c * g.val) ∂Measure.pi fun _ => D.dx
def dg (t : x.K) : Matrix (Fin n) (Fin n) x.K := diagonal fun i => if i.val = 0 then t else 1
def elementaryMatrixOneTwo (y : x.K) : Matrix (Fin n) (Fin n) x.K := of fun i j => if i = j then 1 else if i.val = 0 ∧ j.val = 1 then y else 0
def uL (v : Fin (n - 1) → x.K) : Matrix (Fin n) (Fin n) x.K := of fun i j => if i = j then 1 else
  if h : j.val + 1 = n ∧ i.val < n - 1 then v ⟨i.val, h.2⟩ else 0
def uR (r : Fin (n - 1) → x.K) : Matrix (Fin n) (Fin n) x.K := of fun i j => if i = j then 1 else
  if h : i.val = 0 ∧ 0 < j.val then r ⟨j.val - 1, by have := j.isLt; omega⟩ else 0
def InPrincipalCongruenceSubgroup (m : ℕ) (j : Matrix (Fin n) (Fin n) x.K) : Prop := ∀ a b, ‖(j - 1) a b‖ ≤ (x.q : ℝ) ^ (-(m : ℤ))
def IsElementaryFunction (D : Ms x) (f : x.K → ℂ) (m : ℕ) (Φ : Fn x n) : Prop := 0 < m ∧ IsLocallyConstant f ∧ HasCompactSupport f ∧
  (∀ v t j, t ≠ 0 → InPrincipalCongruenceSubgroup m j → Φ (unip v * dg t * j) = (psiN D v)⁻¹ * f t) ∧
  ∀ g : x.G n, Φ g.val ≠ 0 → ∃ v t j, t ≠ 0 ∧ InPrincipalCongruenceSubgroup m j ∧ g.val = unip v * dg t * j
def WhittakerZetaIntegral (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ) : ℂ :=
  iwasawaIntegral₂ D fun g => W g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * Φ g.val
def DualWhittakerZetaIntegral (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ) : ℂ := iwasawaIntegral₂ D fun g => W g *
  (‖(g⁻¹).val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * ((‖g.val.det‖ : ℂ) ^ (n : ℂ) * ∫ c, psiL D c * Φ (cm c * g.val) ∂Measure.pi fun _ => D.dx)
def FourierSmoothedWhittaker (D : Ms x) (f : x.K → ℂ) (W : x.G n → ℂ) (g : x.G n) : ℂ :=
  ∫ y, (∫ t, f t * (D.ψ (-(t * y)) : ℂ) ∂D.dx) * ev W (g.val * elementaryMatrixOneTwo y) ∂D.dx
def cst (D : Ms x) (n m : ℕ) : ℂ := ((D.dk n {k | ∃ v t j, InPrincipalCongruenceSubgroup m j ∧ k.1.val = unip (n := n) v * dg t * j}).toReal /
  (D.dk 1 Set.univ).toReal : ℝ)
def iwasawaLintegral (D : Ms x) (f : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞) : ℝ≥0∞ := ∑' a : Fin n → ℤ,
  ENNReal.ofReal (∏ i, (x.q : ℝ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i)) *
    ∫⁻ k, f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk n
def Dec : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) (φ : Fn x n), 2 ≤ n → IsSchwartzVanishingIf false φ → ∃ (A : Finset (x.G n)) (m₀ : ℕ),
  ∀ m ≥ m₀, ∃ (r : ℕ) (a : Fin r → x.G n) (k : Fin r → RamanujanSelberg.KO x.v n) (f : Fin r → x.K → ℂ) (Φ : Fin r → Fn x n),
    (∀ i, a i ∈ A ∧ IsElementaryFunction D (f i) m (Φ i)) ∧ ∀ g : x.G n, PsiUnipotentIntegral D φ g.val = ∑ i, Φ i (g * (a i * (k i).1)⁻¹).val
def Swap : Prop := HaarMeasureIwasawaFormula → ∀ (x : LF) (n : ℕ) (D : Ms x) (F : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞), 2 ≤ n →
  Measurable (fun M : Fin n → Fin n → x.K => F (Matrix.of M)) →
  ((∀ v M, (∀ p : UnipotentIndex n, p.1.2.val + 1 = n → v p = 0) → F (unip v * M) = F M) → ∀ t : x.K, t ≠ 0 →
    iwasawaLintegral D (fun M => ∫⁻ v, F (uL (n := n) v * M) ∂Measure.pi fun _ => D.dx) =
    iwasawaLintegral D fun M => ∫⁻ r, F ((cm (n := n) fun i => if i.val = 0 then t else 0)⁻¹ * uR (n := n) r * M) ∂Measure.pi fun _ => D.dx) ∧
  ((∀ v M, F (unip v * M) = F M) → ∀ h : x.G n, iwasawaLintegral D (fun M => F (M * h.val)) = iwasawaLintegral D F)
def ForAllElementaryFunctions (P : ∀ (x : LF) (n : ℕ) (_ : Irr x n) (_ : Ms x) (_ : x.G n → ℂ) (_ : x.K → ℂ) (_ : ℕ), Fn x n → Prop) : Prop :=
  ∀ x n σ D W f m Φ, 2 ≤ n → σ.Generic → W ∈ σ.Wh D.ψ → IsElementaryFunction D f m Φ →
    (∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) → P x n σ D W f m Φ
def ElementaryZetaIdentity : Prop := GrW → ForAllElementaryFunctions fun x n σ D W f m Φ => FourierSmoothedWhittaker D f W ∈ σ.Wh D.ψ ∧
  Far (WhittakerZetaIntegral D W Φ) fun s => cst D n m * RankinSelbergIntegralLowerRank D 0 (FourierSmoothedWhittaker D f W) (fun _ : x.G 1 => 1) s
def ElementaryDualZetaIdentity : Prop := GrW → LocalCorrespondence.Checks → HaarMeasureIwasawaFormula → Swap → ForAllElementaryFunctions fun x n _ D W f m Φ =>
  Far (DualWhittakerZetaIntegral D W Φ) fun s => cst D n m * RankinSelbergIntegralLowerRank D (n - 2) (partialLongWeylTranslate 1 (tilde (FourierSmoothedWhittaker D f W))) (fun _ : x.G 1 => 1) s
def CoreOfElementaryZetaIdentities : Prop := HaarMeasureIwasawaFormula → HsF → Dec → Swap → ElementaryZetaIdentity → ElementaryDualZetaIdentity → Core
end ArtinGalois.LocalZetaUnfolding
