import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GrowthAndConvergence
import Gln.Functoriality.Statements.Statements.LocalLanglands.Consistency
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGalois.LocalZetaUnfolding
variable {x : LF} {n : ℕ}
abbrev UnipotentIndex (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev HessenbergIndex (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}
def unip (v : UnipotentIndex n → x.K) : Matrix (Fin n) (Fin n) x.K := of fun i j =>
  if i = j then 1 else if h : i < j then v ⟨(i, j), h⟩ else 0
theorem blockTriangular_unip (v : UnipotentIndex n → x.K) : (unip v).BlockTriangular id := by
  intro i j hij
  simp only [id] at hij
  simp [unip, ne_of_gt hij, not_lt_of_gt hij]
theorem unip_diag (v : UnipotentIndex n → x.K) (i : Fin n) : unip v i i = 1 := by simp [unip]
theorem det_unip (v : UnipotentIndex n → x.K) : (unip v).det = 1 := by
  rw [Matrix.det_of_upperTriangular (blockTriangular_unip v)]; simp [unip_diag]
def unipotentGL₂ (v : UnipotentIndex n → x.K) : x.G n := GeneralLinearGroup.mkOfDetNeZero (unip v) (by simp [det_unip])
theorem val_unipotentGL (v : UnipotentIndex n → x.K) : (unipotentGL₂ v).val = unip v := rfl
def psiN (D : Ms x) (v : UnipotentIndex n → x.K) : ℂ :=
  (D.ψ (∑ i, ∑ j, if i.val + 1 = j.val then unip v i j else 0) : ℂ)
def hess (h : HessenbergIndex n → x.K) : Matrix (Fin n) (Fin n) x.K := of fun i j =>
  if hij : i ≤ j then h ⟨(i, j), hij⟩ else if i.val = j.val + 1 then 1 else 0
def PsiUnipotentIntegral (D : Ms x) (φ : Fn x n) (M : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  ∫ v, φ (unip v * M) * psiN D v ∂Measure.pi fun _ => D.dx
def HessenbergTraceIntegral (D : Ms x) (φ : Fn x n) (M : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  ∫ h, φ (hess h * M) * (D.ψ (trace (hess h)) : ℂ) ∂Measure.pi fun _ => D.dx
def HaarMeasureIwasawaFormula : Prop := ∀ (x : LF) (n : ℕ) (μ : Measure (x.G n)) (D : Ms x), μ.IsHaarMeasure → ∃ c : ℂ,
  ∀ f : x.G n → ℂ, Integrable f μ →
    ∫ g, f g ∂μ = c * iwasawaIntegral₂ D (fun g : x.G n => ∫ v, f (unipotentGL₂ (n := n) v * g) ∂Measure.pi fun _ => D.dx)
def Uni : Prop := ∀ (x : LF) (n : ℕ) (μ : Measure (x.G n)), μ.IsHaarMeasure →
  ∀ f : x.G n → ℂ, ∫ g, f g⁻¹ ∂μ = ∫ g, f g ∂μ
def Hes : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) (φ : Fn x n) (g : x.G n), IsSchwartzVanishingIf false φ →
  ∫ v, godementJacquetFourier D φ (g⁻¹ * (unipotentGL₂ (n := n) v)⁻¹).val * psiN D v ∂Measure.pi (fun _ => D.dx) =
    (‖g.val.det‖ : ℂ) ^ (n : ℂ) * HessenbergTraceIntegral D φ g.val
def Core : Prop := GrW → LocalCorrespondence.Checks → ∀ (x : LF) (n : ℕ) (σ : Irr x n) (D : Ms x) (W : x.G n → ℂ) (φ : Fn x n),
  2 ≤ n → σ.Generic → W ∈ σ.Wh D.ψ → IsSchwartzVanishingIf false φ →
  ∃ (r : ℕ) (V : Fin r → x.G n → ℂ), (∀ i, V i ∈ σ.Wh D.ψ) ∧
    Far (fun s => iwasawaIntegral₂ D fun g => W g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * PsiUnipotentIntegral D φ g.val)
      (fun s => ∑ i, RankinSelbergIntegralLowerRank D 0 (V i) (fun _ : x.G 1 => 1) s) ∧
    Far (fun s => iwasawaIntegral₂ D fun g => W g * (‖(g⁻¹).val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) *
        ((‖g.val.det‖ : ℂ) ^ (n : ℂ) * HessenbergTraceIntegral D φ g.val))
      (fun s => ∑ i, RankinSelbergIntegralLowerRank D (n - 2) (partialLongWeylTranslate 1 (tilde (V i))) (fun _ : x.G 1 => 1) s)
def LocalIdentityOfUnfolding : Prop := LocalCorrespondence.Checks → HaarMeasureIwasawaFormula → Uni → Hes → Core → LocIdM
end ArtinGalois.LocalZetaUnfolding
