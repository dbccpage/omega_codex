import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalLineInert
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovTranslateScaling
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem ev_mul {x : LocalCorrespondence.LF} {n : ℕ} (c : ℂ) (f : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => c * f g) M = c * LocalCorrespondence.ev f M := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

theorem tr_mem (Q : QL G) {n : ℕ} (σ : LocalCorrespondence.Irr Q.x n) (a : Q.x.G n) {W : Q.x.G n → ℂ}
    (hW : W ∈ σ.Wh Q.Dx.ψ) : Q.tr a W ∈ σ.Wh Q.Dx.ψ := by
  obtain ⟨Λ, a0, hΛ, rfl⟩ := hW
  refine ⟨Λ, σ.π a a0, hΛ, ?_⟩
  funext g
  simp only [QL.tr, map_mul]
  rfl

theorem smul_mem {x : LocalCorrespondence.LF} {n : ℕ} (ψ : AddChar x.K Circle) (σ : LocalCorrespondence.Irr x n) (c : ℂ) {W : x.G n → ℂ}
    (hW : W ∈ σ.Wh ψ) : (fun g => c * W g) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a0, hΛ, rfl⟩ := hW
  refine ⟨c • Λ, a0, ?_, ?_⟩
  · intro u hu hd b
    simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u hu hd b]
    ring
  · funext g
    simp only [LinearMap.smul_apply, smul_eq_mul]

theorem tr_tr (Q : QL G) {n : ℕ} (a b : Q.x.G n) (W : Q.x.G n → ℂ) :
    Q.tr a (Q.tr b W) = Q.tr (a * b) W := by
  funext x
  simp only [QL.tr, mul_assoc]

theorem kirillovPairing_const_mul_left₂ (Q : QL G) {m : ℕ} (c : ℂ) (X Y : Q.x.G (m + 1) → ℂ) :
    Q.kirillovProduct₂ (fun g => c * X g) Y = c * Q.kirillovProduct₂ X Y := by
  unfold QL.kirillovProduct₂ LocalCorrespondence.iwasawaIntegral₂
  simp only [ev_mul, mul_assoc, integral_const_mul]
  rw [← tsum_mul_left]
  congr 1
  funext a
  ring

end ArtinGaloisProofs.KirillovTranslateScaling
