import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.CentralPeriod
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.a5y_x3cont2
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem pt_shift (D : LocalCorrespondence.Ms x) (c : ℤ) (μ : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n) :
    pt D (fun i => μ i + c) k = RamanujanSelberg.blockScalarDiagonal n (D.ϖ ^ c) * pt D μ k := by
  apply Units.ext
  rw [Units.val_mul, pt_val, pt_val, ← mul_assoc, ArtinGaloisProofs.a5_cc.scalarMatrix_coe_eq_diagonal, dg, dg, diagonal_mul_diagonal]
  congr 2
  funext i
  rw [_root_.zpow_add, Units.val_mul, mul_comm]

theorem whittaker_scalar_mul_eq_centralCharacter_mul {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {ω : x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω) {W : x.G n → ℂ}
    (h : W ∈ σ.Wh ψ) (z : x.Kˣ) (g : x.G n) : W (RamanujanSelberg.blockScalarDiagonal n z * g) = (ω z : ℂ) * W g := by
  obtain ⟨Λ, a, -, rfl⟩ := h
  show Λ (σ.π (RamanujanSelberg.blockScalarDiagonal n z * g) a) = _
  rw [map_mul, Module.End.mul_apply, hω, map_smul, smul_eq_mul]

theorem cc_F {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {ω : x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω)
    (hu : ∀ a, ‖(ω a : ℂ)‖ = 1) {u W : x.G n → ℂ} (h1 : u ∈ σ.Wh ψ) (h2 : W ∈ σ.Wh ψ) (D : LocalCorrespondence.Ms x)
    (c : ℤ) (μ : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n) :
    conj (u (pt D (fun i => μ i + c) k)) * W (pt D (fun i => μ i + c) k) =
      conj (u (pt D μ k)) * W (pt D μ k) := by
  rw [pt_shift, whittaker_scalar_mul_eq_centralCharacter_mul hω h1, whittaker_scalar_mul_eq_centralCharacter_mul hω h2, map_mul]
  have hz : conj (ω (D.ϖ ^ c) : ℂ) * (ω (D.ϖ ^ c) : ℂ) = 1 := by
    rw [Complex.conj_mul', hu]
    simp
  linear_combination (conj (u (pt D μ k)) * W (pt D μ k)) * hz

theorem dual_cc {σ₁ σ₂ : LocalCorrespondence.Irr x n} (hd : σ₁.IsDual σ₂) {ω : x.Kˣ →* ℂˣ} (hω : σ₁.IsCentralCharacter ω)
    (hu : ∀ a, ‖(ω a : ℂ)‖ = 1) : ∃ ω₂ : x.Kˣ →* ℂˣ, σ₂.IsCentralCharacter ω₂ ∧ ∀ a, ‖(ω₂ a : ℂ)‖ = 1 := by
  obtain ⟨ω₂, h₂⟩ := ArtinGalois.EllipticWhittakerLocal.cC_holds x n σ₂
  refine ⟨ω₂, h₂, fun z => ?_⟩
  obtain ⟨B, hB, hinv⟩ := hd
  obtain ⟨a, ha⟩ : ∃ a, B a ≠ 0 := by
    by_contra h
    exact hB (LinearMap.ext fun a => not_not.1 fun h' => h ⟨a, h'⟩)
  obtain ⟨b, hb⟩ : ∃ b, B a b ≠ 0 := by
    by_contra h
    exact ha (LinearMap.ext fun b => not_not.1 fun h' => h ⟨b, h'⟩)
  have e := hinv (RamanujanSelberg.blockScalarDiagonal n z) a b
  rw [hω, h₂, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at e
  have e2 : (ω z : ℂ) * (ω₂ z : ℂ) = 1 := by
    have : ((ω₂ z : ℂ) * (ω z : ℂ)) * B a b = 1 * B a b := by rw [mul_assoc, e, one_mul]
    linear_combination mul_right_cancel₀ hb this
  have := congrArg norm e2
  rw [norm_mul, hu, one_mul, norm_one] at this
  exact this

end ArtinGaloisProofs.SplitSchurOrthogonality
