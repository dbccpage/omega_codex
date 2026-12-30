import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.KernelExponent
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem exists_tE_inv_mul_det_pow_eq_eval (σ : X.Φ) : ∃ (m : ℕ) (P : Fin (X.d σ) → Fin (X.d σ) → MvPolynomial (Fin N × Fin N) ℂ),
    ∀ M : Matrix (Fin N) (Fin N) ℂ, M.det ≠ 0 → ∀ a b,
      ArtinGaloisProofs.GindikinIntegralSplit.tE (X.ξ σ) M⁻¹ a b * M.det ^ m = MvPolynomial.eval (fun q => M q.1 q.2) (P b a) := by
  obtain ⟨ξ', hξ', ⟨mσ, P, hP⟩, -⟩ := X.hw σ
  refine ⟨mσ, P, fun M hM a b => ?_⟩
  have hM' : (M⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM
  have e1 : ArtinGaloisProofs.GindikinIntegralSplit.tE (X.ξ σ) M⁻¹ a b = ξ' (GeneralLinearGroup.mkOfDetNeZero M⁻¹ hM')⁻¹ b a := by
    rw [hξ', inv_inv, Matrix.transpose_apply]; unfold ArtinGaloisProofs.GindikinIntegralSplit.tE; rw [dif_pos hM']
  have e2 : ((GeneralLinearGroup.mkOfDetNeZero M⁻¹ hM')⁻¹ : GL (Fin N) ℂ).val = M := by
    rw [Matrix.coe_units_inv]
    simp [Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.2 hM)]
  rw [e1]
  have := hP (GeneralLinearGroup.mkOfDetNeZero M⁻¹ hM')⁻¹ b a
  rw [e2] at this
  exact this

theorem exists_forall_tE_inv_mul_det_pow_eq_eval : ∃ (m : ℕ) (R : ∀ σ : X.Φ, Fin (X.d σ) → Fin (X.d σ) → MvPolynomial (Fin N × Fin N) ℂ),
    ∀ (σ : X.Φ) (M : Matrix (Fin N) (Fin N) ℂ), M.det ≠ 0 → ∀ a b,
      ArtinGaloisProofs.GindikinIntegralSplit.tE (X.ξ σ) M⁻¹ a b * M.det ^ m = MvPolynomial.eval (fun q => M q.1 q.2) (R σ b a) := by
  choose mσ P hP using exists_tE_inv_mul_det_pow_eq_eval X
  refine ⟨∑ σ, mσ σ, fun σ b a => P σ b a * ArtinGaloisProofs.GindikinIntegralSplit.detPolynomial N ^ (∑ τ, mσ τ - mσ σ), fun σ M hM a b => ?_⟩
  have hle : mσ σ ≤ ∑ τ, mσ τ := Finset.single_le_sum (fun τ _ => Nat.zero_le (mσ τ)) (Finset.mem_univ σ)
  rw [map_mul, map_pow, ArtinGaloisProofs.GindikinIntegralSplit.eval_detPolynomial, ← hP σ M hM a b, mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]

theorem Q_poly : ∃ (n : ℕ) (R : ∀ σ : X.Φ, Fin (X.d σ) → Fin (X.d σ) → MvPolynomial (Fin N × Fin N) ℂ),
    ∀ x ∈ X.cone, ∀ x' ∈ X.cone, ∀ a b : X.δ, X.Q x x' 1 a b =
      ((∏ σ : X.Φ, (hm (x' σ)).det) ^ n)⁻¹ * ((∏ σ : X.Φ, ((hm (x σ)).det ^ n *
        MvPolynomial.eval (fun q => (hm (x' σ) * (hm (x σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ)))) *
        ∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ), (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ)) := by
  obtain ⟨m, R, hR⟩ := exists_forall_tE_inv_mul_det_pow_eq_eval X
  refine ⟨N + m, R, fun x hx x' hx' a b => ?_⟩
  rw [ArtinGaloisProofs.GindikinIntegralSplit.Q_entry, ← mul_assoc]
  congr 1
  have key : ∀ σ : X.Φ, (hm (x' σ) * (hm (x σ))⁻¹).det ^ (-(N : ℤ)) *
      ArtinGaloisProofs.GindikinIntegralSplit.tE (X.ξ σ) (hm (x' σ) * (hm (x σ))⁻¹)⁻¹ (a σ) (b σ) =
      ((hm (x' σ)).det ^ (N + m))⁻¹ * ((hm (x σ)).det ^ (N + m) *
        MvPolynomial.eval (fun q => (hm (x' σ) * (hm (x σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ))) := by
    intro σ
    have hA := det_ne X hx σ
    have hA' := det_ne X hx' σ
    have hU : (hm (x' σ) * (hm (x σ))⁻¹).det = (hm (x' σ)).det * ((hm (x σ)).det)⁻¹ := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hU0 : (hm (x' σ) * (hm (x σ))⁻¹).det ≠ 0 := by rw [hU]; exact mul_ne_zero hA' (inv_ne_zero hA)
    have h1 := hR σ _ hU0 (a σ) (b σ)
    rw [← h1, hU, _root_.zpow_neg, zpow_natCast]
    field_simp
    have hX : (hm (x σ)).det ^ N * (hm (x σ)).det ^ m * (hm (x σ)).det⁻¹ ^ N * (hm (x σ)).det⁻¹ ^ m = 1 := by
      rw [inv_pow, inv_pow]; field_simp
    linear_combination (-(ArtinGaloisProofs.GindikinIntegralSplit.tE (X.ξ ↑σ) (hm (x' σ) * (hm (x σ))⁻¹)⁻¹ (a ↑σ) (b ↑σ) *
      (hm (x' σ)).det ^ N * (hm (x' σ)).det ^ m)) * hX
  simp only [key]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow]

end ArtinGaloisProofs.z6ker
