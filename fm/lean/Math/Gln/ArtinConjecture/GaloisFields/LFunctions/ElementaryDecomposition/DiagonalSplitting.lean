import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.ElementaryPieces
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6dec
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem exists_level {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ m1 : ℕ, 1 ≤ m1 ∧ R * (SymplecticTransfer.qv x.v)⁻¹ ^ m1 < δ := by
  have hq := SymplecticTransfer.one_lt_residueCard₇ x.v
  have hq1 : (SymplecticTransfer.qv x.v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hq0 : 0 < (SymplecticTransfer.qv x.v)⁻¹ := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ x.v)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by linarith : (0 : ℝ) < R + 1)) hq1
  refine ⟨N + 1, by omega, ?_⟩
  have h1 : (SymplecticTransfer.qv x.v)⁻¹ ^ (N + 1) ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ N := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  calc R * (SymplecticTransfer.qv x.v)⁻¹ ^ (N + 1) ≤ (R + 1) * (SymplecticTransfer.qv x.v)⁻¹ ^ N :=
        mul_le_mul (by linarith) h1 (pow_pos hq0 _).le (by linarith)
    _ < (R + 1) * (δ / (R + 1)) := mul_lt_mul_of_pos_left hN (by linarith)
    _ = δ := by field_simp

theorem psi_nontriv (D : LocalCorrespondence.Ms x) : ∃ s : x.K, (D.ψ s : ℂ) ≠ 1 := by
  by_contra H
  push Not at H
  exact D.ne (AddChar.ext _ _ fun s => by
    rw [AddChar.one_apply]; exact Circle.coe_inj.1 ((H s).trans Circle.coe_one.symm))

theorem unitriangular_val_eq_unip {u : x.G n} (hu : SymplecticTransfer.UniT u) : u.val = unip (fun s => u.val s.1.1 s.1.2) := by
  refine Matrix.ext fun i j => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt _ h]
  · rw [unip_diag, unitriangular_diag_eq_one hu]
  · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt _ h, hu i j h.le, one_apply_ne h.ne']

theorem exp_lo {R : ℝ} {Nl : ℕ} (hNl : R < SymplecticTransfer.qv x.v ^ Nl) {z : ℤ}
    (h : ‖((SymplecticTransfer.unif x.v ^ z : x.Kˣ) : x.K)‖ ≤ R) : -(Nl : ℤ) ≤ z := by
  rw [SymplecticTransfer.norm_unif_zpow] at h
  have h2 : SymplecticTransfer.qv x.v ^ (-z) < SymplecticTransfer.qv x.v ^ (Nl : ℤ) := by rw [zpow_natCast]; linarith
  have := (zpow_lt_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ x.v)).1 h2
  omega

theorem exp_hi {δ : ℝ} {s : x.K} {Nh : ℕ} (hNh : ‖s‖ * (SymplecticTransfer.qv x.v)⁻¹ ^ Nh < δ) {z : ℤ}
    (h : δ ≤ ‖s‖ * ‖((SymplecticTransfer.unif x.v ^ z : x.Kˣ) : x.K)‖) : z ≤ Nh := by
  by_contra hc
  push Not at hc
  rw [SymplecticTransfer.norm_unif_zpow] at h
  have h2 : SymplecticTransfer.qv x.v ^ (-z) ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ Nh := by
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
    exact zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ x.v).le (by omega)
  have := mul_le_mul_of_nonneg_left h2 (norm_nonneg s)
  linarith

def mu0 (μ : Fin n → ℤ) : Fin n → ℤ := fun i => if i.val = 0 then 0 else μ i

theorem torusElement_eq_dgG_mul (μ : Fin n → ℤ) (i0 : Fin n) (hi0 : i0.val = 0) :
    SymplecticTransfer.tμ n x.v μ = dgG ((SymplecticTransfer.unif x.v ^ μ i0 : x.Kˣ) : x.K) (Units.ne_zero _) * SymplecticTransfer.tμ n x.v (mu0 μ) := by
  refine Units.ext ?_
  rw [Units.val_mul, firstDiagonalGL_val_of_ne_zero, cocharacter_val_eq_diagonal, cocharacter_val_eq_diagonal]
  simp only [dg, diagonal_mul_diagonal]
  congr 1; funext i
  by_cases h : i.val = 0
  · have : i = i0 := Fin.ext (h.trans hi0.symm)
    subst this
    simp [mu0, h]
  · simp [mu0, h]

end ArtinGaloisProofs.z6dec
