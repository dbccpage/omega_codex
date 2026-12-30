import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
noncomputable section
namespace ArtinGaloisProofs.OnePlaceTorusProjection

variable {n : ℕ}

def dg : (Fin n → ℂˣ) →* GL (Fin n) ℂ :=
  (Units.map (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom).comp (MulEquiv.piUnits).symm.toMonoidHom

theorem diagonalUnit_val₈ (u : Fin n → ℂˣ) : (dg u).val = Matrix.diagonal (fun a => (u a : ℂ)) := rfl

def RightTranslationLinear₂ (h : GL (Fin n) ℂ) : (GL (Fin n) ℂ → ℂ) →ₗ[ℂ] (GL (Fin n) ℂ → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun g => g * h)

theorem Lr_apply (h : GL (Fin n) ℂ) (f : GL (Fin n) ℂ → ℂ) : RightTranslationLinear₂ h f = SymplecticTransfer.rt h f := rfl

theorem rightTranslate_rightTranslate₁₀ (h h' : GL (Fin n) ℂ) (f : GL (Fin n) ℂ → ℂ) : SymplecticTransfer.rt h (SymplecticTransfer.rt h' f) = SymplecticTransfer.rt (h * h') f := by
  funext g; simp [SymplecticTransfer.rt, mul_assoc]

theorem conjTranspose_mul_self_of_mem_unitaryGroup {t : GL (Fin n) ℂ} (h : t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) : t.valᴴ * t.val = 1 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => simp
  | mul x y _ _ hx hy =>
      rw [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc x.valᴴ, hx, Matrix.one_mul, hy]
  | inv x _ hx =>
      have h1 : x.val * x.valᴴ = 1 := mul_eq_one_comm.mp hx
      have h2 : (x⁻¹).val = x.valᴴ := by
        calc (x⁻¹).val = (x⁻¹).val * (x.val * x.valᴴ) := by rw [h1, Matrix.mul_one]
          _ = x.valᴴ := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      rw [h2, conjTranspose_conjTranspose, h1]

theorem diag_norm {t : GL (Fin n) ℂ} (hK : t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) (hd : ∀ a b, a ≠ b → t.val a b = 0)
    (a : Fin n) : ‖t.val a a‖ = 1 := by
  have h := congrFun (congrFun (conjTranspose_mul_self_of_mem_unitaryGroup hK) a) a
  rw [Matrix.mul_apply, Finset.sum_eq_single a] at h
  · simp only [conjTranspose_apply, one_apply_eq] at h
    rw [Complex.star_def, Complex.conj_mul'] at h
    have h2 : ‖t.val a a‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg (t.val a a)]
  · intro b _ hb; rw [hd b a hb, mul_zero]
  · simp

theorem diagonalUnit_mem_unitaryGroup₂ (u : Fin n → ℂˣ) (hu : ∀ a, ‖(u a : ℂ)‖ = 1) : dg u ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) := by
  apply Subgroup.subset_closure
  show (dg u).valᴴ * (dg u).val = 1
  rw [diagonalUnit_val₈, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext a
  show star (u a : ℂ) * u a = 1
  rw [Complex.star_def, Complex.conj_mul', hu a]; simp

theorem diagonalUnit_apply_ne₂ (u : Fin n → ℂˣ) (a b : Fin n) (h : a ≠ b) : (dg u).val a b = 0 := by
  rw [diagonalUnit_val₈, diagonal_apply_ne _ h]

theorem diagonalUnit_apply_eq (u : Fin n → ℂˣ) (a : Fin n) : (dg u).val a a = u a := by
  rw [diagonalUnit_val₈, diagonal_apply_eq]

def chi (k : Fin n → ℤ) (u : Fin n → ℂˣ) : ℂ := ∏ a, ((u a : ℂ)) ^ (k a)

theorem chi_mul (k : Fin n → ℤ) (u v : Fin n → ℂˣ) : chi k (u * v) = chi k u * chi k v := by
  simp [chi, mul_zpow, Finset.prod_mul_distrib]

theorem chi_ne (k : Fin n → ℤ) (u : Fin n → ℂˣ) : chi k u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (Units.ne_zero _)

theorem prod_diagonalUnit_zpow_eq_chi (k : Fin n → ℤ) (u : Fin n → ℂˣ) : (∏ a, ((dg u).val a a) ^ (k a)) = chi k u := by
  simp [chi, diagonalUnit_apply_eq]

def cu (x : ℝ) : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * x * Complex.I)) (Complex.exp_ne_zero _)

theorem circleUnit_val_eq_exp (x : ℝ) : (cu x : ℂ) = Complex.exp (2 * Real.pi * x * Complex.I) := rfl

theorem norm_circleUnit (x : ℝ) : ‖(cu x : ℂ)‖ = 1 := by
  rw [circleUnit_val_eq_exp]
  have : (2 * Real.pi * x * Complex.I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

def cz {m : ℕ} [NeZero m] (x : ZMod m) : ℂˣ := Circle.toUnits (ZMod.toCircle x)

theorem zmodCharacter_add {m : ℕ} [NeZero m] (x y : ZMod m) : cz (x + y) = cz x * cz y := by
  simp [cz, AddChar.map_add_eq_mul]

theorem norm_zmodCharacter {m : ℕ} [NeZero m] (x : ZMod m) : ‖(cz x : ℂ)‖ = 1 := Circle.norm_coe _

theorem zmodCharacter_intCast {m : ℕ} [NeZero m] (z : ℤ) : cz (z : ZMod m) = cu ((z : ℝ) / m) := by
  apply Units.ext
  show (ZMod.toCircle (z : ZMod m) : ℂ) = _
  rw [ZMod.toCircle_intCast, circleUnit_val_eq_exp]
  congr 1; push_cast; ring

end ArtinGaloisProofs.OnePlaceTorusProjection
