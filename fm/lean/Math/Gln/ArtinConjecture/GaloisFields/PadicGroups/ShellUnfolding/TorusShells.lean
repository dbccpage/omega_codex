import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShellUnfolding.LeftEquivariance
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralSwap
variable {x : LF} {n : ℕ}
open ArtinGalois.ShellFunctionIntegrals

theorem inSh_left {D : Ms x} {a : Fin n → ℤ} {M : Matrix (Fin n) (Fin n) x.K} (h : InSh D a M)
    (v : UnipotentIndex n → x.K) : InSh D a (unip v * M) := by
  obtain ⟨w, k, hk, e⟩ := h
  obtain ⟨u, hu⟩ := unipotentGL_mul v w
  refine ⟨u, k, hk, ?_⟩
  rw [e, ← val_unipotentGL, ← val_unipotentGL, ← mul_assoc, ← mul_assoc, ← Units.val_mul, hu]; rfl

theorem inSh_left_iff {D : Ms x} {a : Fin n → ℤ} (M : Matrix (Fin n) (Fin n) x.K) (v : UnipotentIndex n → x.K) :
    InSh D a (unip v * M) ↔ InSh D a M := by
  refine ⟨fun h => ?_, fun h => inSh_left h v⟩
  obtain ⟨u, hu⟩ := unipotentGL_inv v
  have := inSh_left h u
  rwa [← val_unipotentGL, ← val_unipotentGL, ← mul_assoc, ← Units.val_mul, ← hu, inv_mul_cancel, Units.val_one,
    one_mul] at this

theorem inSh_right {D : Ms x} {a : Fin n → ℤ} {M : Matrix (Fin n) (Fin n) x.K} (h : InSh D a M)
    (j : x.G n) (hj : j ∈ RamanujanSelberg.KO x.v n) : InSh D a (M * j.val) := by
  obtain ⟨w, k, hk, e⟩ := h
  exact ⟨w, k * j, mul_mem hk hj, by rw [e, Units.val_mul, mul_assoc]⟩

theorem inSh_right_iff {D : Ms x} {a : Fin n → ℤ} (M : Matrix (Fin n) (Fin n) x.K)
    (j : x.G n) (hj : j ∈ RamanujanSelberg.KO x.v n) : InSh D a (M * j.val) ↔ InSh D a M := by
  refine ⟨fun h => ?_, fun h => inSh_right h j hj⟩
  have := inSh_right h j⁻¹ (inv_mem hj)
  rwa [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at this

def dgU (D : Ms x) (a : Fin n → ℤ) : x.G n := SymplecticTransfer.dg fun i => D.ϖ ^ a i

theorem uniformizer_diagonal_val (D : Ms x) (a : Fin n → ℤ) : (dgU D a).val = diagonal fun i => (D.ϖ ^ a i).val := rfl

theorem uniformizer_diagonal_inv_val (D : Ms x) (a : Fin n → ℤ) : ((dgU D a)⁻¹).val = diagonal fun i => ((D.ϖ ^ a i)⁻¹ : x.Kˣ).val :=
  rfl

theorem inSh_gl {D : Ms x} {a : Fin n → ℤ} {M : Matrix (Fin n) (Fin n) x.K} (h : InSh D a M) :
    ∃ v : UnipotentIndex n → x.K, ∃ k ∈ RamanujanSelberg.KO x.v n, M = (unipotentGL₂ v * dgU D a * k).val := by
  obtain ⟨w, k, hk, e⟩ := h
  exact ⟨w, k, hk, e⟩

theorem det_ne_of_inSh {D : Ms x} {a : Fin n → ℤ} {M : Matrix (Fin n) (Fin n) x.K} (h : InSh D a M) :
    M.det ≠ 0 := by
  obtain ⟨v, k, _, e⟩ := inSh_gl h
  rw [e]; exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero

theorem norm_uniformizer_zpow₅ (D : Ms x) (k : ℤ) : ‖((D.ϖ ^ k : x.Kˣ) : x.K)‖ = SymplecticTransfer.qv x.v ^ (-k) := by
  have h1 : ‖(D.ϖ : x.K)‖ = SymplecticTransfer.qv x.v ^ (-1 : ℤ) := SymplecticTransfer.norm_of_val x.v D.unif
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, h1, ← _root_.zpow_mul]; ring_nf

theorem sh_le {D : Ms x} {a b : Fin n → ℤ} {v w : UnipotentIndex n → x.K} {k k' : x.G n} (hk : k ∈ RamanujanSelberg.KO x.v n)
    (hk' : k' ∈ RamanujanSelberg.KO x.v n) (e : unipotentGL₂ v * dgU D a * k = unipotentGL₂ w * dgU D b * k') (i : Fin n) : b i ≤ a i := by
  rw [ArtinGaloisProofs.GodementJacquetCases.integralGL_eq] at hk hk'
  have e1 : (dgU D b)⁻¹ * ((unipotentGL₂ w)⁻¹ * unipotentGL₂ v) * dgU D a = k' * k⁻¹ := by
    calc _ = (dgU D b)⁻¹ * (unipotentGL₂ w)⁻¹ * (unipotentGL₂ v * dgU D a * k) * k⁻¹ := by group
      _ = _ := by rw [e]; group
  have h1 := (SymplecticTransfer.mem_integralGLSubgroup.1 (mul_mem hk' (inv_mem hk))).1 i i
  have h2 := ((unipotentGL_unitriangular w).inv.mul (unipotentGL_unitriangular v)) i i le_rfl
  rw [← e1, Units.val_mul, Units.val_mul, uniformizer_diagonal_inv_val, uniformizer_diagonal_val, mul_diagonal, diagonal_mul, h2,
    one_apply_eq, mul_one, norm_mul] at h1
  rw [show (((D.ϖ ^ b i)⁻¹ : x.Kˣ) : x.K) = ((D.ϖ ^ (-b i) : x.Kˣ) : x.K) by rw [_root_.zpow_neg]] at h1
  rw [norm_uniformizer_zpow₅, norm_uniformizer_zpow₅, ← zpow_add₀ (SymplecticTransfer.residueCard_pos₃ x.v).ne', zpow_le_one_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ x.v)] at h1
  omega

theorem sh_unique {D : Ms x} {a b : Fin n → ℤ} {M : Matrix (Fin n) (Fin n) x.K} (ha : InSh D a M)
    (hb : InSh D b M) : a = b := by
  obtain ⟨v, k, hk, e⟩ := inSh_gl ha
  obtain ⟨w, k', hk', e'⟩ := inSh_gl hb
  have E : unipotentGL₂ v * dgU D a * k = unipotentGL₂ w * dgU D b * k' := Units.ext (e.symm.trans e')
  exact funext fun i => le_antisymm (sh_le hk' hk E.symm i) (sh_le hk hk' E i)

theorem exists_uL_unip (m : ℕ) (v : Fin m → x.K) : ∃ w, uL (n := m + 1) v = unip w := by
  refine ⟨_, unip_of_mat _ (fun i => by simp [uL]) (fun i j hji => ?_)⟩
  have : i ≠ j := (ne_of_lt hji).symm
  simp only [uL, of_apply, if_neg this]
  rw [dif_neg]; rintro ⟨h1, h2⟩
  rw [Fin.lt_def] at hji; omega

theorem inShell_unipotent_mul (D : Ms x) {m : ℕ} (b : Fin (m + 1) → ℤ) (v : Fin m → x.K) (k : RamanujanSelberg.KO x.v (m + 1)) :
    InSh D b (uL (n := m + 1) v * (pw D b * k.1.val)) := by
  obtain ⟨w, hw⟩ := exists_uL_unip m v
  exact ⟨w, k.1, k.2, by rw [hw, pw, mul_assoc]⟩

end ArtinGaloisProofs.UnipotentIntegralSwap
