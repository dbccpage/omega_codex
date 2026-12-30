import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.InverseTranspose
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalRankinSelbergIntegrals
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂

variable {x : LocalCorrespondence.LF}

def pm {n : ℕ} (σ : Fin n → Fin n) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i k => if k = σ i then 1 else 0

theorem permMatrix_mul_apply₆ {n : ℕ} (σ : Fin n → Fin n) (M : Matrix (Fin n) (Fin n) x.K) (i j : Fin n) :
    ((pm σ : Matrix (Fin n) (Fin n) x.K) * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [pm]
  · intro b _ hb; simp [pm, hb]
  · simp

theorem mul_permMatrix_apply_of_involutive {n : ℕ} (σ : Fin n → Fin n) (hσ : ∀ i, σ (σ i) = i) (M : Matrix (Fin n) (Fin n) x.K)
    (i j : Fin n) : (M * (pm σ : Matrix (Fin n) (Fin n) x.K)) i j = M i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [pm, hσ]
  · intro b _ hb
    have : j ≠ σ b := fun e => hb (by rw [e, hσ])
    simp [pm, this]
  · simp

theorem permMatrix_mul_permMatrix₂ {n : ℕ} (σ τ : Fin n → Fin n) : pm (x := x) σ * pm τ = pm (τ ∘ σ) := by
  ext i j; rw [permMatrix_mul_apply₆]; rfl

theorem permMatrix_id {n : ℕ} : pm (x := x) (id : Fin n → Fin n) = 1 := by
  ext i j; simp [pm, Matrix.one_apply, eq_comm]

def WmM (n m : ℕ) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun a b =>
  if a.val < m then (if a = b then 1 else 0) else if a.val + b.val + 1 = n + m then 1 else 0

def r2 {n : ℕ} (r : ℕ) (i : Fin n) : Fin n := ⟨if i.val < r then i.val else n + r - 1 - i.val, by split_ifs <;> omega⟩

theorem r2_r2 {n r : ℕ} (hr : r ≤ n) (i : Fin n) : r2 r (r2 r i) = i := by
  ext; simp only [r2]; split_ifs <;> omega

theorem weylMatrix_eq_permMatrix {n r : ℕ} (hr : r ≤ n) : WmM (x := x) n r = pm (r2 r) := by
  ext i j
  by_cases hi : i.val < r
  · simp only [WmM, pm, r2, Matrix.of_apply, hi, if_true, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [WmM, pm, r2, Matrix.of_apply, hi, if_false, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem ulT {n r : ℕ} (A : Matrix (Fin r) (Fin r) x.K) : (upperLeftBlockEmbed n A)ᵀ = upperLeftBlockEmbed n Aᵀ := by
  ext i j
  simp only [upperLeftBlockEmbed, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h1 : i.val < r ∧ j.val < r
  · simp [h1, h1.1, h1.2]
  · have h2 : ¬ (j.val < r ∧ i.val < r) := fun h => h1 ⟨h.2, h.1⟩
    simp only [dif_neg h1, dif_neg h2, eq_comm]

theorem r2_lt {n r : ℕ} {i : Fin n} (hi : i.val < r) : r2 r i = i := by ext; simp [r2, hi]
theorem r2_ge {n r : ℕ} {i : Fin n} (hi : ¬ i.val < r) : (r2 r i).val = n + r - 1 - i.val := by simp [r2, hi]

theorem WmM_mul_ulG_comm {n r : ℕ} (hr : r ≤ n) (B : Matrix (Fin r) (Fin r) x.K) :
    WmM n r * upperLeftBlockEmbed n B = upperLeftBlockEmbed n B * WmM n r := by
  rw [weylMatrix_eq_permMatrix hr]
  ext i j
  rw [permMatrix_mul_apply₆, mul_permMatrix_apply_of_involutive _ (r2_r2 hr)]
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · rw [r2_lt hi, r2_lt hj]
  · have h2 : ¬ (r2 r j).val < r := by rw [r2_ge hj]; omega
    have e1 : r2 r i ≠ j := by rw [r2_lt hi]; exact fun e => hj (e ▸ hi)
    have e2 : i ≠ r2 r j := fun e => h2 (e ▸ hi)
    simp only [upperLeftBlockEmbed, Matrix.of_apply, r2_lt hi, hi, hj, h2, false_and, and_false, dif_neg, not_false_eq_true]
    rw [if_neg (by rw [← r2_lt hi]; exact e1), if_neg e2]
  · have h1 : ¬ (r2 r i).val < r := by rw [r2_ge hi]; omega
    simp only [upperLeftBlockEmbed, Matrix.of_apply, r2_lt hj, hi, hj, h1, false_and, and_false, dif_neg, not_false_eq_true]
    rw [if_neg (show ¬ (r2 r i = j) from fun e => h1 (by rw [e]; exact hj)),
      if_neg (show ¬ (i = j) from fun e => hi (by rw [e]; exact hj))]
  · have h1 : ¬ (r2 r i).val < r := by rw [r2_ge hi]; omega
    have h2 : ¬ (r2 r j).val < r := by rw [r2_ge hj]; omega
    simp only [upperLeftBlockEmbed, Matrix.of_apply, hi, hj, h1, h2, false_and, and_false, dif_neg, not_false_eq_true]
    by_cases e : r2 r i = j
    · have : i = r2 r j := by rw [← e, r2_r2 hr]
      rw [if_pos e, if_pos this]
    · have : ¬ i = r2 r j := fun h => e (by rw [h, r2_r2 hr])
      rw [if_neg e, if_neg this]

def r1 {n : ℕ} (r : ℕ) (hr : r ≤ n) (i : Fin n) : Fin n := ⟨if i.val < r then r - 1 - i.val else i.val, by split_ifs <;> omega⟩
def r3 {n : ℕ} (r : ℕ) (hr : r ≤ n) (i : Fin n) : Fin n := ⟨if i.val < r then i.val + (n - r) else i.val - r, by split_ifs <;> omega⟩

theorem upperLeftBlockEmbed_antidiagonal_eq_permMatrix {n r : ℕ} (hr : r ≤ n) : upperLeftBlockEmbed n (SymplecticTransfer.Jn r x.K).val = pm (x := x) (r1 r hr) := by
  ext i j
  simp only [upperLeftBlockEmbed, pm, r1, Matrix.of_apply, SymplecticTransfer.Jn_val, Fin.ext_iff, Fin.val_rev]
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · simp only [hi, hj, and_self, dif_pos, if_true]; split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [hi, hj, and_false, dif_neg, not_false_eq_true, if_true]; split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [hi, hj, false_and, dif_neg, not_false_eq_true, if_false]; split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [hi, hj, false_and, dif_neg, not_false_eq_true, if_false]; split_ifs <;> first | rfl | (exfalso; omega)

theorem blockShiftPermMatrix_eq {n r : ℕ} (hr : r ≤ n) : (blockShiftPermMatrix (x := x) n r)ᵀ = pm (x := x) (r3 r hr) := by
  ext i j
  simp only [blockShiftPermMatrix, pm, r3, Matrix.transpose_apply, Matrix.of_apply, Fin.ext_iff]
  by_cases hi : i.val < r
  · simp only [hi, if_true]; split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [hi, if_false]; split_ifs <;> first | rfl | (exfalso; omega)

theorem Jn_val_eq_pm {n : ℕ} : (SymplecticTransfer.Jn n x.K).val = pm (x := x) Fin.rev := by
  ext i j; simp [pm, SymplecticTransfer.Jn_val]

theorem perm_id {n r : ℕ} (hr : r ≤ n) :
    upperLeftBlockEmbed n (SymplecticTransfer.Jn r x.K).val * WmM n r * (blockShiftPermMatrix (x := x) n r)ᵀ * (SymplecticTransfer.Jn n x.K).val = 1 := by
  rw [upperLeftBlockEmbed_antidiagonal_eq_permMatrix hr, weylMatrix_eq_permMatrix hr, blockShiftPermMatrix_eq hr, Jn_val_eq_pm, permMatrix_mul_permMatrix₂, permMatrix_mul_permMatrix₂, permMatrix_mul_permMatrix₂, ← permMatrix_id]
  congr 1
  funext i
  ext
  simp only [Function.comp_apply, id, Fin.val_rev, r1, r2, r3]
  by_cases hi : i.val < r
  · have h1 : r - 1 - i.val < r := by omega
    simp only [hi, h1, if_true]; omega
  · have h1 : ¬ (n + r - 1 - i.val < r) := by omega
    simp only [hi, h1, if_false]; omega

theorem antidiagonal_mul_eq_submatrix_rev {m : ℕ} (N : Matrix (Fin m) (Fin m) x.K) : (SymplecticTransfer.Jn m x.K).val * N = N.submatrix Fin.rev id := by
  rw [Jn_val_eq_pm]; ext i j; rw [permMatrix_mul_apply₆]; rfl

theorem antidiagonal_mul_self₂ {m : ℕ} : (SymplecticTransfer.Jn m x.K).val * (SymplecticTransfer.Jn m x.K).val = 1 := by
  rw [← Units.val_mul, SymplecticTransfer.Jn_mul_self_eq_one, Units.val_one]

theorem iota_val {m : ℕ} (h : x.G m) : (iota h).val = (SymplecticTransfer.Jn m x.K).val * ((h⁻¹).val)ᵀ := rfl

theorem key_dual {n r : ℕ} (hr : r ≤ n) (V : x.G n → ℂ) (h : x.G r) :
    LocalCorrespondence.ev (LocalCorrespondence.tilde V) (upperLeftBlockEmbed n h.val * WmM n r) = LocalCorrespondence.ev V (blockShiftPermMatrix n r * upperLeftBlockEmbed n (iota h).val) := by
  set X := blockShiftPermMatrix (x := x) n r * upperLeftBlockEmbed n (iota h).val with hX
  have hM : (upperLeftBlockEmbed n h.val * WmM n r) * (Xᵀ * (SymplecticTransfer.Jn n x.K).val) = 1 := by
    rw [hX, Matrix.transpose_mul, ulT, iota_val, Matrix.transpose_mul, SymplecticTransfer.Jn_transpose_eq_self, Matrix.transpose_transpose]
    rw [show upperLeftBlockEmbed n h.val * WmM n r * (upperLeftBlockEmbed n ((h⁻¹).val * (SymplecticTransfer.Jn r x.K).val) * (blockShiftPermMatrix n r)ᵀ * (SymplecticTransfer.Jn n x.K).val) =
      upperLeftBlockEmbed n h.val * (WmM n r * upperLeftBlockEmbed n ((h⁻¹).val * (SymplecticTransfer.Jn r x.K).val)) * (blockShiftPermMatrix n r)ᵀ * (SymplecticTransfer.Jn n x.K).val by
        simp only [mul_assoc], WmM_mul_ulG_comm hr, ← mul_assoc, upperLeftBlockEmbed_mul₂ hr, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul, perm_id hr]
  have hd : (upperLeftBlockEmbed n h.val * WmM (x := x) n r).det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hM
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rw [LocalCorrespondence.ev, dif_pos hd, LocalCorrespondence.tilde]
  congr 1
  have hinv : ((Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd)⁻¹).val = Xᵀ * (SymplecticTransfer.Jn n x.K).val := by
    rw [Matrix.coe_units_inv]
    exact Matrix.inv_eq_right_inv hM
  rw [hinv, Matrix.transpose_mul, SymplecticTransfer.Jn_transpose_eq_self, Matrix.transpose_transpose, ← antidiagonal_mul_eq_submatrix_rev, ← mul_assoc, antidiagonal_mul_self₂, one_mul]

theorem Mm_of_empty_rows {n r : ℕ} (u : Fin 0 × Fin r → x.K) : LowerBlockMatrix₃ (x := x) n u = 0 := by
  ext i c; simp only [LowerBlockMatrix₃, Matrix.of_apply, Matrix.zero_apply]; rw [dif_neg]; omega

theorem int_empty (D : LocalCorrespondence.Ms x) {r : ℕ} (c : ℂ) :
    ∫ _u : Fin 0 × Fin r → x.K, c ∂Measure.pi (fun _ => D.dx) = c := by
  rw [integral_const]
  simp [Measure.real, Measure.pi_univ]

theorem norm_det_iota {m : ℕ} (h : x.G m) : ‖(iota h).val.det‖ = ‖h.val.det‖⁻¹ := by
  rw [iota_val, Matrix.det_mul, Matrix.det_transpose, norm_mul,
    SymplecticTransfer.norm_det_integralGLSubgroup (by have := J_mem (x := x) m; rwa [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at this), one_mul]
  have : (h⁻¹).val.det * h.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  rw [eq_inv_of_mul_eq_one_left this, norm_inv]

theorem dual_psi (D : LocalCorrespondence.Ms x) {n r : ℕ} (hr : r < n) (V : x.G n → ℂ) (W' : x.G r → ℂ) (s : ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G r => LocalCorrespondence.ev V (blockShiftPermMatrix n r * upperLeftBlockEmbed n a.val) * W' a * absDetCpow a (s + ((n : ℂ) - r - 1) / 2)) =
      LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 (LocalCorrespondence.partialLongWeylTranslate r (LocalCorrespondence.tilde V)) (LocalCorrespondence.tilde W') (1 / 2 - s) := by
  rw [← unipotentQuotientIntegral_comp_iota D (fun a : x.G r => LocalCorrespondence.ev V (blockShiftPermMatrix n r * upperLeftBlockEmbed n a.val) * W' a * absDetCpow a (s + ((n : ℂ) - r - 1) / 2))]
  unfold LocalCorrespondence.RankinSelbergIntegralLowerRank
  congr 1
  funext h
  have e1 : ∀ u : Fin 0 × Fin r → x.K, LocalCorrespondence.ev (LocalCorrespondence.partialLongWeylTranslate r (LocalCorrespondence.tilde V)) (LocalCorrespondence.blk n h u) =
      LocalCorrespondence.ev V (blockShiftPermMatrix n r * upperLeftBlockEmbed n (iota h).val) := fun u => by
    rw [blk_eq, Mm_of_empty_rows, add_zero, show upperLeftBlockEmbed n h.val = (UpperLeftBlockUnit hr.le h).val from rfl, ev_val]
    exact key_dual hr.le V h
  simp only [e1, int_empty]
  have e2 : LocalCorrespondence.tilde W' h = W' (iota h) := by
    rw [LocalCorrespondence.tilde, ← antidiagonal_mul_eq_submatrix_rev, ← iota_val, ev_val]
  rw [e2]
  have ht : 0 < ‖h.val.det‖ := norm_pos_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero h)
  unfold absDetCpow
  rw [norm_det_iota, Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne), ← Complex.cpow_neg]
  congr 2
  ring

end ArtinGaloisProofs.LocalRankinSelbergIntegrals
