import Gln.ArtinConjecture.GaloisFields.RealGroups.WhittakerInjectivity.ColumnCoordinates
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.a5_l2c
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}

def mergeE (j : ℕ) (hj : j < N) : (Fin j → ℝ) × (UpperColumnIndex N (j + 1) → ℝ) ≃ᵐ (UpperColumnIndex N j → ℝ) :=
  ((MeasurableEquiv.arrowCongr' (σ1 j hj) (MeasurableEquiv.refl ℝ)).prodCongr
    (MeasurableEquiv.arrowCongr' (σ2 (N := N) j) (MeasurableEquiv.refl ℝ))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperColumnIndex N j => ℝ) (fun t => t.1.1.2.val = j)).symm

theorem mergeE_apply (j : ℕ) (hj : j < N) (p : (Fin j → ℝ) × (UpperColumnIndex N (j + 1) → ℝ)) :
    mergeE j hj p = merge j p.1 p.2 := by
  funext t; rfl

theorem mergeE_mp (j : ℕ) (hj : j < N) :
    MeasurePreserving (mergeE (N := N) j hj) (volume.prod volume) volume := by
  have h := merge_mp (N := N) j hj
  convert h using 1
  funext p; exact mergeE_apply j hj p

def sd (M : Matrix (Fin N) (Fin N) ℂ) : ℂ := ∑ i : Fin N, ∑ k : Fin N, if i.val + 1 = k.val then M i k else 0
def chi (ψ : AddChar ℂ Circle) (M : Matrix (Fin N) (Fin N) ℂ) : ℂ := conj ((ψ (sd M) : ℂ))
def T (x : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := x⁻¹ * x.map conj
def TransportedFunction (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) (x : Matrix (Fin N) (Fin N) ℂ) : ℂ := Φ (T x)
def G (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) (ψ : AddChar ℂ Circle) (j : ℕ) (x : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ y : UpperColumnIndex N j → ℝ, TransportedFunction Φ (UpperColumnUnipotent j y * x) * chi ψ (UpperColumnUnipotent j y)
def InverseNormPower (κ : ℕ) (x : Matrix (Fin N) (Fin N) ℂ) : ℝ := ((max (ArtinGalois.KA.entrywiseNorm (T x)) 1) ^ κ)⁻¹
def UnipotentNormIntegral (κ j : ℕ) (x : Matrix (Fin N) (Fin N) ℂ) : ℝ≥0∞ :=
  ∫⁻ y : UpperColumnIndex N j → ℝ, ENNReal.ofReal (InverseNormPower κ (UpperColumnUnipotent j y * x))
def Q (k : Matrix (Fin N) (Fin N) ℂ) : ℝ := ArtinGalois.KA.entrywiseNorm k * ArtinGalois.KA.entrywiseNorm (k.map conj)⁻¹

theorem sd_add (A B : Matrix (Fin N) (Fin N) ℂ) : sd (A + B) = sd A + sd B := by
  unfold sd; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem sd_one : sd (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  unfold sd; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  split_ifs with h
  · rw [Matrix.one_apply_ne]; intro e; rw [e] at h; omega
  · rfl

theorem chi_add (ψ : AddChar ℂ Circle) (A B : Matrix (Fin N) (Fin N) ℂ) : chi ψ (A + B) = chi ψ A * chi ψ B := by
  unfold chi; rw [sd_add, AddChar.map_add_eq_mul, Circle.coe_mul, map_mul]

theorem chi_one (ψ : AddChar ℂ Circle) : chi ψ (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  unfold chi; rw [sd_one, AddChar.map_zero_eq_one]; simp

theorem char_columnUnipotent (ψ : AddChar ℂ Circle) (j : ℕ) (d : Fin j → ℝ) : chi ψ (uc (N := N) j d) = chi ψ (ImaginaryColumnMatrix (N := N) j d) := by
  rw [uc, chi_add, chi_one, one_mul]

theorem chi_merge (ψ : AddChar ℂ Circle) (j : ℕ) (d : Fin j → ℝ) (y : UpperColumnIndex N (j + 1) → ℝ) :
    chi ψ (UpperColumnUnipotent j (merge j d y)) = chi ψ (UpperColumnUnipotent (j + 1) y) * chi ψ (uc (N := N) j d) := by
  rw [UH_merge_eq_add_Ec, chi_add, char_columnUnipotent]

theorem norm_chi (ψ : AddChar ℂ Circle) (M : Matrix (Fin N) (Fin N) ℂ) : ‖chi ψ M‖ = 1 := by
  unfold chi; rw [Complex.norm_conj]; exact Circle.norm_coe _

theorem superdiagonalSum_columnMatrix (j : ℕ) (hj1 : 1 ≤ j) (hj : j < N) (d : Fin j → ℝ) :
    sd (ImaginaryColumnMatrix (N := N) j d) = Complex.I * (d ⟨j - 1, by omega⟩ : ℂ) := by
  unfold sd
  rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin N)]
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin N)]
    · simp only [ImaginaryColumnMatrix, Matrix.of_apply]
      rw [if_pos (show j - 1 + 1 = j by omega)]
      simp [show j - 1 < j by omega]
    · intro k _ hk
      rw [if_neg]
      intro h; apply hk; ext; simp only at h ⊢; omega
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h
    · simp only [ImaginaryColumnMatrix, Matrix.of_apply]
      rw [dif_neg]
      intro h2; apply hi; ext; simp only; omega
    · rfl
  · simp

theorem Ec_of_empty_column (d : Fin 0 → ℝ) : ImaginaryColumnMatrix (N := N) 0 d = 0 := by
  ext a c; simp [ImaginaryColumnMatrix]

theorem blockTriangular_UH (j : ℕ) (y : UpperColumnIndex N j → ℝ) : (UpperColumnUnipotent j y).BlockTriangular id := by
  intro a c h
  have h' : c < a := h
  rw [UH_apply_eq_ite, if_neg (ne_of_gt h'), dif_neg (fun h2 => lt_asymm h' h2.1)]

theorem det_upperColumnUnipotent (j : ℕ) (y : UpperColumnIndex N j → ℝ) : (UpperColumnUnipotent j y).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (blockTriangular_UH j y)]
  exact Finset.prod_eq_one fun a _ => by rw [UH_apply_eq_ite, if_pos rfl]

theorem isUnit_det_upperColumnUnipotent_mul (j : ℕ) (y : UpperColumnIndex N j → ℝ) {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) :
    IsUnit (UpperColumnUnipotent j y * x).det := by
  rw [Matrix.det_mul, det_upperColumnUnipotent, one_mul]; exact hx

theorem blockTriangular_uc (j : ℕ) (d : Fin j → ℝ) : (uc (N := N) j d).BlockTriangular id := by
  intro a c h
  have h' : c < a := h
  simp only [uc, ImaginaryColumnMatrix, Matrix.add_apply, Matrix.of_apply]
  rw [Matrix.one_apply_ne (ne_of_gt h'), dif_neg]
  · simp
  · intro h2; have := Fin.lt_def.1 h'; omega

theorem det_columnUnipotent (j : ℕ) (d : Fin j → ℝ) : (uc (N := N) j d).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (blockTriangular_uc j d)]
  refine Finset.prod_eq_one fun a _ => ?_
  simp only [uc, ImaginaryColumnMatrix, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply_eq]
  rw [dif_neg]; · simp
  intro h; omega

theorem isUnit_det_columnUnipotent_mul (j : ℕ) (d : Fin j → ℝ) {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) :
    IsUnit (uc j d * x).det := by
  rw [Matrix.det_mul, det_columnUnipotent, one_mul]; exact hx

theorem T_mul (x k : Matrix (Fin N) (Fin N) ℂ) : T (x * k) = k⁻¹ * T x * k.map conj := by
  unfold T; rw [Matrix.mul_inv_rev, Matrix.map_mul]; simp only [Matrix.mul_assoc]

theorem T_S {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) : T x * (T x).map conj = 1 := by
  unfold T
  rw [Matrix.map_mul, ArtinGaloisProofs.a5_l2asm2.map_inv hx, ArtinGaloisProofs.a5_l2asm2.conj_conj_map, Matrix.mul_assoc,
    ← Matrix.mul_assoc (x.map conj), Matrix.mul_nonsing_inv _ (ArtinGaloisProofs.a5_l2asm2.det_conj hx), Matrix.one_mul,
    Matrix.nonsing_inv_mul _ hx]

theorem mnorm_conj (A : Matrix (Fin N) (Fin N) ℂ) : ArtinGalois.KA.entrywiseNorm (A.map conj) = ArtinGalois.KA.entrywiseNorm A := by
  unfold ArtinGalois.KA.entrywiseNorm; simp

theorem one_le_mnorm (hN : 0 < N) {s : Matrix (Fin N) (Fin N) ℂ} (hs : s * s.map conj = 1) :
    1 ≤ ArtinGalois.KA.entrywiseNorm s := by
  have h1 : (1 : ℝ) ≤ ArtinGalois.KA.entrywiseNorm (1 : Matrix (Fin N) (Fin N) ℂ) := by
    unfold ArtinGalois.KA.entrywiseNorm
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ ⟨0, hN⟩))
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ ⟨0, hN⟩))
    simp
  have := ArtinGaloisProofs.a5_l2asm2.mnorm_mul s (s.map conj)
  rw [hs, mnorm_conj] at this
  have h0 := ArtinGaloisProofs.a5_l2asm2.mnorm_nonneg s
  nlinarith

theorem Q_nonneg (k : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ Q k :=
  mul_nonneg (ArtinGaloisProofs.a5_l2asm2.mnorm_nonneg _) (ArtinGaloisProofs.a5_l2asm2.mnorm_nonneg _)

theorem zero_le_Dr (κ : ℕ) (x : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ InverseNormPower κ x :=
  inv_nonneg.2 (pow_nonneg (le_max_of_le_right zero_le_one) κ)

theorem Dr_mul_le (hN : 0 < N) (κ : ℕ) {x k : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) (hk : IsUnit k.det) :
    InverseNormPower κ (x * k) ≤ Q k ^ κ * InverseNormPower κ x := by
  have hxk : IsUnit (x * k).det := by rw [Matrix.det_mul]; exact hx.mul hk
  have h1 := one_le_mnorm hN (T_S hx)
  have h2 := one_le_mnorm hN (T_S hxk)
  have hT : T x = k * T (x * k) * (k.map conj)⁻¹ := by
    rw [T_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hk, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (ArtinGaloisProofs.a5_l2asm2.det_conj hk), Matrix.mul_one]
  have hle : ArtinGalois.KA.entrywiseNorm (T x) ≤ ArtinGalois.KA.entrywiseNorm (T (x * k)) * Q k := by
    calc ArtinGalois.KA.entrywiseNorm (T x) = ArtinGalois.KA.entrywiseNorm (k * T (x * k) * (k.map conj)⁻¹) := by rw [← hT]
      _ ≤ ArtinGalois.KA.entrywiseNorm (k * T (x * k)) * ArtinGalois.KA.entrywiseNorm (k.map conj)⁻¹ := ArtinGaloisProofs.a5_l2asm2.mnorm_mul _ _
      _ ≤ ArtinGalois.KA.entrywiseNorm k * ArtinGalois.KA.entrywiseNorm (T (x * k)) * ArtinGalois.KA.entrywiseNorm (k.map conj)⁻¹ :=
          mul_le_mul_of_nonneg_right (ArtinGaloisProofs.a5_l2asm2.mnorm_mul _ _) (ArtinGaloisProofs.a5_l2asm2.mnorm_nonneg _)
      _ = _ := by unfold Q; ring
  unfold InverseNormPower
  rw [max_eq_left h1, max_eq_left h2]
  have hm : 0 < ArtinGalois.KA.entrywiseNorm (T x) := by linarith
  have hm' : 0 < ArtinGalois.KA.entrywiseNorm (T (x * k)) := by linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hm κ), inv_mul_le_iff₀ (pow_pos hm' κ), ← mul_pow]
  exact pow_le_pow_left₀ hm.le hle κ

theorem norm_transportedFunction_le (hN : 0 < N) (κ : ℕ) {Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {C : ℝ}
    (hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) : ‖TransportedFunction Φ x‖ ≤ max C 0 * InverseNormPower κ x := by
  have h1 := one_le_mnorm hN (T_S hx)
  have := hdec _ (T_S hx)
  unfold TransportedFunction InverseNormPower; rw [max_eq_left h1]
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 (pow_nonneg (by linarith) κ)))

end ArtinGaloisProofs.a5_l2c
