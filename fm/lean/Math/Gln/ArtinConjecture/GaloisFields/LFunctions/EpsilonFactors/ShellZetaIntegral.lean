import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.WhittakerFunctional
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SphericalIndicator
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShellZetaIntegral
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n e : ℕ}

theorem ratio {d : Fin n → x.Kˣ}
    (hd : ∀ (i : Fin n) (hi : i.val + 1 < n),
      ‖((d i : x.K) / (d ⟨i.val + 1, hi⟩ : x.K))‖ = (x.q : ℝ) ^ e) :
    ∀ (k : ℕ) (h0 : 0 < n) (hk : k < n),
      ‖(d ⟨0, h0⟩ : x.K)‖ = ((x.q : ℝ) ^ e) ^ k * ‖(d ⟨k, hk⟩ : x.K)‖ := by
  intro k
  induction k with
  | zero => intro h0 hk; simp
  | succ k ih =>
    intro h0 hk
    have h := hd ⟨k, by omega⟩ hk
    rw [norm_div, div_eq_iff (norm_ne_zero_iff.2 (Units.ne_zero _))] at h
    rw [ih h0 (by omega), h, pow_succ]
    ring

def pw (h0 : 0 < n) (i : Fin n) : Fin n := if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, h0⟩

theorem blockShiftPermMatrix_one_apply (h0 : 0 < n) (i c : Fin n) :
    (blockShiftPermMatrix n 1 : Matrix (Fin n) (Fin n) x.K) i c = if c = pw h0 i then 1 else 0 := by
  have := i.isLt
  have := c.isLt
  by_cases h : i.val + 1 < n
  · rw [pw, dif_pos h, blockShiftPermMatrix, Matrix.of_apply, if_neg (by omega)]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff]
  · rw [pw, dif_neg h, blockShiftPermMatrix, Matrix.of_apply, if_pos (by omega)]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff]
    dsimp only
    omega

theorem shiftPerm_injective (h0 : 0 < n) {i j : Fin n} (h : pw h0 i = pw h0 j) : i = j := by
  have := i.isLt
  have := j.isLt
  unfold pw at h
  apply Fin.ext
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega

theorem wwG_mul_ulG_last_row (a : Matrix (Fin 1) (Fin 1) x.K) (h0 : 0 < n) (c : Fin n) :
    (blockShiftPermMatrix n 1 * upperLeftBlockEmbed n a : Matrix (Fin n) (Fin n) x.K) ⟨n - 1, by omega⟩ c =
      if c.val = 0 then a 0 0 else 0 := by
  have e : pw h0 ⟨n - 1, by omega⟩ = ⟨0, h0⟩ := dif_neg (by dsimp only; omega)
  rw [mul_apply, Finset.sum_eq_single (⟨0, h0⟩ : Fin n)]
  · rw [blockShiftPermMatrix_one_apply h0, e, if_pos rfl, one_mul, upperLeftBlockEmbed, Matrix.of_apply]
    by_cases hc : c.val = 0
    · rw [dif_pos ⟨by simp, by omega⟩, if_pos hc]
      congr 1
      exact Subsingleton.elim _ _
    · rw [dif_neg (by omega), if_neg hc, if_neg (fun q => hc (congrArg Fin.val q).symm)]
  · intro b _ hb
    rw [blockShiftPermMatrix_one_apply h0, e, if_neg hb, zero_mul]
  · simp

theorem det_upperLeftBlockEmbed_one (a : Matrix (Fin 1) (Fin 1) x.K) (h0 : 0 < n) : (upperLeftBlockEmbed n a).det = a 0 0 := by
  have e : upperLeftBlockEmbed n a = Matrix.diagonal (fun i : Fin n => if i.val = 0 then a 0 0 else 1) := by
    ext i j
    by_cases h : i = j
    · subst h
      by_cases hi : i.val = 0
      · simp [upperLeftBlockEmbed, hi]
      · simp [upperLeftBlockEmbed, hi]
    · have : ¬ (i.val = 0 ∧ j.val = 0) := fun q => h (Fin.ext (q.1.trans q.2.symm))
      simp [upperLeftBlockEmbed, h, this]
  rw [e, det_diagonal, Finset.prod_eq_single (⟨0, h0⟩ : Fin n)]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

theorem norm_det_blockShiftPermMatrix_one (h0 : 0 < n) : ‖(blockShiftPermMatrix n 1 : Matrix (Fin n) (Fin n) x.K).det‖ = 1 := by
  set W : Matrix (Fin n) (Fin n) x.K := blockShiftPermMatrix n 1 with hW
  have o : W * W.transpose = 1 := by
    ext i j
    rw [mul_apply, Finset.sum_eq_single (pw h0 i)]
    · rw [Matrix.transpose_apply, hW, blockShiftPermMatrix_one_apply h0, blockShiftPermMatrix_one_apply h0, if_pos rfl, one_mul, Matrix.one_apply]
      by_cases q : i = j
      · rw [if_pos q, if_pos (congrArg (pw h0) q)]
      · rw [if_neg q, if_neg (fun r => q (shiftPerm_injective h0 r))]
    · intro b _ hb
      rw [hW, blockShiftPermMatrix_one_apply h0, if_neg hb, zero_mul]
    · simp
  have q := congrArg (fun m : Matrix (Fin n) (Fin n) x.K => ‖m.det‖) o
  simp only [det_mul, det_transpose, norm_mul, det_one, norm_one] at q
  nlinarith [norm_nonneg W.det]

theorem shellZ : ShellZSt := by
  intro x n e t a hn ⟨d, ht, hd⟩ ⟨u, z, k, hu, hk, hM⟩
  have h0 : 0 < n := by omega
  let o : Fin n := ⟨0, h0⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  set M : Matrix (Fin n) (Fin n) x.K := blockShiftPermMatrix n 1 * upperLeftBlockEmbed n a.val with hMdef
  set A := (a.val 0 0 : x.K) with hA
  have hr : ‖(d o : x.K)‖ = ((x.q : ℝ) ^ e) ^ (n - 1) * ‖(d l : x.K)‖ := ratio hd _ h0 _
  have hti : (t⁻¹).val = Matrix.diagonal (fun i => (d i : x.K)⁻¹) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [ht, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Units.ne_zero _)
  have ul : ∀ j, u.val l j = if j = l then 1 else 0 := by
    intro j
    by_cases h : j = l
    · subst h; simp [hu.2]
    · rw [if_neg h]
      refine hu.1 ?_
      show j < l
      have := j.isLt
      have : j.val ≠ n - 1 := fun q => h (Fin.ext q)
      show j.val < n - 1
      omega
  have tkt : ∀ (m : Matrix (Fin n) (Fin n) x.K) i j,
      (t.val * m * (t⁻¹).val) i j = (d i : x.K) * m i j * (d j : x.K)⁻¹ := by
    intro m i j
    rw [ht, hti, mul_diagonal, diagonal_mul]
  have hzp : 0 < ‖(z : x.K)‖ := norm_pos_iff.2 z.ne_zero
  have hlp : 0 < ‖(d l : x.K)‖ := norm_pos_iff.2 (Units.ne_zero _)
  have hop : 0 < ‖(d o : x.K)‖ := norm_pos_iff.2 (Units.ne_zero _)
  have hQ : 0 < ((x.q : ℝ) ^ e) ^ (n - 1) := by
    have := ArtinGaloisProofs.SplitUnramifiedVector.q1 x
    positivity
  have e1 : A = (z : x.K) * ((d l : x.K) * k l o * (d o : x.K)⁻¹) := by
    have q1 : M l o = A := (wwG_mul_ulG_last_row _ h0 o).trans (if_pos rfl)
    have q2 := congrFun (congrFun hM l) o
    rw [q1, mul_apply, Finset.sum_eq_single l] at q2
    · rw [ul, if_pos rfl, one_mul, Matrix.smul_apply, tkt, smul_eq_mul] at q2
      exact q2
    · intro b _ hb; simp [ul, hb]
    · simp
  have b1 : ‖A‖ * ((x.q : ℝ) ^ e) ^ (n - 1) ≤ ‖(z : x.K)‖ := by
    rw [e1, norm_mul, norm_mul, norm_mul, norm_inv, hr]
    calc ‖(z : x.K)‖ * (‖(d l : x.K)‖ * ‖k l o‖ * (((x.q : ℝ) ^ e) ^ (n - 1) * ‖(d l : x.K)‖)⁻¹) *
          ((x.q : ℝ) ^ e) ^ (n - 1) = ‖(z : x.K)‖ * ‖k l o‖ := by field_simp
      _ ≤ ‖(z : x.K)‖ := mul_le_of_le_one_right hzp.le (hk.1 l o)
  have hki := ArtinGaloisProofs.SplitUnramifiedVector.IsIntegralUnitMatrix₂.inv (s := k) hk
  have kd : IsUnit k.det := isUnit_iff_ne_zero.2 fun q => by
    have := hk.2
    rw [q, norm_zero] at this
    exact zero_ne_one this
  have hY : M * ((z : x.K)⁻¹ • (t.val * k⁻¹ * (t⁻¹).val)) = u.val := by
    rw [hM]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [inv_mul_cancel₀ z.ne_zero, one_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (t⁻¹).val t.val, Units.inv_mul, Matrix.one_mul,
      ← Matrix.mul_assoc k k⁻¹, mul_nonsing_inv _ kd, Matrix.one_mul, Units.mul_inv, Matrix.mul_one]
  have e2 : 1 = A * ((z : x.K)⁻¹ * ((d o : x.K) * k⁻¹ o l * (d l : x.K)⁻¹)) := by
    have q2 := congrFun (congrFun hY l) l
    rw [ul, if_pos rfl, mul_apply, Finset.sum_eq_single o] at q2
    · rw [hMdef, wwG_mul_ulG_last_row _ h0 o, if_pos rfl, Matrix.smul_apply, tkt, smul_eq_mul] at q2
      exact q2.symm
    · intro b _ hb
      have : b.val ≠ 0 := fun q => hb (Fin.ext q)
      rw [hMdef, wwG_mul_ulG_last_row _ h0 b, if_neg this, zero_mul]
    · simp
  have b2 : ‖(z : x.K)‖ ≤ ‖A‖ * ((x.q : ℝ) ^ e) ^ (n - 1) := by
    have q := congrArg norm e2
    simp only [norm_one, norm_mul, norm_inv, hr] at q
    calc ‖(z : x.K)‖ = ‖(z : x.K)‖ * 1 := (mul_one _).symm
      _ = ‖A‖ * ((x.q : ℝ) ^ e) ^ (n - 1) * ‖k⁻¹ o l‖ := by rw [q]; field_simp
      _ ≤ ‖A‖ * ((x.q : ℝ) ^ e) ^ (n - 1) :=
        mul_le_of_le_one_right (by positivity) (hki.1 o l)
  have hz : ‖A‖ * ((x.q : ℝ) ^ e) ^ (n - 1) = ‖(z : x.K)‖ := le_antisymm b1 b2
  have hdet : ‖A‖ = ‖(z : x.K)‖ ^ n := by
    have q := congrArg (fun m : Matrix (Fin n) (Fin n) x.K => ‖m.det‖) hM
    have du : u.val.det = 1 := by rw [det_of_isUpperTriangular hu.1]; simp [hu.2]
    have dt : ‖t.val.det‖ * ‖((t⁻¹).val).det‖ = 1 := by
      rw [← norm_mul, ← det_mul, Units.mul_inv, det_one, norm_one]
    simp only [hMdef, det_mul, det_smul, norm_mul, norm_det_blockShiftPermMatrix_one h0, det_upperLeftBlockEmbed_one _ h0, du, one_mul,
      norm_pow, Fintype.card_fin, hk.2, mul_one, dt] at q
    exact q
  have hAp : 0 < ‖A‖ := hdet ▸ pow_pos hzp n
  have fin : (‖A‖ * ((x.q : ℝ) ^ e) ^ n) ^ (n - 1) = 1 := by
    rw [← hz, mul_pow] at hdet
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hdet ⊢
    rw [pow_succ ‖A‖] at hdet
    rw [mul_pow, pow_right_comm]
    exact mul_left_cancel₀ hAp.ne' (by linear_combination -hdet)
  have one := (pow_eq_one_iff_of_nonneg (by positivity) (by omega : n - 1 ≠ 0)).1 fin
  rw [← pow_mul] at one
  rw [_root_.zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_left one

end ArtinGaloisProofs.ShellZetaIntegral

theorem ArtinGalois.EllipticWhittakerLocal.e5ShellZ_holds : ArtinGalois.EllipticWhittakerLocal.E5ShellZ := by
  unfold ArtinGalois.EllipticWhittakerLocal.E5ShellZ
  exact ArtinGaloisProofs.ShellZetaIntegral.shellZ
