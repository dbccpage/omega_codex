import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.DiscExpansion
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LogDeterminantBound
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.DriftByCompactness
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.GramVolume

open Complex Matrix
open scoped NumberField Real

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {d : ℕ}

def CGain_B (e : Fin d → Mat ℝ n) (U V : Mat ℝ n) : ℝ :=
  ∑ i, ip (U * e i - e i * U) (V * e i - e i * V) -
    ∑ i, ∑ j, ip (e j) (U * e i - e i * U) * ip (e j) (V * e i - e i * V)

def CGain_L (e : Fin d → Mat ℝ n) (Z : Mat ℝ n) : ℝ := ∑ i, ip (e i) (Z * e i - e i * Z)

noncomputable def CGain_W (P Q A B : Mat ℝ n) (w : ℂ) : Mat ℝ n :=
  w.re • P + w.im • Q + (w ^ 2).re • A + (w ^ 2).im • B

theorem matrixInner_add_left (A B C : Mat ℝ n) : ip (A + B) C = ip A C + ip B C := by
  simp only [ip, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
theorem matrixInner_add_right (A B C : Mat ℝ n) : ip A (B + C) = ip A B + ip A C := by
  simp only [ip, Matrix.mul_add, Matrix.trace_add]
theorem matrixInner_smul_left (x : ℝ) (A C : Mat ℝ n) : ip (x • A) C = x * ip A C := by
  simp only [ip, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
theorem matrixInner_smul_right (x : ℝ) (A C : Mat ℝ n) : ip A (x • C) = x * ip A C := by
  simp only [ip, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem CGain_ad_add (U V E : Mat ℝ n) :
    (U + V) * E - E * (U + V) = (U * E - E * U) + (V * E - E * V) := by
  rw [Matrix.add_mul, Matrix.mul_add]; abel
theorem CGain_ad_smul (x : ℝ) (U E : Mat ℝ n) : (x • U) * E - E * (x • U) = x • (U * E - E * U) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem CGain_B_add_left (e : Fin d → Mat ℝ n) (U U' V : Mat ℝ n) :
    CGain_B e (U + U') V = CGain_B e U V + CGain_B e U' V := by
  simp only [CGain_B, CGain_ad_add]
  simp only [matrixInner_add_left, matrixInner_add_right, add_mul,
    Finset.sum_add_distrib]
  ring
theorem CGain_B_add_right (e : Fin d → Mat ℝ n) (U V V' : Mat ℝ n) :
    CGain_B e U (V + V') = CGain_B e U V + CGain_B e U V' := by
  simp only [CGain_B, CGain_ad_add]
  simp only [matrixInner_add_left, matrixInner_add_right, mul_add,
    Finset.sum_add_distrib]
  ring
theorem CGain_B_smul_left (e : Fin d → Mat ℝ n) (x : ℝ) (U V : Mat ℝ n) :
    CGain_B e (x • U) V = x * CGain_B e U V := by
  simp only [CGain_B, CGain_ad_smul, matrixInner_smul_left, matrixInner_smul_right, mul_sub,
    Finset.mul_sum, mul_assoc]
theorem CGain_B_smul_right (e : Fin d → Mat ℝ n) (x : ℝ) (U V : Mat ℝ n) :
    CGain_B e U (x • V) = x * CGain_B e U V := by
  simp only [CGain_B, CGain_ad_smul, matrixInner_smul_left, matrixInner_smul_right, mul_sub,
    Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;>
    (try refine Finset.sum_congr rfl fun _ _ => ?_) <;> ring

theorem frameQuadraticForm_eq_bilin_self (e : Fin d → Mat ℝ n) (U : Mat ℝ n) : AdjointOffFrameNormSq e U = CGain_B e U U := by
  simp only [AdjointOffFrameNormSq, CGain_B, sq]

theorem frameQuadraticForm_smul (e : Fin d → Mat ℝ n) (x : ℝ) (U : Mat ℝ n) :
    AdjointOffFrameNormSq e (x • U) = x ^ 2 * AdjointOffFrameNormSq e U := by
  simp only [frameQuadraticForm_eq_bilin_self, CGain_B_smul_left, CGain_B_smul_right]; ring

theorem CGain_L_add (e : Fin d → Mat ℝ n) (U V : Mat ℝ n) :
    CGain_L e (U + V) = CGain_L e U + CGain_L e V := by
  simp only [CGain_L, CGain_ad_add]
  simp only [matrixInner_add_right, Finset.sum_add_distrib]
theorem CGain_L_smul (e : Fin d → Mat ℝ n) (x : ℝ) (U : Mat ℝ n) :
    CGain_L e (x • U) = x * CGain_L e U := by
  simp only [CGain_L, CGain_ad_smul, matrixInner_smul_right, Finset.mul_sum]

theorem CGain_I_re (w : ℂ) : (I * w).re = -w.im := by simp
theorem CGain_I_im (w : ℂ) : (I * w).im = w.re := by simp
theorem CGain_I_sq_re (w : ℂ) : ((I * w) ^ 2).re = -(w ^ 2).re := by
  rw [mul_pow, I_sq, neg_one_mul, neg_re]
theorem CGain_I_sq_im (w : ℂ) : ((I * w) ^ 2).im = -(w ^ 2).im := by
  rw [mul_pow, I_sq, neg_one_mul, neg_im]

theorem CGain_sum_L (e : Fin d → Mat ℝ n) (P Q A B : Mat ℝ n) (w : ℂ) :
    CGain_L e (CGain_W P Q A B w) + CGain_L e (CGain_W P Q A B (I * w)) +
      CGain_L e (CGain_W P Q A B (I * (I * w))) + CGain_L e (CGain_W P Q A B (I * (I * (I * w))))
      = 0 := by
  simp only [CGain_W, CGain_I_re, CGain_I_im, CGain_I_sq_re, CGain_I_sq_im, CGain_L_add,
    CGain_L_smul]
  ring

theorem sum_frameQuadraticForm_quarter_turns (e : Fin d → Mat ℝ n) (P Q A B : Mat ℝ n) (w : ℂ) :
    AdjointOffFrameNormSq e (CGain_W P Q A B w) + AdjointOffFrameNormSq e (CGain_W P Q A B (I * w)) +
      AdjointOffFrameNormSq e (CGain_W P Q A B (I * (I * w))) + AdjointOffFrameNormSq e (CGain_W P Q A B (I * (I * (I * w))))
      = 2 * (w.re ^ 2 + w.im ^ 2) * (AdjointOffFrameNormSq e P + AdjointOffFrameNormSq e Q) + 4 * AdjointOffFrameNormSq e ((w ^ 2).re • A + (w ^ 2).im • B) := by
  simp only [CGain_W, CGain_I_re, CGain_I_im, CGain_I_sq_re, CGain_I_sq_im, frameQuadraticForm_eq_bilin_self,
    CGain_B_add_left, CGain_B_add_right, CGain_B_smul_left, CGain_B_smul_right]
  ring

theorem CGain_cont_L (e : Fin d → Mat ℝ n) : Continuous (CGain_L e) := by
  unfold CGain_L ip; fun_prop
theorem continuous_frameQuadraticForm (e : Fin d → Mat ℝ n) : Continuous (AdjointOffFrameNormSq e) := by
  unfold AdjointOffFrameNormSq ip; fun_prop
theorem CGain_cont_W (P Q A B : Mat ℝ n) : Continuous (CGain_W P Q A B) := by
  unfold CGain_W; fun_prop

theorem CGain_circle (r t : ℝ) : circleMap 0 r (t + π / 2) = I * circleMap 0 r t := by
  rw [circleMap_zero, circleMap_zero, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  ring

theorem logGramDet_one_of_orthonormal {e : Fin d → Mat ℝ n} (he : Orth e) : uu e 1 = 0 := by
  have h : (of fun i j => ip ((1 : Mat ℝ n) * e i * 1⁻¹) (1 * e j * 1⁻¹)) = 1 := by
    ext i j
    simp only [inv_one, Matrix.mul_one, Matrix.one_mul, of_apply, Matrix.one_apply]
    exact he i j
  simp only [uu, h, Matrix.det_one, Real.log_one, zero_div]

theorem CGain_sym_t (X : Mat ℝ n) : (sym X)ᵀ = sym X := by
  simp only [sym, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem transpose_symplecticForm_mul_sym {X : Mat ℝ (g + g)} (hX : IsInSymplecticLieAlgebra X) : (StandardAlternatingMatrix₂ ℝ g * sym X)ᵀ = StandardAlternatingMatrix₂ ℝ g * sym X := by
  have h1 : Xᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * X = 0 := hX
  have h2 : Xᵀᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * Xᵀ = 0 := hX.transpose
  rw [Matrix.transpose_transpose] at h2
  rw [Matrix.transpose_mul, symplecticForm_transpose, CGain_sym_t]
  simp only [sym, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg]
  rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  module

theorem matrixNorm_sym_le (X : Mat ℝ n) : nm (sym X) ≤ nm X := by
  have h1 := nm_smul (1 / 2 : ℝ) (X + Xᵀ)
  have h2 := nm_add X Xᵀ
  rw [matrixNorm_transpose] at h2
  have h3 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h3] at h1
  unfold sym
  linarith

theorem CGain_mono {b : Fin d → Mat ℝ (g + g)} {k : Mat ℝ (g + g)} {r c c' : ℝ}
    (h : Gain b k r c) (hc : c' ≤ c) : Gain b k r c' := by
  obtain ⟨X, hX, hn, l, hl, hi, ha⟩ := h
  unfold Gain
  exact ⟨X, hX, hn, l, hl, le_trans (mul_le_mul_of_nonneg_left hc (by positivity)) hi, ha⟩

theorem CGain_subAlg {b e : Fin d → Mat ℝ (g + g)} {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k)
    (hmem : ∀ X, k * X * k⁻¹ ∈ lin e ↔ X ∈ lin b) (ha : SubAlg (lin b)) : SubAlg (lin e) := by
  obtain ⟨ha1, ha2⟩ := ha
  have hd : IsUnit k.det := (Matrix.isUnit_iff_isUnit_det k).mp hk.isUnit
  have c1 : ∀ M : Mat ℝ (g + g), k * (k⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  have hback : ∀ Y : Mat ℝ (g + g), k * (k⁻¹ * Y * k) * k⁻¹ = Y := fun Y => by
    simp only [Matrix.mul_assoc, c1, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
  have hin : ∀ Y ∈ lin e, k⁻¹ * Y * k ∈ lin b := fun Y hY => (hmem _).mp (by rw [hback]; exact hY)
  unfold SubAlg
  refine ⟨fun Y hY => ?_, fun Y hY Z hZ => ?_⟩
  · have := (ha1 _ (hin Y hY)).conj hk
    rwa [hback] at this
  · have heq : k⁻¹ * (Y * Z - Z * Y) * k =
        (k⁻¹ * Y * k) * (k⁻¹ * Z * k) - (k⁻¹ * Z * k) * (k⁻¹ * Y * k) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, c1]
    have : k * (k⁻¹ * (Y * Z - Z * Y) * k) * k⁻¹ ∈ lin e := by
      rw [hmem, heq]; exact ha2 _ (hin Y hY) _ (hin Z hZ)
    rwa [hback] at this


theorem CGain_transfer {b e : Fin d → Mat ℝ (g + g)} {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k)
    (hmem : ∀ X, k * X * k⁻¹ ∈ lin e ↔ X ∈ lin b)
    (hmul : ∀ s, IsUnit s → uu b (s * k) = uu b k + uu e s)
    {r c : ℝ} (hG : Gain e 1 r c) : Gain b k r c := by
  obtain ⟨X, hX, hXn, l, hl, hi, ha⟩ := hG
  have hd : IsUnit k.det := (Matrix.isUnit_iff_isUnit_det k).mp hk.isUnit
  have hkk : k * k⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have hkk' : k⁻¹ * k = 1 := Matrix.nonsing_inv_mul _ hd
  have c1 : ∀ M : Mat ℝ (g + g), k * (k⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hkk, Matrix.one_mul]
  have hback : k * (k⁻¹ * X * k) * k⁻¹ = X := by
    simp only [Matrix.mul_assoc, c1, hkk, Matrix.mul_one]
  simp only [inv_one, Matrix.mul_one, Matrix.one_mul] at hXn
  have hu1 : uu e 1 = 0 := by
    have := hmul 1 isUnit_one
    rw [Matrix.one_mul] at this
    linarith
  unfold Gain
  refine ⟨k⁻¹ * X * k, (hmem _).mp (by rw [hback]; exact hX), by rw [hback]; exact hXn, l, hl, hi, ?_⟩
  intro t s hs hsim
  have hcu : IsUnit (cx k) := (hk.map Complex.ofRealHom).isUnit
  have hcd : IsUnit (cx k).det := (Matrix.isUnit_iff_isUnit_det _).mp hcu
  have hsm : circleMap 0 r t • ((cx k)⁻¹ * cx X * cx k) = (cx k)⁻¹ * (circleMap 0 r t • cx X) * cx k := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  have hexp : cx k * NormedSpace.exp (circleMap 0 r t • cx (k⁻¹ * X * k)) =
      NormedSpace.exp (circleMap 0 r t • cx X) * cx k := by
    rw [complexifyMatrix_mul₂, complexifyMatrix_mul₂, complexifyMatrix_inv, hsm, Matrix.exp_conj' _ _ hcu, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hcd, Matrix.one_mul]
  rw [hexp] at hsim
  have h2 := hsim.mul_right (cx k)⁻¹
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hcd, Matrix.mul_one, ← complexifyMatrix_inv, ← complexifyMatrix_mul₂] at h2
  have hcx1 : cx (1 : Mat ℝ (g + g)) = 1 := by
    unfold cx; exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have h3 := ha t (s * k⁻¹) (hs.mul hk.inv) (by rw [hcx1, Matrix.one_mul]; exact h2)
  have h4 := hmul (s * k⁻¹) (hs.mul hk.inv).isUnit
  rw [Matrix.mul_assoc, hkk', Matrix.mul_one] at h4
  linarith

end MumfordTateTateForms
