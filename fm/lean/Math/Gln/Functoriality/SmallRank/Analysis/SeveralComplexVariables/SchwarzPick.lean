import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
section
open Metric Set
noncomputable section
namespace UniformisedCompactification.SchwarzPickHalfPlane

def reflectHorizontal (c : ℝ) (w : ℂ) : ℂ := ⟨w.re, 2 * c - w.im⟩

theorem normId (a p : ℂ) : ‖a + (starRingEnd ℂ) p‖ ^ 2 - ‖a - p‖ ^ 2 = 4 * a.re * p.re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

theorem sqRefl (c : ℝ) (u w : ℂ) :
    ‖u - reflectHorizontal c w‖ ^ 2 = (u.re - w.re) ^ 2 + (u.im + w.im - 2 * c) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [reflectHorizontal]
  ring

theorem sqDiff (c : ℝ) (u w : ℂ) :
    ‖u - reflectHorizontal c w‖ ^ 2 - ‖u - w‖ ^ 2 = 4 * (u.im - c) * (w.im - c) := by
  rw [sqRefl, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem imInv {y : ℝ} (hy : 0 < y) {t : ℂ} (ht : ‖t‖ < 1) :
    y < (((2 * y : ℝ) * Complex.I : ℂ) / (1 - t)).im := by
  have h1 : t.re ^ 2 + t.im ^ 2 < 1 := by
    have : ‖t‖ ^ 2 < 1 := by nlinarith [norm_nonneg t]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  have hs : 0 < Complex.normSq (1 - t) := by
    rw [Complex.normSq_apply]
    simp
    nlinarith [sq_nonneg t.im, sq_nonneg t.re]
  rw [Complex.div_im]
  have e : Complex.normSq (1 - t) = (1 - t.re) ^ 2 + t.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  simp
  rw [lt_div_iff₀ hs, e]
  nlinarith

theorem schwarzPick_halfPlane {f : ℂ → ℂ} {c : ℝ} (hf : DifferentiableOn ℂ f {u | c < u.im})
    (hp : ∀ u, c < u.im → 0 < (f u).re) {w u : ℂ} (hw : c < w.im) (hu : c < u.im) :
    ‖f u - f w‖ * ‖u - reflectHorizontal c w‖ ≤ ‖u - w‖ * ‖f u + (starRingEnd ℂ) (f w)‖ := by
  obtain ⟨y, hy⟩ : ∃ y, y = w.im - c := ⟨_, rfl⟩
  have hy0 : 0 < y := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k = ((2 * y : ℝ) * Complex.I : ℂ) := ⟨_, rfl⟩
  have hkw : reflectHorizontal c w + k = w := by
    apply Complex.ext
    · simp [reflectHorizontal, hk]
    · simp [reflectHorizontal, hk, hy]; ring
  have hk0 : k ≠ 0 := by
    rw [hk]
    simp
    exact hy0.ne'
  let φ : ℂ → ℂ := fun t => reflectHorizontal c w + k / (1 - t)
  have him : ∀ t : ℂ, ‖t‖ < 1 → c < (φ t).im := by
    intro t ht
    have := imInv hy0 ht
    simp only [φ, Complex.add_im, hk]
    have e : (reflectHorizontal c w).im = 2 * c - w.im := rfl
    rw [e]
    linarith
  have h1t : ∀ t : ℂ, ‖t‖ < 1 → 1 - t ≠ 0 := by
    intro t ht h
    have : t = 1 := by linear_combination -h
    simp [this] at ht
  obtain ⟨p, hpe⟩ : ∃ p, p = f w := ⟨_, rfl⟩
  have hpp : 0 < p.re := hpe ▸ hp w hw
  let G : ℂ → ℂ := fun t => (f (φ t) - p) / (f (φ t) + (starRingEnd ℂ) p)
  have hden : ∀ t : ℂ, ‖t‖ < 1 → f (φ t) + (starRingEnd ℂ) p ≠ 0 := by
    intro t ht h
    have := congrArg Complex.re h
    simp at this
    have := hp _ (him t ht)
    linarith
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro t ht
    have ht' : ‖t‖ < 1 := by simpa using ht
    have : DifferentiableAt ℂ φ t := by
      have h2 := h1t t ht'
      simp only [φ]
      fun_prop (disch := exact h2)
    exact this.differentiableWithinAt
  have hfφ : DifferentiableOn ℂ (fun t => f (φ t)) (ball 0 1) :=
    hf.comp hφd (fun t ht => him t (by simpa using ht))
  have hd : DifferentiableOn ℂ G (ball 0 1) := by
    apply DifferentiableOn.div
    · exact hfφ.sub (differentiableOn_const _)
    · exact hfφ.add (differentiableOn_const _)
    · exact fun t ht => hden t (by simpa using ht)
  have hm : MapsTo G (ball 0 1) (closedBall 0 1) := by
    intro t ht
    have ht' : ‖t‖ < 1 := by simpa using ht
    have h3 := normId (f (φ t)) p
    have h4 := hp _ (him t ht')
    have h5 : ‖f (φ t) - p‖ ≤ ‖f (φ t) + (starRingEnd ℂ) p‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      nlinarith [mul_pos h4 hpp]
    simp only [mem_closedBall_zero_iff, G, norm_div]
    exact div_le_one_of_le₀ h5 (norm_nonneg _)
  have h0 : G 0 = 0 := by
    have : φ 0 = w := by simp [φ, hkw]
    simp [G, this, hpe]
  have hsq := sqDiff c u w
  have hpos : 0 < 4 * (u.im - c) * (w.im - c) := by
    have := sub_pos.2 hu
    have := sub_pos.2 hw
    positivity
  have hlt : ‖u - w‖ < ‖u - reflectHorizontal c w‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    linarith
  have hub : u - reflectHorizontal c w ≠ 0 := by
    intro h
    rw [h] at hlt
    simp at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  obtain ⟨t, htd⟩ : ∃ t, t = (u - w) / (u - reflectHorizontal c w) := ⟨_, rfl⟩
  have ht : ‖t‖ < 1 := by
    rw [htd, norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)]
    exact hlt
  have hφ : φ t = u := by
    have e1 : 1 - t = k / (u - reflectHorizontal c w) := by
      have e0 : u - w = (u - reflectHorizontal c w) - k := by linear_combination hkw
      rw [htd, e0, sub_div, div_self hub]
      ring
    simp only [φ]
    rw [e1, div_div_cancel₀ hk0]
    ring
  have hS := Complex.norm_le_norm_of_mapsTo_ball hd hm h0 ht
  have hD := hden t ht
  simp only [G, hφ] at hS hD
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hD), htd, norm_div, div_mul_eq_mul_div,
    le_div_iff₀ (norm_pos_iff.2 hub)] at hS
  rw [← hpe]
  exact hS

theorem schwarzPick_halfPlane_bound {f : ℂ → ℂ} {c : ℝ} (hf : DifferentiableOn ℂ f {u | c < u.im})
    (hp : ∀ u, c < u.im → 0 < (f u).re) {w u : ℂ} (h1 : c + 1 ≤ w.im) (h2 : w.im ≤ u.im)
    (h3 : |u.re - w.re| ≤ 1) :
    (f w).re ≤ 5 * (u.im - c) * (f u).re ∧ ‖f u‖ ≤ 6 * (u.im - c) * ‖f w‖ := by
  have hw : c < w.im := by linarith
  have hu : c < u.im := by linarith
  have hS := schwarzPick_halfPlane hf hp hw hu
  obtain ⟨y, hy⟩ : ∃ y, y = u.im - c := ⟨_, rfl⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = w.im - c := ⟨_, rfl⟩
  have hy1 : 1 ≤ y₀ := by linarith
  have hyy : y₀ ≤ y := by linarith
  have hR := hp u hu
  have hP := hp w hw
  obtain ⟨F, hF⟩ : ∃ F, F = f u := ⟨_, rfl⟩
  obtain ⟨p, hpe⟩ : ∃ p, p = f w := ⟨_, rfl⟩
  rw [← hF, ← hpe] at hS
  rw [← hF, ← hpe, ← hy]
  rw [← hF] at hR
  rw [← hpe] at hP
  have hN := normId F p
  have hD := sqDiff c u w
  have hB := sqRefl c u w
  rw [← hy, ← hy₀] at hD
  have hd2 : (u.re - w.re) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have := abs_nonneg (u.re - w.re)
    nlinarith
  have hb5 : ‖u - reflectHorizontal c w‖ ^ 2 ≤ 5 * y ^ 2 := by
    rw [hB]
    have : u.im + w.im - 2 * c = y + y₀ := by rw [hy, hy₀]; ring
    rw [this]
    nlinarith
  have hS2 : ‖F - p‖ ^ 2 * ‖u - reflectHorizontal c w‖ ^ 2 ≤ ‖u - w‖ ^ 2 * ‖F + (starRingEnd ℂ) p‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hS 2
  obtain ⟨B, hBd⟩ : ∃ B, B = ‖F + (starRingEnd ℂ) p‖ := ⟨_, rfl⟩
  rw [← hBd] at hS2 hN
  have hB0 : 0 ≤ B := hBd ▸ norm_nonneg _
  have hy0 : 0 < y := by linarith
  have hk : y * y₀ * B ^ 2 ≤ ‖u - reflectHorizontal c w‖ ^ 2 * (F.re * p.re) := by nlinarith
  have hk2 : y * y₀ * B ^ 2 ≤ 5 * y ^ 2 * (F.re * p.re) :=
    hk.trans (mul_le_mul_of_nonneg_right hb5 (mul_pos hR hP).le)
  have hk3 : B ^ 2 ≤ 5 * y * (F.re * p.re) := by
    have e : y * (y₀ * B ^ 2) ≤ y * (5 * y * (F.re * p.re)) := by nlinarith
    have := le_of_mul_le_mul_left e hy0
    nlinarith [sq_nonneg B]
  have hreB : F.re + p.re ≤ B := by
    have := Complex.re_le_norm (F + (starRingEnd ℂ) p)
    simpa [hBd] using this
  constructor
  · have h5 : p.re * p.re ≤ 5 * y * F.re * p.re := by nlinarith
    exact le_of_mul_le_mul_right h5 hP
  · have h6 : B ≤ 5 * y * p.re := by
      have hBpos : 0 < B := by linarith
      have : B * B ≤ (5 * y * p.re) * B := by nlinarith [mul_pos hy0 hP]
      exact le_of_mul_le_mul_right this hBpos
    have h7 : ‖F‖ ≤ B + ‖p‖ := by
      have e : F = (F + (starRingEnd ℂ) p) - (starRingEnd ℂ) p := by ring
      calc ‖F‖ = ‖(F + (starRingEnd ℂ) p) - (starRingEnd ℂ) p‖ := by rw [← e]
        _ ≤ ‖F + (starRingEnd ℂ) p‖ + ‖(starRingEnd ℂ) p‖ := norm_sub_le _ _
        _ = B + ‖p‖ := by rw [hBd, Complex.norm_conj]
    have h8 := Complex.re_le_norm p
    have hy1' : 1 ≤ y := by linarith
    nlinarith [norm_nonneg p]
end UniformisedCompactification.SchwarzPickHalfPlane
end
end
section
open Matrix
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification.SchwarzPickHalfPlane

abbrev ComplexMatrixTwo₂ : Type := Matrix (Fin 2) (Fin 2) ℂ
abbrev ComplexVectorTwo : Type := Fin 2 → ℂ

def rd (x y : ComplexVectorTwo) : ℝ := (star x ⬝ᵥ y).re
def qf (A : ComplexMatrixTwo₂) (x : ComplexVectorTwo) : ℝ := rd x (A *ᵥ x)

theorem realDot_comm₂ (x y : ComplexVectorTwo) : rd x y = rd y x := by
  simp [rd, dotProduct, Fin.sum_univ_two]; ring
theorem realDot_add_left₂ (x y z : ComplexVectorTwo) : rd (x + y) z = rd x z + rd y z := by
  simp [rd, dotProduct, Fin.sum_univ_two]; ring
theorem realDot_add_right₂ (x y z : ComplexVectorTwo) : rd x (y + z) = rd x y + rd x z := by
  simp [rd, dotProduct, Fin.sum_univ_two]; ring
theorem realDot_neg_right₂ (x y : ComplexVectorTwo) : rd x (-y) = - rd x y := by
  simp [rd, dotProduct, Fin.sum_univ_two]
theorem realDot_conjTranspose_mulVec₂ (M : ComplexMatrixTwo₂) (x y : ComplexVectorTwo) : rd (Mᴴ *ᵥ x) y = rd x (M *ᵥ y) := by
  unfold rd
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

theorem abs_realDot_le₂ (x y : ComplexVectorTwo) : |rd x y| ≤ 2 * ‖x‖ * ‖y‖ := by
  have h : ∀ i, ‖star (x i) * y i‖ ≤ ‖x‖ * ‖y‖ := fun i => by
    rw [norm_mul, norm_star]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
  have e : star x ⬝ᵥ y = star (x 0) * y 0 + star (x 1) * y 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  unfold rd
  rw [e]
  calc _ ≤ ‖star (x 0) * y 0 + star (x 1) * y 1‖ := Complex.abs_re_le_norm _
    _ ≤ ‖star (x 0) * y 0‖ + ‖star (x 1) * y 1‖ := norm_add_le _ _
    _ ≤ 2 * ‖x‖ * ‖y‖ := by linarith [h 0, h 1]

theorem mv_le {M : ComplexMatrixTwo₂} {K : ℝ} (hK : ∀ i j, ‖M i j‖ ≤ K) (x : ComplexVectorTwo) :
    ‖M *ᵥ x‖ ≤ 2 * K * ‖x‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h : ∀ j, ‖M i j * x j‖ ≤ K * ‖x‖ := fun j => by
    rw [norm_mul]
    exact mul_le_mul (hK i j) (norm_le_pi_norm x j) (norm_nonneg _) hK0
  have e : (M *ᵥ x) i = M i 0 * x 0 + M i 1 * x 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  rw [e]
  calc _ ≤ ‖M i 0 * x 0‖ + ‖M i 1 * x 1‖ := norm_add_le _ _
    _ ≤ 2 * K * ‖x‖ := by linarith [h 0, h 1]

theorem hermitian_conjTranspose_splitForm₂ : (Sfm ℂ)ᴴ = Sfm ℂ := by
  simp [Sfm, fromBlocks_conjTranspose]

theorem majorantMatrix_mul_of_isUnit₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (h : ComplexMatrixTwo₂) (hh : IsUnit h.det) :
    majorantMatrix₂ (z * h) = majorantMatrix₂ z := by
  have hh' : IsUnit hᴴ.det := by
    rw [det_conjTranspose]
    exact hh.star
  unfold majorantMatrix₂
  have e1 : (z * h)ᴴ * Sfm ℂ * (z * h) = hᴴ * (zᴴ * Sfm ℂ * z) * h := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  congr 2
  obtain ⟨Bi, hBi⟩ : ∃ Bi, Bi = (zᴴ * Sfm ℂ * z)⁻¹ := ⟨_, rfl⟩
  rw [← hBi]
  calc Sfm ℂ * (z * h) * (h⁻¹ * (Bi * hᴴ⁻¹)) * (hᴴ * zᴴ) * Sfm ℂ
      = Sfm ℂ * z * (h * h⁻¹) * Bi * (hᴴ⁻¹ * hᴴ) * zᴴ * Sfm ℂ := by
        simp only [Matrix.mul_assoc]
    _ = Sfm ℂ * z * Bi * zᴴ * Sfm ℂ := by
        rw [mul_nonsing_inv _ hh, nonsing_inv_mul _ hh']
        simp

theorem majorantNormSq_mul_of_isUnit₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (h : ComplexMatrixTwo₂) (hh : IsUnit h.det) (v : RankFourIndex → ℂ) :
    majorantNormSq₂ (z * h) v = majorantNormSq₂ z v := by
  unfold majorantNormSq₂
  rw [majorantMatrix_mul_of_isUnit₂ z h hh]

theorem majorantNormSq_eq_form_sub (z : Matrix RankFourIndex (Fin 2) ℂ) (v : RankFourIndex → ℂ) :
    majorantNormSq₂ z v = (star v ⬝ᵥ (Sfm ℂ *ᵥ v)).re
      - 2 * (star (zᴴ *ᵥ (Sfm ℂ *ᵥ v)) ⬝ᵥ ((zᴴ * Sfm ℂ * z)⁻¹ *ᵥ (zᴴ *ᵥ (Sfm ℂ *ᵥ v)))).re := by
  obtain ⟨Bi, hBi⟩ : ∃ Bi, Bi = (zᴴ * Sfm ℂ * z)⁻¹ := ⟨_, rfl⟩
  rw [← hBi]
  unfold majorantNormSq₂ majorantMatrix₂
  rw [← hBi, sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, dotProduct_smul]
  have e : star v ⬝ᵥ ((Sfm ℂ * z * Bi * zᴴ * Sfm ℂ) *ᵥ v)
      = star (zᴴ *ᵥ (Sfm ℂ *ᵥ v)) ⬝ᵥ (Bi *ᵥ (zᴴ *ᵥ (Sfm ℂ *ᵥ v))) := by
    rw [star_mulVec, star_mulVec, conjTranspose_conjTranspose, hermitian_conjTranspose_splitForm₂, ← dotProduct_mulVec,
      dotProduct_mulVec]
    simp only [dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
  rw [e]
  simp
end UniformisedCompactification.SchwarzPickHalfPlane
end
end
section
open Matrix
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification.SchwarzPickHalfPlane

def frm (ζ : ComplexMatrixTwo₂) : Matrix RankFourIndex (Fin 2) ℂ := fromRows ζ 1
def negTwiceRealPart₂ (ζ : ComplexMatrixTwo₂) : ComplexMatrixTwo₂ := -(ζ + ζᴴ)

theorem hermitian_negTwiceRealPart_conjTranspose₂ (ζ : ComplexMatrixTwo₂) : (negTwiceRealPart₂ ζ)ᴴ = negTwiceRealPart₂ ζ := by
  simp only [negTwiceRealPart₂, conjTranspose_neg, conjTranspose_add, conjTranspose_conjTranspose]
  rw [add_comm]

theorem splitForm_mulVec_eq_swap (v : RankFourIndex → ℂ) : Sfm ℂ *ᵥ v = Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl) := by
  have := fromBlocks_mulVec (0 : ComplexMatrixTwo₂) (1 : ComplexMatrixTwo₂) (1 : ComplexMatrixTwo₂) (0 : ComplexMatrixTwo₂) v
  simpa [Sfm] using this

theorem w_eq (ζ : ComplexMatrixTwo₂) (v : RankFourIndex → ℂ) :
    (frm ζ)ᴴ *ᵥ (Sfm ℂ *ᵥ v) = (v ∘ Sum.inl) + ζᴴ *ᵥ (v ∘ Sum.inr) := by
  rw [splitForm_mulVec_eq_swap, frm, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mulVec]
  simp [add_comm]

theorem frm_mulVec (ζ : ComplexMatrixTwo₂) (x : ComplexVectorTwo) : frm ζ *ᵥ x = Sum.elim (ζ *ᵥ x) x := by
  simp [frm, fromRows_mulVec]

theorem b_eq (ζ : ComplexMatrixTwo₂) : (frm ζ)ᴴ * Sfm ℂ * frm ζ = -negTwiceRealPart₂ ζ := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have := w_eq ζ (frm ζ *ᵥ Pi.single j 1)
  rw [← mulVec_mulVec, ← mulVec_mulVec, this, frm_mulVec]
  simp [negTwiceRealPart₂, add_comm]
  ext i
  rfl

theorem s_eq (v : RankFourIndex → ℂ) :
    (star v ⬝ᵥ (Sfm ℂ *ᵥ v)).re = 2 * rd (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  rw [splitForm_mulVec_eq_swap]
  simp [rd, dotProduct, Fin.sum_univ_two, Fintype.sum_sum_type]
  ring

theorem exP (ζ : ComplexMatrixTwo₂) (hA : (negTwiceRealPart₂ ζ).PosDef) (v : RankFourIndex → ℂ) :
    ∃ p : ComplexVectorTwo, negTwiceRealPart₂ ζ *ᵥ p = (v ∘ Sum.inl) + ζᴴ *ᵥ (v ∘ Sum.inr) ∧
      majorantNormSq₂ (frm ζ) v = 2 * rd (v ∘ Sum.inl) (v ∘ Sum.inr) + 2 * qf (negTwiceRealPart₂ ζ) p := by
  have hu : IsUnit (negTwiceRealPart₂ ζ).det := (Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit
  obtain ⟨w, hw⟩ : ∃ w, w = (v ∘ Sum.inl) + ζᴴ *ᵥ (v ∘ Sum.inr) := ⟨_, rfl⟩
  refine ⟨(negTwiceRealPart₂ ζ)⁻¹ *ᵥ w, ?_, ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, hw]
  · have hinv : (-negTwiceRealPart₂ ζ)⁻¹ = -(negTwiceRealPart₂ ζ)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [neg_mul_neg, mul_nonsing_inv _ hu]
    have hqf : qf (negTwiceRealPart₂ ζ) ((negTwiceRealPart₂ ζ)⁻¹ *ᵥ w) = rd ((negTwiceRealPart₂ ζ)⁻¹ *ᵥ w) w := by
      unfold qf
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    rw [majorantNormSq_eq_form_sub, s_eq, b_eq, w_eq, ← hw, hqf, hinv, realDot_comm₂ ((negTwiceRealPart₂ ζ)⁻¹ *ᵥ w) w]
    rw [neg_mulVec, dotProduct_neg, Complex.neg_re]
    simp only [rd]
    ring

theorem quadForm_add_of_hermitian₂ (A : ComplexMatrixTwo₂) (hA : Aᴴ = A) (b p : ComplexVectorTwo) :
    qf A (b + p) = qf A b + qf A p + 2 * rd p (A *ᵥ b) := by
  have h := realDot_conjTranspose_mulVec₂ A b p
  rw [hA] at h
  unfold qf
  rw [mulVec_add, realDot_add_left₂, realDot_add_right₂, realDot_add_right₂, ← h, realDot_comm₂ (A *ᵥ b) p]
  ring

theorem majorantNormSq_eq_sum_of_squares (ζ : ComplexMatrixTwo₂) (v : RankFourIndex → ℂ) (p : ComplexVectorTwo)
    (hp : negTwiceRealPart₂ ζ *ᵥ p = (v ∘ Sum.inl) + ζᴴ *ᵥ (v ∘ Sum.inr))
    (hm : majorantNormSq₂ (frm ζ) v = 2 * rd (v ∘ Sum.inl) (v ∘ Sum.inr) + 2 * qf (negTwiceRealPart₂ ζ) p) :
    majorantNormSq₂ (frm ζ) v = qf (negTwiceRealPart₂ ζ) ((v ∘ Sum.inr) + p) + qf (negTwiceRealPart₂ ζ) p := by
  obtain ⟨a, ha⟩ : ∃ a, a = v ∘ Sum.inl := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v ∘ Sum.inr := ⟨_, rfl⟩
  rw [← ha] at hp hm
  rw [← hb] at hp hm ⊢
  have hae : a = negTwiceRealPart₂ ζ *ᵥ p + -(ζᴴ *ᵥ b) := by rw [hp]; abel
  have h1 : rd a b = rd (negTwiceRealPart₂ ζ *ᵥ p) b - rd b (ζ *ᵥ b) := by
    rw [hae, realDot_add_left₂]
    have : rd (-(ζᴴ *ᵥ b)) b = -rd (ζᴴ *ᵥ b) b := by
      rw [realDot_comm₂, realDot_neg_right₂, realDot_comm₂]
    rw [this, realDot_conjTranspose_mulVec₂]
    ring
  have h2 : qf (negTwiceRealPart₂ ζ) b = -2 * rd b (ζ *ᵥ b) := by
    unfold qf negTwiceRealPart₂
    rw [neg_mulVec, add_mulVec, realDot_neg_right₂, realDot_add_right₂, realDot_comm₂ b (ζᴴ *ᵥ b), realDot_conjTranspose_mulVec₂]
    ring
  have h3 : rd (negTwiceRealPart₂ ζ *ᵥ p) b = rd p (negTwiceRealPart₂ ζ *ᵥ b) := by
    have := realDot_conjTranspose_mulVec₂ (negTwiceRealPart₂ ζ) p b
    rwa [hermitian_negTwiceRealPart_conjTranspose₂] at this
  rw [hm, quadForm_add_of_hermitian₂ _ (hermitian_negTwiceRealPart_conjTranspose₂ ζ), h1, h3, h2]
  ring

theorem majorant_norm_two_sided_bound (ζ : ComplexMatrixTwo₂) (L : ℝ) (hL : 1 ≤ L) (hA : (negTwiceRealPart₂ ζ).PosDef) (hz : ∀ i j, ‖ζ i j‖ ≤ L)
    (hq : ∀ x, ‖x‖ ^ 2 ≤ L * qf (negTwiceRealPart₂ ζ) x) (v : RankFourIndex → ℂ) :
    majorantNormSq₂ (frm ζ) v ≤ 76 * L ^ 3 * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ 76 * L ^ 3 * majorantNormSq₂ (frm ζ) v := by
  obtain ⟨p, hp, hm⟩ := exP ζ hA v
  have hs := majorantNormSq_eq_sum_of_squares ζ v p hp hm
  obtain ⟨a, ha⟩ : ∃ a, a = v ∘ Sum.inl := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v ∘ Sum.inr := ⟨_, rfl⟩
  rw [← ha] at hp hm
  rw [← hb] at hp hm hs
  have hL0 : 0 < L := by linarith
  have hav : ‖a‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [ha]; exact norm_le_pi_norm v _
  have hbv : ‖b‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [hb]; exact norm_le_pi_norm v _
  have hzh : ∀ i j, ‖ζᴴ i j‖ ≤ L := fun i j => by
    rw [conjTranspose_apply, norm_star]; exact hz j i
  have hAe : ∀ i j, ‖negTwiceRealPart₂ ζ i j‖ ≤ 2 * L := fun i j => by
    have : negTwiceRealPart₂ ζ i j = -(ζ i j + ζᴴ i j) := rfl
    rw [this, norm_neg]
    linarith [norm_add_le (ζ i j) (ζᴴ i j), hz i j, hzh i j]
  have hzb : ‖ζᴴ *ᵥ b‖ ≤ 2 * L * ‖b‖ := mv_le hzh b
  have hAp : ‖negTwiceRealPart₂ ζ *ᵥ p‖ ≤ 2 * (2 * L) * ‖p‖ := mv_le hAe p
  have hp1 := hq p
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have hn := norm_nonneg v
  constructor
  · obtain ⟨w, hw⟩ : ∃ w, w = a + ζᴴ *ᵥ b := ⟨_, rfl⟩
    have hqp : qf (negTwiceRealPart₂ ζ) p = rd p w := by unfold qf; rw [hp, hw]
    have hr := (abs_le.1 (abs_realDot_le₂ p w)).2
    rw [← hqp] at hr
    have hpw : ‖p‖ ≤ 2 * L * ‖w‖ := by
      by_contra h
      push Not at h
      have h0 : 0 < ‖p‖ := lt_of_le_of_lt (by positivity) h
      have h1 : ‖p‖ * ‖p‖ ≤ (2 * L * ‖w‖) * ‖p‖ := by nlinarith
      linarith [mul_lt_mul_of_pos_right h h0]
    have hwv : ‖w‖ ≤ 3 * L * ‖v‖ := by
      have h1 : ‖w‖ ≤ ‖a‖ + ‖ζᴴ *ᵥ b‖ := hw ▸ norm_add_le _ _
      have h2 : 2 * L * ‖b‖ ≤ 2 * L * ‖v‖ := by gcongr
      nlinarith
    have hw0 := norm_nonneg w
    have hq2 : qf (negTwiceRealPart₂ ζ) p ≤ 36 * L ^ 3 * ‖v‖ ^ 2 := by
      have h2 : 2 * ‖p‖ * ‖w‖ ≤ 2 * (2 * L * ‖w‖) * ‖w‖ := by gcongr
      have h3 : ‖w‖ ^ 2 ≤ (3 * L * ‖v‖) ^ 2 := pow_le_pow_left₀ hw0 hwv 2
      have h4 : 4 * L * ‖w‖ ^ 2 ≤ 4 * L * (3 * L * ‖v‖) ^ 2 := by gcongr
      nlinarith
    have hab := (abs_le.1 (abs_realDot_le₂ a b)).2
    have hab2 : 2 * ‖a‖ * ‖b‖ ≤ 2 * ‖v‖ * ‖v‖ := by gcongr
    have h5 : ‖v‖ ^ 2 ≤ L ^ 3 * ‖v‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hL3
    rw [hm]
    nlinarith
  · obtain ⟨q₁, hq₁⟩ : ∃ q₁, q₁ = qf (negTwiceRealPart₂ ζ) (b + p) := ⟨_, rfl⟩
    obtain ⟨q₂, hq₂⟩ : ∃ q₂, q₂ = qf (negTwiceRealPart₂ ζ) p := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = majorantNormSq₂ (frm ζ) v := ⟨_, rfl⟩
    rw [← hq₁, ← hq₂, ← hM] at hs
    rw [← hM]
    have hb1 := hq (b + p)
    rw [← hq₁] at hb1
    rw [← hq₂] at hp1
    have hq1n : 0 ≤ q₁ := (mul_nonneg_iff_of_pos_left hL0).1 ((sq_nonneg _).trans hb1)
    have hq2n : 0 ≤ q₂ := (mul_nonneg_iff_of_pos_left hL0).1 ((sq_nonneg _).trans hp1)
    have hM0 : 0 ≤ M := by linarith
    have hbb : ‖b‖ ≤ ‖b + p‖ + ‖p‖ := by
      have e : b = (b + p) - p := by abel
      calc ‖b‖ = ‖(b + p) - p‖ := by rw [← e]
        _ ≤ _ := norm_sub_le _ _
    have hb2 : ‖b‖ ^ 2 ≤ 2 * L * M := by
      have h1 : ‖b‖ ^ 2 ≤ (‖b + p‖ + ‖p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbb 2
      nlinarith [sq_nonneg (‖b + p‖ - ‖p‖)]
    have hp2 : ‖p‖ ^ 2 ≤ L * M := by nlinarith
    have haa : ‖a‖ ≤ 4 * L * ‖p‖ + 2 * L * ‖b‖ := by
      have e : a = negTwiceRealPart₂ ζ *ᵥ p - ζᴴ *ᵥ b := by rw [hp]; abel
      calc ‖a‖ = ‖negTwiceRealPart₂ ζ *ᵥ p - ζᴴ *ᵥ b‖ := by rw [← e]
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have ha2 : ‖a‖ ^ 2 ≤ 48 * L ^ 3 * M := by
      have h1 : ‖a‖ ^ 2 ≤ (4 * L * ‖p‖ + 2 * L * ‖b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) haa 2
      have h2 : (4 * L * ‖p‖ + 2 * L * ‖b‖) ^ 2 ≤ L ^ 2 * (32 * ‖p‖ ^ 2 + 8 * ‖b‖ ^ 2) := by
        nlinarith [sq_nonneg (L * (4 * ‖p‖ - 2 * ‖b‖))]
      have h3 : L ^ 2 * (32 * ‖p‖ ^ 2 + 8 * ‖b‖ ^ 2) ≤ L ^ 2 * (32 * (L * M) + 8 * (2 * L * M)) := by
        gcongr
      nlinarith
    have hb3 : ‖b‖ ^ 2 ≤ 76 * L ^ 3 * M := by
      have : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
      nlinarith
    have ha3 : ‖a‖ ^ 2 ≤ 76 * L ^ 3 * M := by
      have : 0 ≤ L ^ 3 * M := by positivity
      nlinarith
    have hv : ‖v‖ ≤ max ‖a‖ ‖b‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
      rintro (i | i)
      · have : ‖v (Sum.inl i)‖ ≤ ‖a‖ := by
          have e : a i = v (Sum.inl i) := by rw [ha]; rfl
          rw [← e]
          exact norm_le_pi_norm a i
        exact this.trans (le_max_left _ _)
      · have : ‖v (Sum.inr i)‖ ≤ ‖b‖ := by
          have e : b i = v (Sum.inr i) := by rw [hb]; rfl
          rw [← e]
          exact norm_le_pi_norm b i
        exact this.trans (le_max_right _ _)
    rcases le_total ‖a‖ ‖b‖ with h | h
    · rw [max_eq_right h] at hv
      exact (pow_le_pow_left₀ hn hv 2).trans hb3
    · rw [max_eq_left h] at hv
      exact (pow_le_pow_left₀ hn hv 2).trans ha3
end UniformisedCompactification.SchwarzPickHalfPlane
end
end
section
open Matrix
open scoped ComplexOrder
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification.SchwarzPickHalfPlane

theorem quadForm_real_smul₂ (A : ComplexMatrixTwo₂) (t : ℝ) (x : ComplexVectorTwo) : qf A ((t : ℂ) • x) = t ^ 2 * qf A x := by
  simp only [qf, rd, mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]
  simp
  ring

theorem posLow (A : ComplexMatrixTwo₂) (hA : A.PosDef) : ∃ K : ℝ, 0 < K ∧ ∀ x, ‖x‖ ^ 2 ≤ K * qf A x := by
  have hc : Continuous fun x : ComplexVectorTwo => qf A x := by
    simp only [qf, rd, dotProduct, mulVec, Fin.sum_univ_two]
    simp only [Pi.star_apply]
    fun_prop
  have hS : IsCompact (Metric.sphere (0 : ComplexVectorTwo) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : ComplexVectorTwo) 1).Nonempty := (NormedSpace.sphere_nonempty).2 zero_le_one
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
  have hx₀n : ‖x₀‖ = 1 := by simpa using hx₀
  have hx₀0 : x₀ ≠ 0 := fun h => by simp [h] at hx₀n
  have hm : 0 < qf A x₀ := hA.re_dotProduct_pos hx₀0
  refine ⟨(qf A x₀)⁻¹, inv_pos.2 hm, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, qf, rd]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere (0 : ComplexVectorTwo) 1 := by
    simp [norm_smul, hn.ne']
  have h2 := hmin h1
  simp only [Set.mem_ofPred_eq, quadForm_real_smul₂] at h2
  rw [← div_eq_inv_mul, le_div_iff₀ hm]
  rw [inv_pow] at h2
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h2
  linarith

def hq (ζ : ComplexMatrixTwo₂) (x : ComplexVectorTwo) : ℂ := star x ⬝ᵥ (ζ *ᵥ x)

def sQ (ζ : ComplexMatrixTwo₂) : ℝ :=
  ‖hq ζ ![1, 0]‖ + ‖hq ζ ![0, 1]‖ + ‖hq ζ ![1, 1]‖ + ‖hq ζ ![1, Complex.I]‖

theorem norm_polarisation_le_two_mul_sum (q₁ q₂ q₃ q₄ t : ℂ) (ht : ‖t‖ = 1) :
    ‖q₃ - q₁ - q₂ - t * (q₄ - q₁ - q₂)‖ ≤ 2 * (‖q₁‖ + ‖q₂‖ + ‖q₃‖ + ‖q₄‖) := by
  have h1 := norm_sub_le (q₃ - q₁ - q₂) (t * (q₄ - q₁ - q₂))
  have h2 := norm_sub_le (q₃ - q₁) q₂
  have h3 := norm_sub_le q₃ q₁
  have h4 := norm_sub_le (q₄ - q₁) q₂
  have h5 := norm_sub_le q₄ q₁
  rw [norm_mul, ht, one_mul] at h1
  linarith [norm_nonneg q₁, norm_nonneg q₂, norm_nonneg q₃, norm_nonneg q₄]

theorem polar (ζ : ComplexMatrixTwo₂) (i j : Fin 2) : ‖ζ i j‖ ≤ sQ ζ := by
  have e1 : hq ζ ![1, 0] = ζ 0 0 := by simp [hq, dotProduct, mulVec, Fin.sum_univ_two]
  have e2 : hq ζ ![0, 1] = ζ 1 1 := by simp [hq, dotProduct, mulVec, Fin.sum_univ_two]
  have e3 : hq ζ ![1, 1] = ζ 0 0 + ζ 0 1 + ζ 1 0 + ζ 1 1 := by
    simp [hq, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have e4 : hq ζ ![1, Complex.I] = ζ 0 0 + Complex.I * ζ 0 1 - Complex.I * ζ 1 0 + ζ 1 1 := by
    simp [hq, dotProduct, mulVec, Fin.sum_univ_two]
    linear_combination (-ζ 1 1) * Complex.I_sq
  have n1 := norm_nonneg (hq ζ ![1, 0])
  have n2 := norm_nonneg (hq ζ ![0, 1])
  have n3 := norm_nonneg (hq ζ ![1, 1])
  have n4 := norm_nonneg (hq ζ ![1, Complex.I])
  have t1 := norm_polarisation_le_two_mul_sum (hq ζ ![1, 0]) (hq ζ ![0, 1]) (hq ζ ![1, 1]) (hq ζ ![1, Complex.I]) Complex.I
    (by simp)
  have t2 := norm_polarisation_le_two_mul_sum (hq ζ ![1, 0]) (hq ζ ![0, 1]) (hq ζ ![1, 1]) (hq ζ ![1, Complex.I]) (-Complex.I)
    (by simp)
  have f1 : hq ζ ![1, 1] - hq ζ ![1, 0] - hq ζ ![0, 1]
      - Complex.I * (hq ζ ![1, Complex.I] - hq ζ ![1, 0] - hq ζ ![0, 1]) = 2 * ζ 0 1 := by
    rw [e1, e2, e3, e4]
    linear_combination (ζ 1 0 - ζ 0 1) * Complex.I_sq
  have f2 : hq ζ ![1, 1] - hq ζ ![1, 0] - hq ζ ![0, 1]
      - (-Complex.I) * (hq ζ ![1, Complex.I] - hq ζ ![1, 0] - hq ζ ![0, 1]) = 2 * ζ 1 0 := by
    rw [e1, e2, e3, e4]
    linear_combination (ζ 0 1 - ζ 1 0) * Complex.I_sq
  rw [f1, norm_mul] at t1
  rw [f2, norm_mul] at t2
  simp only [Complex.norm_ofNat] at t1 t2
  unfold sQ
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    rw [← e1]
    linarith
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    linarith
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    linarith
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    rw [← e2]
    linarith

theorem quadForm_negTwiceRealPart₂ (ζ : ComplexMatrixTwo₂) (x : ComplexVectorTwo) : qf (negTwiceRealPart₂ ζ) x = -2 * (hq ζ x).re := by
  have e : rd x (ζ *ᵥ x) = (hq ζ x).re := rfl
  unfold qf negTwiceRealPart₂
  rw [neg_mulVec, add_mulVec, realDot_neg_right₂, realDot_add_right₂, realDot_comm₂ x (ζᴴ *ᵥ x), realDot_conjTranspose_mulVec₂, e]
  ring

theorem det_unit (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    IsUnit z.toRows₂.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hzx : z *ᵥ x = Sum.elim (z.toRows₁ *ᵥ x) 0 := by
    conv_lhs => rw [← fromRows_toRows z]
    rw [fromRows_mulVec, hx]
  have key : star x ⬝ᵥ ((-(zᴴ * Sfm ℂ * z)) *ᵥ x) = 0 := by
    rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec,
      ← star_mulVec, hzx, splitForm_mulVec_eq_swap]
    simp [dotProduct, Fintype.sum_sum_type]
  exact (hz.dotProduct_mulVec_pos hx0).ne' key

def frameNormalForm₃ (z : Matrix RankFourIndex (Fin 2) ℂ) : ComplexMatrixTwo₂ := z.toRows₁ * z.toRows₂⁻¹

theorem frm_dec (z : Matrix RankFourIndex (Fin 2) ℂ) (h : IsUnit z.toRows₂.det) :
    frm (frameNormalForm₃ z) * z.toRows₂ = z := by
  unfold frm frameNormalForm₃
  rw [fromRows_mul, Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one, Matrix.one_mul,
    fromRows_toRows]

theorem negTwiceRealPart_frameNormalForm_posDef₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    (negTwiceRealPart₂ (frameNormalForm₃ z)).PosDef := by
  have hu := det_unit z hz
  obtain ⟨h, hh⟩ : ∃ h, h = z.toRows₂ := ⟨_, rfl⟩
  rw [← hh] at hu
  have hd : frm (frameNormalForm₃ z) * h = z := hh ▸ frm_dec z (hh ▸ hu)
  have e : -(zᴴ * Sfm ℂ * z) = hᴴ * negTwiceRealPart₂ (frameNormalForm₃ z) * h := by
    conv_lhs => rw [← hd]
    have := b_eq (frameNormalForm₃ z)
    rw [conjTranspose_mul]
    calc _ = -(hᴴ * ((frm (frameNormalForm₃ z))ᴴ * Sfm ℂ * frm (frameNormalForm₃ z)) * h) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [this]; simp
  rw [e] at hz
  have hinj : Function.Injective (h⁻¹).mulVec := by
    apply Matrix.mulVec_injective_of_isUnit
    exact (Matrix.isUnit_nonsing_inv_iff).2 ((Matrix.isUnit_iff_isUnit_det _).2 hu)
  have := hz.conjTranspose_mul_mul_same hinj
  have hc : (h⁻¹)ᴴ * hᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv _ hu]
    simp
  have e2 : (h⁻¹)ᴴ * (hᴴ * negTwiceRealPart₂ (frameNormalForm₃ z) * h) * h⁻¹ = negTwiceRealPart₂ (frameNormalForm₃ z) := by
    calc _ = ((h⁻¹)ᴴ * hᴴ) * negTwiceRealPart₂ (frameNormalForm₃ z) * (h * h⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc, mul_nonsing_inv _ hu]; simp
  rwa [e2] at this
end UniformisedCompactification.SchwarzPickHalfPlane
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification.SchwarzPickHalfPlane

theorem differentiableOn_frameNormalForm_entry {Z : ℂ → Matrix RankFourIndex (Fin 2) ℂ} {H : Set ℂ}
    (hd : ∀ i j, DifferentiableOn ℂ (fun u => Z u i j) H)
    (hu : ∀ u ∈ H, IsUnit (Z u).toRows₂.det) (i j : Fin 2) :
    DifferentiableOn ℂ (fun u => frameNormalForm₃ (Z u) i j) H := by
  have hdet : DifferentiableOn ℂ (fun u => (Z u).toRows₂.det) H := by
    simp only [det_fin_two, toRows₂_apply]
    exact ((hd _ _).mul (hd _ _)).sub ((hd _ _).mul (hd _ _))
  have hinv : ∀ k l, DifferentiableOn ℂ (fun u => ((Z u).toRows₂)⁻¹ k l) H := by
    intro k l
    have hadj : DifferentiableOn ℂ (fun u => ((Z u).toRows₂).adjugate k l) H := by
      simp only [adjugate_fin_two, toRows₂_apply]
      fin_cases k <;> fin_cases l <;> simp <;> exact hd _ _
    have e : ∀ u ∈ H, ((Z u).toRows₂)⁻¹ k l = ((Z u).toRows₂).adjugate k l / (Z u).toRows₂.det := by
      intro u hU
      rw [inv_def, Ring.inverse_eq_inv']
      simp [div_eq_inv_mul]
    refine DifferentiableOn.congr (hadj.div hdet fun u hU => (hu u hU).ne_zero) e
  have e : ∀ u, frameNormalForm₃ (Z u) i j = Z u (Sum.inl i) 0 * ((Z u).toRows₂)⁻¹ 0 j
      + Z u (Sum.inl i) 1 * ((Z u).toRows₂)⁻¹ 1 j := by
    intro u
    simp [frameNormalForm₃, mul_apply, Fin.sum_univ_two]
  simp only [e]
  exact ((hd _ _).mul (hinv _ _)).add ((hd _ _).mul (hinv _ _))

theorem hq_diff {ζ : ℂ → ComplexMatrixTwo₂} {H : Set ℂ} (hd : ∀ i j, DifferentiableOn ℂ (fun u => ζ u i j) H)
    (x : ComplexVectorTwo) : DifferentiableOn ℂ (fun u => hq (ζ u) x) H := by
  simp only [hq, dotProduct, mulVec, Fin.sum_univ_two]
  exact ((((hd _ _).mul (differentiableOn_const _)).add
      ((hd _ _).mul (differentiableOn_const _))).const_mul _).add
    ((((hd _ _).mul (differentiableOn_const _)).add
      ((hd _ _).mul (differentiableOn_const _))).const_mul _)

theorem localBd {Z : ℂ → Matrix RankFourIndex (Fin 2) ℂ} {c : ℝ}
    (hd : ∀ i j, DifferentiableOn ℂ (fun u => Z u i j) {u | c < u.im})
    (hn : ∀ u, c < u.im → (-((Z u)ᴴ * Sfm ℂ * Z u)).PosDef) {w : ℂ} (hw : c + 1 ≤ w.im) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ u : ℂ, w.im ≤ u.im → |u.re - w.re| ≤ 1 → ∀ v : RankFourIndex → ℂ,
      majorantNormSq₂ (Z u) v ≤ D * (u.im - c) ^ 3 * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ D * (u.im - c) ^ 3 * majorantNormSq₂ (Z u) v := by
  have hw0 : c < w.im := by linarith
  have hun : ∀ u ∈ {u : ℂ | c < u.im}, IsUnit (Z u).toRows₂.det := fun u hU => det_unit _ (hn u hU)
  have hζ := differentiableOn_frameNormalForm_entry hd hun
  have hpos : ∀ u, c < u.im → (negTwiceRealPart₂ (frameNormalForm₃ (Z u))).PosDef := fun u hU => negTwiceRealPart_frameNormalForm_posDef₂ _ (hn u hU)
  have hsc : ∀ x : ComplexVectorTwo, x ≠ 0 → ∀ u : ℂ, w.im ≤ u.im → |u.re - w.re| ≤ 1 →
      qf (negTwiceRealPart₂ (frameNormalForm₃ (Z w))) x ≤ 5 * (u.im - c) * qf (negTwiceRealPart₂ (frameNormalForm₃ (Z u))) x ∧
      ‖hq (frameNormalForm₃ (Z u)) x‖ ≤ 6 * (u.im - c) * ‖hq (frameNormalForm₃ (Z w)) x‖ := by
    intro x hx u h2 h3
    have hf : DifferentiableOn ℂ (fun u => -hq (frameNormalForm₃ (Z u)) x) {u | c < u.im} :=
      (hq_diff hζ x).neg
    have hp : ∀ u, c < u.im → 0 < (-hq (frameNormalForm₃ (Z u)) x).re := by
      intro u hU
      have h := (hpos u hU).re_dotProduct_pos hx
      have e : qf (negTwiceRealPart₂ (frameNormalForm₃ (Z u))) x = -2 * (hq (frameNormalForm₃ (Z u)) x).re := quadForm_negTwiceRealPart₂ _ _
      have h' : 0 < qf (negTwiceRealPart₂ (frameNormalForm₃ (Z u))) x := h
      rw [Complex.neg_re]
      linarith
    obtain ⟨s1, s2⟩ := schwarzPick_halfPlane_bound hf hp hw h2 h3
    simp only [norm_neg, Complex.neg_re] at s1 s2
    refine ⟨?_, s2⟩
    rw [quadForm_negTwiceRealPart₂, quadForm_negTwiceRealPart₂]
    linarith
  obtain ⟨K, hK0, hK⟩ := posLow _ (hpos w hw0)
  obtain ⟨T, hT⟩ : ∃ T, T = sQ (frameNormalForm₃ (Z w)) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]; unfold sQ; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + 6 * T + 5 * K := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  refine ⟨76 * B ^ 3, ?_, fun u h2 h3 v => ?_⟩
  · have : 1 ≤ B ^ 3 := one_le_pow₀ hB1
    linarith
  have hu0 : c < u.im := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = u.im - c := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by linarith
  have hL1 : 1 ≤ B * y := one_le_mul_of_one_le_of_one_le hB1 hy1
  have hz : ∀ i j, ‖frameNormalForm₃ (Z u) i j‖ ≤ B * y := by
    intro i j
    refine (polar _ i j).trans ?_
    have t : ∀ x : ComplexVectorTwo, x ≠ 0 → ‖hq (frameNormalForm₃ (Z u)) x‖ ≤ 6 * y * ‖hq (frameNormalForm₃ (Z w)) x‖ := fun x hx => by
      rw [hy]
      exact (hsc x hx u h2 h3).2
    have n1 : (![1, 0] : ComplexVectorTwo) ≠ 0 := fun h => by simpa using congrFun h 0
    have n2 : (![0, 1] : ComplexVectorTwo) ≠ 0 := fun h => by simpa using congrFun h 1
    have n3 : (![1, 1] : ComplexVectorTwo) ≠ 0 := fun h => by simpa using congrFun h 0
    have n4 : (![1, Complex.I] : ComplexVectorTwo) ≠ 0 := fun h => by simpa using congrFun h 0
    have t1 : sQ (frameNormalForm₃ (Z u)) ≤ 6 * y * T := by
      rw [hT]
      unfold sQ
      linarith [t _ n1, t _ n2, t _ n3, t _ n4]
    have : 6 * y * T ≤ B * y := by
      rw [hB]
      nlinarith [mul_pos hK0 (by linarith : (0 : ℝ) < y)]
    linarith
  have hq' : ∀ x, ‖x‖ ^ 2 ≤ B * y * qf (negTwiceRealPart₂ (frameNormalForm₃ (Z u))) x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, qf, rd]
    have h1 := hK x
    have h2' := (hsc x hx u h2 h3).1
    rw [← hy] at h2'
    have hq0 : 0 < qf (negTwiceRealPart₂ (frameNormalForm₃ (Z u))) x := (hpos u hu0).re_dotProduct_pos hx
    have h3' : K * qf (negTwiceRealPart₂ (frameNormalForm₃ (Z w))) x ≤ K * (5 * y * qf (negTwiceRealPart₂ (frameNormalForm₃ (Z u))) x) := by gcongr
    have h4 : 5 * K ≤ B := by rw [hB]; linarith
    have h5 : 5 * K * (y * qf (negTwiceRealPart₂ (frameNormalForm₃ (Z u))) x) ≤ B * (y * qf (negTwiceRealPart₂ (frameNormalForm₃ (Z u))) x) := by
      gcongr
    nlinarith
  have hdec := frm_dec (Z u) (hun u hu0)
  have hmaj : majorantNormSq₂ (Z u) v = majorantNormSq₂ (frm (frameNormalForm₃ (Z u))) v := by
    conv_lhs => rw [← hdec]
    exact majorantNormSq_mul_of_isUnit₂ _ _ (hun u hu0) v
  have := majorant_norm_two_sided_bound (frameNormalForm₃ (Z u)) (B * y) hL1 (hpos u hu0) hz hq' v
  rw [hmaj, ← hy]
  have e : 76 * (B * y) ^ 3 = 76 * B ^ 3 * y ^ 3 := by ring
  rwa [e] at this

theorem placeCmp {Z : ℂ → Matrix RankFourIndex (Fin 2) ℂ} {c : ℝ}
    (hd : ∀ i j, DifferentiableOn ℂ (fun u => Z u i j) {u | c < u.im})
    (hn : ∀ u, c < u.im → (-((Z u)ᴴ * Sfm ℂ * Z u)).PosDef) {w : ℂ} (hw : c + 1 ≤ w.im) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ u : ℂ, w.im ≤ u.im → |u.re - w.re| ≤ 1 → ∀ v : RankFourIndex → ℂ,
      0 ≤ majorantNormSq₂ (Z u) v ∧ 0 ≤ majorantNormSq₂ (Z w) v ∧ majorantNormSq₂ (Z u) v ≤ E * (u.im - c) ^ 3 * majorantNormSq₂ (Z w) v ∧
        majorantNormSq₂ (Z w) v ≤ E * (u.im - c) ^ 3 * majorantNormSq₂ (Z u) v := by
  obtain ⟨D, hD1, hD⟩ := localBd hd hn hw
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = w.im - c := ⟨_, rfl⟩
  have hy₁ : 1 ≤ y₀ := by linarith
  have hy₃ : 1 ≤ y₀ ^ 3 := one_le_pow₀ hy₁
  refine ⟨D * D * y₀ ^ 3, ?_, fun u h2 h3 v => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 hD1) hy₃
  obtain ⟨y, hy⟩ : ∃ y, y = u.im - c := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by linarith
  have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy1
  obtain ⟨a1, a2⟩ := hD u h2 h3 v
  obtain ⟨b1, b2⟩ := hD w le_rfl (by simp) v
  rw [← hy] at a1 a2 ⊢
  rw [← hy₀] at b1 b2
  have hP : 0 < D * y ^ 3 := by positivity
  have hP₀ : 0 < D * y₀ ^ 3 := by positivity
  have m1 : 0 ≤ majorantNormSq₂ (Z u) v := (mul_nonneg_iff_of_pos_left hP).1 ((sq_nonneg _).trans a2)
  have m2 : 0 ≤ majorantNormSq₂ (Z w) v := (mul_nonneg_iff_of_pos_left hP₀).1 ((sq_nonneg _).trans b2)
  refine ⟨m1, m2, ?_, ?_⟩
  · calc majorantNormSq₂ (Z u) v ≤ D * y ^ 3 * ‖v‖ ^ 2 := a1
      _ ≤ D * y ^ 3 * (D * y₀ ^ 3 * majorantNormSq₂ (Z w) v) := by gcongr
      _ = _ := by ring
  · calc majorantNormSq₂ (Z w) v ≤ D * y₀ ^ 3 * ‖v‖ ^ 2 := b1
      _ ≤ D * y₀ ^ 3 * (D * y ^ 3 * majorantNormSq₂ (Z u) v) := by gcongr
      _ = _ := by ring

section Entries
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F]

def frameEntryCLM₂ (w : InfinitePlace F) (i : RankFourIndex) (j : Fin 2) : Frame₃ F →L[ℂ] ℂ :=
  { toFun := fun Z => Z w i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by fun_prop }

theorem differentiableOn_frame_entry₂ {Zf : ℂ → Frame₃ F} {s : Set ℂ} (h : DifferentiableOn ℂ Zf s) (w : InfinitePlace F)
    (i : RankFourIndex) (j : Fin 2) : DifferentiableOn ℂ (fun u => Zf u w i j) s := by
  intro u hu
  exact ((frameEntryCLM₂ w i j).differentiableAt).comp_differentiableWithinAt u (h u hu)
end Entries

end UniformisedCompactification.SchwarzPickHalfPlane

namespace UniformisedCompactification

theorem majorant_polynomial_along_disc (F : Type) [Field F] [NumberField F] [IsCMField F] : MajorantGrowthAlongDisc F := by
  refine ⟨3 * Fintype.card (InfinitePlace F), fun Zf c hd hn u₀ hu₀ => ?_⟩
  have hp := fun pl : InfinitePlace F => SchwarzPickHalfPlane.placeCmp (Z := fun u => Zf u pl) (c := c)
    (fun i j => SchwarzPickHalfPlane.differentiableOn_frame_entry₂ hd pl i j) (fun u hu => hn u hu pl) hu₀
  choose E hE1 hE using hp
  have hC : 0 < ∏ pl, E pl := Finset.prod_pos fun pl _ => by linarith [hE1 pl]
  refine ⟨∏ pl, E pl, hC, fun u h2 h3 v => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = u.im - c := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have key : ∀ m m₀ : InfinitePlace F → ℝ, (∀ pl, 0 ≤ m pl) →
      (∀ pl, m pl ≤ E pl * y ^ 3 * m₀ pl) →
      ∏ pl, m pl ≤ (∏ pl, E pl) * y ^ (3 * Fintype.card (InfinitePlace F)) * ∏ pl, m₀ pl := by
    intro m m₀ h0 h1
    calc ∏ pl, m pl ≤ ∏ pl, E pl * y ^ 3 * m₀ pl :=
          Finset.prod_le_prod₀ (fun pl _ => h0 pl) (fun pl _ => h1 pl)
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, pow_mul,
            Finset.card_univ]
  have hE' := fun pl => hE pl u h2 h3 fun i => pl.embedding (v i)
  rw [← hy]
  simp only [← hy] at hE'
  have up := key (fun pl => majorantNormSq₂ (Zf u pl) fun i => pl.embedding (v i))
    (fun pl => majorantNormSq₂ (Zf u₀ pl) fun i => pl.embedding (v i))
    (fun pl => (hE' pl).1) (fun pl => (hE' pl).2.2.1)
  have lo := key (fun pl => majorantNormSq₂ (Zf u₀ pl) fun i => pl.embedding (v i))
    (fun pl => majorantNormSq₂ (Zf u pl) fun i => pl.embedding (v i))
    (fun pl => (hE' pl).2.1) (fun pl => (hE' pl).2.2.2)
  refine ⟨?_, up⟩
  have hP : 0 < (∏ pl, E pl) * y ^ (3 * Fintype.card (InfinitePlace F)) := by positivity
  rw [_root_.zpow_neg, zpow_natCast, ← mul_inv, inv_mul_le_iff₀ hP]
  exact lo
end UniformisedCompactification
end
end
