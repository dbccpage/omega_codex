import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.EpsteinSummability
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.SchwarzPick
section
open Complex Set
noncomputable section
namespace UniformisedCompactification
namespace MonodromySignMean

theorem mean_const (g : ℂ → ℂ) (c : ℝ) (hg : DifferentiableOn ℂ g {u | c < u.im})
    (hp : ∀ u : ℂ, c < u.im → g (u + 1) = g u) {y₁ y₂ : ℝ} (h₁ : c < y₁) (h₂ : c < y₂) :
    (∫ x in (0:ℝ)..1, g (x + y₁ * I)) = ∫ x in (0:ℝ)..1, g (x + y₂ * I) := by
  set z : ℂ := (y₁ : ℂ) * I with hz
  set w : ℂ := 1 + (y₂ : ℂ) * I with hw
  have hzre : z.re = 0 := by simp [hz]
  have hzim : z.im = y₁ := by simp [hz]
  have hwre : w.re = 1 := by simp [hw]
  have hwim : w.im = y₂ := by simp [hw]
  have hd : DifferentiableOn ℂ g (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    refine hg.mono fun u hu => ?_
    rw [Complex.mem_reProdIm] at hu
    have := hu.2
    rw [hzim, hwim] at this
    show c < u.im
    exact lt_of_lt_of_le (lt_min h₁ h₂) this.1
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w hd
  rw [hzre, hzim, hwre, hwim] at H
  have hv : (∫ y in y₁..y₂, g (((1:ℝ):ℂ) + y * I)) = ∫ y in y₁..y₂, g (((0:ℝ):ℂ) + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy' : c < y := lt_of_lt_of_le (lt_min h₁ h₂) hy.1
    have := hp (((0:ℝ):ℂ) + y * I) (by simpa using hy')
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_add] at this ⊢
    rw [← this]; ring_nf
  rw [hv] at H
  simp only [smul_eq_mul] at H
  linear_combination H

theorem no_bound (g : ℂ → ℂ) (c C : ℝ) (hg : DifferentiableOn ℂ g {u | c < u.im})
    (hp : ∀ u : ℂ, c < u.im → g (u + 1) = g u) (hb : ∀ u : ℂ, c < u.im → (g u).im + u.im ≤ C) : False := by
  set K : ℂ := ∫ x in (0:ℝ)..1, g (x + ((c + 1 : ℝ) : ℂ) * I) with hK
  set y : ℝ := max (c + 1) (C - K.im + 1) with hy
  have hyc : c < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hyK : C - K.im + 1 ≤ y := le_max_right _ _
  have hKy := mean_const g c hg hp (show c < c + 1 by linarith) hyc
  have hcont : Continuous fun x : ℝ => g (x + y * I) :=
    hg.continuousOn.comp_continuous (by fun_prop) (fun x => by simpa using hyc)
  have hint : IntervalIntegrable (fun x : ℝ => g (x + y * I)) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable _ _
  have him : (∫ x in (0:ℝ)..1, g (x + y * I)).im = ∫ x in (0:ℝ)..1, (g (x + y * I)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hint).symm
  have hle : (∫ x in (0:ℝ)..1, (g (x + y * I)).im) ≤ ∫ x in (0:ℝ)..1, (C - y) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((Complex.continuous_im.comp hcont).intervalIntegrable _ _) intervalIntegrable_const fun x _ => ?_
    have := hb (x + y * I) (by simpa using hyc)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add] at this
    linarith
  rw [← him, ← hKy, ← hK] at hle
  simp at hle
  linarith

end MonodromySignMean
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MonodromyMajorant

def MajorantPosDef₂ : Prop := ∀ z : Matrix RankFourIndex (Fin 2) ℂ, (-(zᴴ * Sfm ℂ * z)).PosDef → (majorantMatrix₂ z).PosDef

def SchwarzOffDiagonal (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (T : Matrix RankFourIndex RankFourIndex F), IsUniM T → IsArc Zf c T →
    ∀ u : ℂ, c + 1 ≤ u.im → ∀ w : InfinitePlace F,
      (frb (Zf u w) (twiceOffDiagonalPart₂ (Zf u w) (T.map w.embedding))).re ≤ (C₁ / (u.im - c)) ^ 2


theorem re_dot (y : RankFourIndex → ℂ) : (star y ⬝ᵥ y).re = ∑ i, ‖y i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  simp [← Complex.ofReal_pow]

theorem re_tr (M : Matrix RankFourIndex RankFourIndex ℂ) : (trace (Mᴴ * M)).re = ∑ j, ∑ i, ‖M i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_mul']
  simp [← Complex.ofReal_pow]

theorem row_cs (a x : RankFourIndex → ℂ) : ‖∑ j, a j * x j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := by
  have h1 : ‖∑ j, a j * x j‖ ≤ ∑ j, ‖a j‖ * ‖x j‖ := (norm_sum_le _ _).trans (le_of_eq (by simp [norm_mul]))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖) (fun j => ‖x j‖)
  calc _ ≤ (∑ j, ‖a j‖ * ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

theorem op_le_frob (M : Matrix RankFourIndex RankFourIndex ℂ) (x : RankFourIndex → ℂ) :
    (star (M *ᵥ x) ⬝ᵥ (M *ᵥ x)).re ≤ (trace (Mᴴ * M)).re * (star x ⬝ᵥ x).re := by
  rw [re_dot, re_dot, re_tr]
  calc ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ ∑ i, (∑ j, ‖M i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => row_cs (M i) x
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_comm]

open scoped MatrixOrder in
theorem exists_majorantMatrix_factor₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (hP : (majorantMatrix₂ z).PosDef) :
    ∃ L Li : Matrix RankFourIndex RankFourIndex ℂ, L * Li = 1 ∧ Li * L = 1 ∧ majorantMatrix₂ z = Lᴴ * L := by
  obtain ⟨L, hLu, hPL⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hP.isStrictlyPositive
  have hd := (Matrix.isUnit_iff_isUnit_det L).mp hLu
  exact ⟨L, L⁻¹, Matrix.mul_nonsing_inv L hd, Matrix.nonsing_inv_mul L hd, hPL⟩

theorem frobeniusForm_eq_trace₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (L Li : Matrix RankFourIndex RankFourIndex ℂ) (h1 : L * Li = 1) (h2 : Li * L = 1)
    (hPL : majorantMatrix₂ z = Lᴴ * L) (Y : Matrix RankFourIndex RankFourIndex ℂ) : frb z Y = trace ((L * Y * Li)ᴴ * (L * Y * Li)) := by
  have hinv : (majorantMatrix₂ z)⁻¹ = Li * Liᴴ := by
    apply Matrix.inv_eq_left_inv
    have : (L * Li)ᴴ = 1 := by rw [h1, Matrix.conjTranspose_one]
    rw [Matrix.conjTranspose_mul] at this
    rw [hPL, show Li * Liᴴ * (Lᴴ * L) = Li * (Liᴴ * Lᴴ) * L by simp only [Matrix.mul_assoc], this,
      Matrix.mul_one, h2]
  unfold frb
  rw [hinv, hPL, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  rw [show Li * Liᴴ * Yᴴ * (Lᴴ * L) * Y = Li * (Liᴴ * Yᴴ * Lᴴ * L * Y) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

section
variable (z : Matrix RankFourIndex (Fin 2) ℂ) (hP : (majorantMatrix₂ z).PosDef)
include hP

theorem re_frobeniusForm_nonneg₂ (Y : Matrix RankFourIndex RankFourIndex ℂ) : 0 ≤ (frb z Y).re := by
  obtain ⟨L, Li, h1, h2, hPL⟩ := exists_majorantMatrix_factor₂ z hP
  rw [frobeniusForm_eq_trace₂ z L Li h1 h2 hPL, re_tr]
  positivity

theorem frobenius_majorantNormSq_mulVec_le (Y : Matrix RankFourIndex RankFourIndex ℂ) (v : RankFourIndex → ℂ) : majorantNormSq₂ z (Y *ᵥ v) ≤ (frb z Y).re * majorantNormSq₂ z v := by
  obtain ⟨L, Li, h1, h2, hPL⟩ := exists_majorantMatrix_factor₂ z hP
  have hm : ∀ u : RankFourIndex → ℂ, majorantNormSq₂ z u = (star (L *ᵥ u) ⬝ᵥ (L *ᵥ u)).re := fun u => by
    rw [majorantNormSq₂, hPL, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hx : L *ᵥ (Y *ᵥ v) = (L * Y * Li) *ᵥ (L *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show L * Y * Li * L = L * Y * (Li * L) by simp only [Matrix.mul_assoc], h2, Matrix.mul_one]
  rw [hm, hm, hx, frobeniusForm_eq_trace₂ z L Li h1 h2 hPL]
  exact op_le_frob _ _

theorem majorantNormSq_nonneg₂ (v : RankFourIndex → ℂ) : 0 ≤ majorantNormSq₂ z v := hP.posSemidef.re_dotProduct_nonneg v

end

theorem re_frobeniusForm_sub_smul_one₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (X : Matrix RankFourIndex RankFourIndex ℂ)
    (hX : Xᴴ * Sfm ℂ * X = Sfm ℂ) (l : ℂ) :
    (frb z (X - l • 1)).re = ((frb z (twiceOffDiagonalPart₂ z X)).re + 8) / 2 - 2 * (star l * trace X).re +
      4 * Complex.normSq l := by
  have h1 := frobeniusForm_sub_smul_one₂ z hz X l
  have h2 := frobeniusForm_twiceOffDiagonalPart₂ z hz X hX
  have e : trace ((majorantMatrix₂ z)⁻¹ * Xᴴ * majorantMatrix₂ z * X) = (frb z (twiceOffDiagonalPart₂ z X) + 8) / 2 := by
    rw [h2]; ring
  rw [h1, e]
  have e3 : (l * star (trace X)).re = (star l * trace X).re := by
    rw [← Complex.conj_re, map_mul]; simp [mul_comm]
  simp only [Complex.sub_re, Complex.add_re, e3]
  have e4 : star l * l = (Complex.normSq l : ℂ) := (Complex.normSq_eq_conj_mul_self).symm
  have e5 : ((frb z (twiceOffDiagonalPart₂ z X) + 8) / 2).re = ((frb z (twiceOffDiagonalPart₂ z X)).re + 8) / 2 := by simp
  rw [e4, e5]
  simp
  ring

theorem schwarzMatrixBall_of_offDiagonal {F : Type} [Field F] [NumberField F] [IsCMField F] (hM : MajorantPosDef₂) (hO : SchwarzOffDiagonal F) :
    SchwarzMatrixBall F := by
  obtain ⟨C₁, hC, hO⟩ := hO
  refine ⟨C₁, hC, fun Zf c T hU harc u hu w => ?_⟩
  have hz : (-((Zf u w)ᴴ * Sfm ℂ * Zf u w)).PosDef := harc.neg u (by linarith) w
  have hP := hM _ hz
  have hX := uni_map hU w
  have hoff := hO Zf c T hU harc u hu w
  have hFo : 0 ≤ (frb (Zf u w) (twiceOffDiagonalPart₂ (Zf u w) (T.map w.embedding))).re := re_frobeniusForm_nonneg₂ _ hP _
  have htr : trace (T.map w.embedding) = w.embedding (trace T) := by simp [Matrix.trace]
  set z := Zf u w
  set X := T.map w.embedding
  set r := (C₁ / (u.im - c)) ^ 2
  set Fo := (frb z (twiceOffDiagonalPart₂ z X)).re
  constructor
  · set t := trace X
    have h := re_frobeniusForm_sub_smul_one₂ z hz X hX (t / 4)
    have hn := re_frobeniusForm_nonneg₂ z hP (X - (t / 4) • 1)
    have e1 : (star (t / 4) * t).re = Complex.normSq t / 4 := by
      rw [Complex.star_def, map_div₀, map_ofNat, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self]
      simp
    have e2 : Complex.normSq (t / 4) = Complex.normSq t / 16 := by
      rw [Complex.normSq_div]; norm_num [Complex.normSq_apply]
    rw [h, e1, e2] at hn
    have hsq : ‖t‖ ^ 2 = Complex.normSq t := by rw [Complex.sq_norm]
    have hnt : ‖t‖ ≤ 4 + Fo / 4 := by nlinarith [norm_nonneg t]
    rw [← htr]
    calc ‖t - 4‖ ≤ ‖t‖ + ‖(4 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 8 + r := by rw [show ‖(4 : ℂ)‖ = 4 by simp]; linarith
  · intro h4 v
    have ht : trace X = 4 := by rw [htr, h4]; exact map_ofNat _ 4
    have h := re_frobeniusForm_sub_smul_one₂ z hz X hX 1
    have e1 : (star (1 : ℂ) * trace X).re = 4 := by rw [ht, star_one, one_mul]; norm_num
    rw [e1, Complex.normSq_one] at h
    have hE : (T - 1).map w.embedding = X - (1 : ℂ) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [X, hij]
    rw [hE]
    calc majorantNormSq₂ z ((X - (1 : ℂ) • 1) *ᵥ v) ≤ (frb z (X - (1 : ℂ) • 1)).re * majorantNormSq₂ z v := frobenius_majorantNormSq_mulVec_le z hP _ v
      _ ≤ r * majorantNormSq₂ z v := mul_le_mul_of_nonneg_right (by rw [h]; linarith) (majorantNormSq_nonneg₂ z hP v)

end MonodromyMajorant

open MonodromyMajorant in
theorem MonodromyMajorant.discMonodromy_of_majorantPosDef (F : Type) [Field F] [NumberField F] [IsCMField F] (hO : SchwarzOffDiagonal F) (hM : MajorantPosDef₂)
    (hN : MonodromyLogSquareZero F) (hB : MonodromySignSemidefinite F) (hT : TrivialMonodromyLimitFrame F) : DiscMonodromyDichotomy₂ F :=
  discMonodromy_of_trace_integral (schwarzMatrixBall_of_offDiagonal hM hO) (trInt F) hN (pos_of_sign hB) hT

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MonodromyMajorant

theorem splitForm_mulVec_apply (y : RankFourIndex → ℂ) (i : Fin 2) :
    (Sfm ℂ *ᵥ y) (Sum.inl i) = y (Sum.inr i) ∧ (Sfm ℂ *ᵥ y) (Sum.inr i) = y (Sum.inl i) := by
  constructor <;> simp [Sfm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem iso_plane (x : RankFourIndex → ℂ) (hx : ∀ i, x (Sum.inr i) = 0) : star x ⬝ᵥ (Sfm ℂ *ᵥ x) = 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, (splitForm_mulVec_apply x _).1, (splitForm_mulVec_apply x _).2, hx,
    star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

theorem pair_mv {m : Type} [Fintype m] (A : Matrix RankFourIndex m ℂ) (x : RankFourIndex → ℂ) (c : m → ℂ) :
    star x ⬝ᵥ (A *ᵥ c) = star (Aᴴ *ᵥ x) ⬝ᵥ c := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

theorem pair_mv' {m : Type} [Fintype m] (A : Matrix m RankFourIndex ℂ) (x : m → ℂ) (c : RankFourIndex → ℂ) :
    star x ⬝ᵥ (A *ᵥ c) = star (Aᴴ *ᵥ x) ⬝ᵥ c := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]


theorem splitForm_frame_mulVec (z : Matrix RankFourIndex (Fin 2) ℂ) (c : Fin 2 → ℂ) :
    star (z *ᵥ c) ⬝ᵥ (Sfm ℂ *ᵥ (z *ᵥ c)) = star c ⬝ᵥ ((zᴴ * Sfm ℂ * z) *ᵥ c) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

theorem cross0 (z : Matrix RankFourIndex (Fin 2) ℂ) (c : Fin 2 → ℂ) (y : RankFourIndex → ℂ) (hy : (zᴴ * Sfm ℂ) *ᵥ y = 0) :
    star y ⬝ᵥ (Sfm ℂ *ᵥ (z *ᵥ c)) = 0 ∧ star (z *ᵥ c) ⬝ᵥ (Sfm ℂ *ᵥ y) = 0 := by
  constructor
  · rw [Matrix.mulVec_mulVec, pair_mv, Matrix.conjTranspose_mul, hermitian_splitForm_conjTranspose_eq, hy]; simp
  · rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hy]; simp

theorem orth_pos (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (y : RankFourIndex → ℂ)
    (hy : (zᴴ * Sfm ℂ) *ᵥ y = 0) (hy0 : y ≠ 0) : 0 < (star y ⬝ᵥ (Sfm ℂ *ᵥ y)).re := by
  have hneg : ∀ c : Fin 2 → ℂ, c ≠ 0 → 0 < -(star c ⬝ᵥ ((zᴴ * Sfm ℂ * z) *ᵥ c)).re := fun c hc => by
    have := hz.re_dotProduct_pos hc
    simpa only [Matrix.neg_mulVec, dotProduct_neg, map_neg, RCLike.re_to_complex] using this
  set z₂ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => z (Sum.inr i) j with hz₂
  have hz2v : ∀ c i, (z *ᵥ c) (Sum.inr i) = (z₂ *ᵥ c) i := fun c i => rfl
  have hinj : ∀ c, z₂ *ᵥ c = 0 → c = 0 := fun c hc => by
    by_contra hne
    have h0 := iso_plane (z *ᵥ c) (fun i => by rw [hz2v, hc]; rfl)
    rw [splitForm_frame_mulVec] at h0
    have := hneg c hne; rw [h0] at this; simp at this
  have hdet : IsUnit z₂.det := by
    rw [isUnit_iff_ne_zero]; intro h
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact hc0 (hinj c hc)
  set y₂ : Fin 2 → ℂ := fun i => y (Sum.inr i) with hy₂
  set c : Fin 2 → ℂ := -(z₂⁻¹ *ᵥ y₂) with hc
  have hu : ∀ i, (y + z *ᵥ c) (Sum.inr i) = 0 := fun i => by
    rw [Pi.add_apply, hz2v]
    simp only [c, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv z₂ hdet, Matrix.one_mulVec]
    simp [y₂]
  have h0 := iso_plane _ hu
  have hexp : star (y + z *ᵥ c) ⬝ᵥ (Sfm ℂ *ᵥ (y + z *ᵥ c)) =
      star y ⬝ᵥ (Sfm ℂ *ᵥ y) + star c ⬝ᵥ ((zᴴ * Sfm ℂ * z) *ᵥ c) := by
    rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, (cross0 z c y hy).1,
      (cross0 z c y hy).2, splitForm_frame_mulVec]; ring
  rw [hexp] at h0
  have hQ : star y ⬝ᵥ (Sfm ℂ *ᵥ y) = -(star c ⬝ᵥ ((zᴴ * Sfm ℂ * z) *ᵥ c)) := by linear_combination h0
  by_cases hc0 : c = 0
  · exfalso; apply hy0
    have hy2 : ∀ i, y (Sum.inr i) = 0 := by
      have h1 : z₂⁻¹ *ᵥ y₂ = 0 := neg_eq_zero.mp hc0
      have h2 := congrArg (z₂ *ᵥ ·) h1
      simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv z₂ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h2
      exact fun i => congrFun h2 i
    have hy1 : z₂ᴴ *ᵥ (fun i => y (Sum.inl i)) = 0 := by
      ext j
      have := congrFun hy j
      rw [← Matrix.mulVec_mulVec] at this
      have hw1 : ∀ i, (Sfm ℂ *ᵥ y) (Sum.inl i) = 0 := fun i => by rw [(splitForm_mulVec_apply y i).1, hy2]
      have hw2 : ∀ i, (Sfm ℂ *ᵥ y) (Sum.inr i) = y (Sum.inl i) := fun i => (splitForm_mulVec_apply y i).2
      generalize Sfm ℂ *ᵥ y = w at this hw1 hw2
      rw [← this]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hw1, hw2, mul_zero, Finset.sum_const_zero,
        zero_add, Matrix.conjTranspose_apply, z₂]
      rfl
    have hd2 : z₂ᴴ.det ≠ 0 := by
      rw [Matrix.det_conjTranspose]; exact fun h => (isUnit_iff_ne_zero.mp hdet) (star_eq_zero.mp h)
    have hy1' : (fun i => y (Sum.inl i)) = 0 := by
      by_contra hne
      exact hd2 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hy1⟩)
    ext k; rcases k with k | k
    · exact congrFun hy1' k
    · exact hy2 k
  · rw [hQ]; simpa using hneg c hc0


theorem herm_pair (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : Hᴴ = H) (a : Fin 2 → ℂ) :
    star (H *ᵥ a) ⬝ᵥ a = star a ⬝ᵥ (H *ᵥ a) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hH]

theorem majorantPosDef_holds₂ : MajorantPosDef₂ := by
  intro z hz
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hermitian_majorantMatrix_conjTranspose₂ z, fun v hv => ?_⟩
  rw [Complex.lt_def]
  refine ⟨?_, by simpa using ((show (majorantMatrix₂ z).IsHermitian from hermitian_majorantMatrix_conjTranspose₂ z).im_star_dotProduct_mulVec_self v).symm⟩
  set H := -(zᴴ * Sfm ℂ * z) with hH
  have hGH : zᴴ * Sfm ℂ * z = -H := by rw [hH, neg_neg]
  have hHd : IsUnit H.det := isUnit_iff_ne_zero.mpr hz.det_pos.ne'
  have hHi : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hHd
  have hHh : Hᴴ = H := hz.1
  have hGi : (zᴴ * Sfm ℂ * z)⁻¹ = -H⁻¹ := by
    rw [hGH]; apply Matrix.inv_eq_left_inv; rw [neg_mul_neg, Matrix.nonsing_inv_mul H hHd]
  set b := (zᴴ * Sfm ℂ) *ᵥ v with hb
  set a := H⁻¹ *ᵥ b with ha
  have hHa : H *ᵥ a = b := by rw [ha, Matrix.mulVec_mulVec, hHi, Matrix.one_mulVec]
  set q := star a ⬝ᵥ (H *ᵥ a) with hq
  set v' := v + z *ᵥ a with hv'
  have horth : (zᴴ * Sfm ℂ) *ᵥ v' = 0 := by
    rw [hv', Matrix.mulVec_add, Matrix.mulVec_mulVec, hGH, Matrix.neg_mulVec, hHa, ← hb, add_neg_cancel]
  have hbq : star b ⬝ᵥ a = q := by rw [← hHa, herm_pair H hHh]
  have hvz : star v ⬝ᵥ (Sfm ℂ *ᵥ (z *ᵥ a)) = q := by
    rw [Matrix.mulVec_mulVec, pair_mv, Matrix.conjTranspose_mul, hermitian_splitForm_conjTranspose_eq, ← hb, hbq]
  have hzv : star (z *ᵥ a) ⬝ᵥ (Sfm ℂ *ᵥ v) = q := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← hb, ← hHa]
  have e1 : star v' ⬝ᵥ (Sfm ℂ *ᵥ v') = star v ⬝ᵥ (Sfm ℂ *ᵥ v) + q := by
    rw [hv', star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hvz, hzv, splitForm_frame_mulVec,
      hGH, Matrix.neg_mulVec, dotProduct_neg, ← hq]; ring
  have e2 : star v ⬝ᵥ (majorantMatrix₂ z *ᵥ v) = star v ⬝ᵥ (Sfm ℂ *ᵥ v) + 2 * q := by
    have hM : majorantMatrix₂ z *ᵥ v = Sfm ℂ *ᵥ v - (2 : ℂ) • ((Sfm ℂ * z) *ᵥ ((zᴴ * Sfm ℂ * z)⁻¹ *ᵥ b)) := by
      rw [majorantMatrix₂, Matrix.sub_mulVec, Matrix.smul_mulVec, hb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    rw [hM, dotProduct_sub, dotProduct_smul, pair_mv (Sfm ℂ * z) v, Matrix.conjTranspose_mul, hermitian_splitForm_conjTranspose_eq, ← hb, hGi,
      Matrix.neg_mulVec, ← ha, dotProduct_neg, hbq, smul_eq_mul]; ring
  have hkey : star v ⬝ᵥ (majorantMatrix₂ z *ᵥ v) = star v' ⬝ᵥ (Sfm ℂ *ᵥ v') + q := by
    rw [e2, e1]; ring
  rw [hkey, Complex.add_re, Complex.zero_re]
  have hS0 : 0 ≤ (star v' ⬝ᵥ (Sfm ℂ *ᵥ v')).re := by
    by_cases h0 : v' = 0
    · rw [h0]; simp
    · exact (orth_pos z hz v' horth h0).le
  by_cases ha0 : a = 0
  · have hvv : v' = v := by rw [hv', ha0, Matrix.mulVec_zero, add_zero]
    have hq0 : q = 0 := by rw [hq, ha0]; simp
    rw [hq0, Complex.zero_re, add_zero, hvv]
    exact orth_pos z hz v (by rw [← hvv]; exact horth) hv
  · have hqp : 0 < q.re := by
      have := hz.re_dotProduct_pos ha0
      simpa only [RCLike.re_to_complex] using this
    linarith

end MonodromyMajorant

open MonodromyMajorant in
theorem discMonodromy_of_schwarzOffDiagonal (F : Type) [Field F] [NumberField F] [IsCMField F] (hO : SchwarzOffDiagonal F) (hN : MonodromyLogSquareZero F)
    (hB : MonodromySignSemidefinite F) (hT : TrivialMonodromyLimitFrame F) : DiscMonodromyDichotomy₂ F :=
  discMonodromy_of_trace_integral (schwarzMatrixBall_of_offDiagonal majorantPosDef_holds₂ hO) (trInt F) hN (pos_of_sign hB) hT

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace NormalisedCoordinateLimit
open MonodromyMajorant

def frameUpperBlock₄ (Z : Matrix RankFourIndex (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j => Z (Sum.inl i) j
def frameLowerBlock₄ (Z : Matrix RankFourIndex (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j => Z (Sum.inr i) j
def normalisedCoordinate (Z : Matrix RankFourIndex (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := frameUpperBlock₄ Z * (frameLowerBlock₄ Z)⁻¹

theorem form_eq (Z : Matrix RankFourIndex (Fin 2) ℂ) (y : Fin 2 → ℂ) :
    star y ⬝ᵥ ((Zᴴ * Sfm ℂ * Z) *ᵥ y) =
      star (frameLowerBlock₄ Z *ᵥ y) ⬝ᵥ (frameUpperBlock₄ Z *ᵥ y) + star (frameUpperBlock₄ Z *ᵥ y) ⬝ᵥ (frameLowerBlock₄ Z *ᵥ y) := by
  rw [← splitForm_frame_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, (splitForm_mulVec_apply _ _).1, (splitForm_mulVec_apply _ _).2]
  rw [add_comm]; rfl

theorem star_dot (a b : Fin 2 → ℂ) : star a ⬝ᵥ b = star (star b ⬝ᵥ a) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem re_form (Z : Matrix RankFourIndex (Fin 2) ℂ) (y : Fin 2 → ℂ) :
    (star y ⬝ᵥ ((Zᴴ * Sfm ℂ * Z) *ᵥ y)).re = 2 * (star (frameLowerBlock₄ Z *ᵥ y) ⬝ᵥ (frameUpperBlock₄ Z *ᵥ y)).re := by
  rw [form_eq, Complex.add_re, star_dot (frameUpperBlock₄ Z *ᵥ y)]
  simp only [Complex.star_def, Complex.conj_re]; ring

theorem neg_re {Z : Matrix RankFourIndex (Fin 2) ℂ} (hz : (-(Zᴴ * Sfm ℂ * Z)).PosDef) {y : Fin 2 → ℂ} (hy : y ≠ 0) :
    (star (frameLowerBlock₄ Z *ᵥ y) ⬝ᵥ (frameUpperBlock₄ Z *ᵥ y)).re < 0 := by
  have := hz.re_dotProduct_pos hy
  simp only [Matrix.neg_mulVec, dotProduct_neg, map_neg, RCLike.re_to_complex] at this
  rw [re_form] at this; linarith

theorem bot_det {Z : Matrix RankFourIndex (Fin 2) ℂ} (hz : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : (frameLowerBlock₄ Z).det ≠ 0 := by
  intro h
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have := neg_re hz hy0
  rw [hy] at this; simp at this

theorem re_normalisedCoordinate_neg {Z : Matrix RankFourIndex (Fin 2) ℂ} (hz : (-(Zᴴ * Sfm ℂ * Z)).PosDef) {x : Fin 2 → ℂ} (hx : x ≠ 0) :
    (star x ⬝ᵥ (normalisedCoordinate Z *ᵥ x)).re < 0 := by
  have hu : IsUnit (frameLowerBlock₄ Z).det := isUnit_iff_ne_zero.mpr (bot_det hz)
  set y := (frameLowerBlock₄ Z)⁻¹ *ᵥ x with hy
  have hxy : frameLowerBlock₄ Z *ᵥ y = x := by rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hy0 : y ≠ 0 := by rintro h; rw [h, Matrix.mulVec_zero] at hxy; exact hx hxy.symm
  have := neg_re hz hy0
  rwa [hxy, hy, Matrix.mulVec_mulVec, ← normalisedCoordinate] at this

def standardFrameMatrix₂ (ζ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix RankFourIndex (Fin 2) ℂ := fromRows ζ 1

theorem neg_std (ζ : Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ x : Fin 2 → ℂ, x ≠ 0 → (star x ⬝ᵥ (ζ *ᵥ x)).re < 0) :
    (-((standardFrameMatrix₂ ζ)ᴴ * Sfm ℂ * standardFrameMatrix₂ ζ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · show (-((standardFrameMatrix₂ ζ)ᴴ * Sfm ℂ * standardFrameMatrix₂ ζ))ᴴ = _
    rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hermitian_splitForm_conjTranspose_eq,
      Matrix.mul_assoc]
  · have e1 : frameUpperBlock₄ (standardFrameMatrix₂ ζ) = ζ := by ext i j; rfl
    have e2 : frameLowerBlock₄ (standardFrameMatrix₂ ζ) = 1 := by ext i j; rfl
    have hf := form_eq (standardFrameMatrix₂ ζ) v
    rw [e1, e2, Matrix.one_mulVec, star_dot (ζ *ᵥ v)] at hf
    simp only [Matrix.neg_mulVec, dotProduct_neg, hf]
    have := h v hv
    rw [Complex.lt_def]
    simp only [Complex.star_def, Complex.neg_re, Complex.add_re, Complex.conj_re, Complex.neg_im,
      Complex.add_im, Complex.conj_im, Complex.zero_re, Complex.zero_im]
    constructor <;> linarith

theorem mul_bot {Z : Matrix RankFourIndex (Fin 2) ℂ} (hd : (frameLowerBlock₄ Z).det ≠ 0) : Z * (frameLowerBlock₄ Z)⁻¹ = standardFrameMatrix₂ (normalisedCoordinate Z) := by
  ext (i | i) j
  · rfl
  · show (frameLowerBlock₄ Z * (frameLowerBlock₄ Z)⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]; rfl

end NormalisedCoordinateLimit
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MonodromySignMean
open MonodromyMajorant

def prS (y y' : RankFourIndex → ℂ) : ℂ := star y ⬝ᵥ (Sfm ℂ *ᵥ y')

def pairingRow (y : RankFourIndex → ℂ) (Z : Matrix RankFourIndex (Fin 2) ℂ) : Fin 2 → ℂ := (star y ᵥ* Sfm ℂ) ᵥ* Z

def detTwoRows (r t : Fin 2 → ℂ) : ℂ := r 0 * t 1 - r 1 * t 0

theorem pairing_swap₂ (y y' : RankFourIndex → ℂ) : prS y' y = star (prS y y') := by
  rw [prS, prS, pair_mv, hermitian_splitForm_conjTranspose_eq, Matrix.star_dotProduct]

theorem pairing_add_left₅ (y y' z : RankFourIndex → ℂ) : prS (y + y') z = prS y z + prS y' z := by
  simp [prS, star_add, add_dotProduct]

theorem pairing_add_right₃ (y z z' : RankFourIndex → ℂ) : prS y (z + z') = prS y z + prS y z' := by
  simp [prS, mulVec_add, dotProduct_add]

theorem pairing_smul_left₂ (α : ℂ) (y z : RankFourIndex → ℂ) : prS (α • y) z = star α * prS y z := by
  simp [prS, star_smul, smul_dotProduct, smul_eq_mul]

theorem pairing_smul_right₂ (α : ℂ) (y z : RankFourIndex → ℂ) : prS y (α • z) = α * prS y z := by
  simp [prS, mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem pairing_zero_right₄ (y : RankFourIndex → ℂ) : prS y 0 = 0 := by simp [prS]

theorem pairing_zero_left₆ (y : RankFourIndex → ℂ) : prS 0 y = 0 := by simp [prS]

theorem pairing_three_combination_self (α β γ : ℂ) (a b x : RankFourIndex → ℂ) :
    prS (α • a + β • b + γ • x) (α • a + β • b + γ • x) =
      star α * α * prS a a + star α * β * prS a b + star α * γ * prS a x +
      star β * α * prS b a + star β * β * prS b b + star β * γ * prS b x +
      star γ * α * prS x a + star γ * β * prS x b + star γ * γ * prS x x := by
  simp only [pairing_add_left₅, pairing_add_right₃, pairing_smul_left₂, pairing_smul_right₂]
  ring

theorem e_skew (E : Matrix RankFourIndex RankFourIndex ℂ) (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) :
    Eᴴ * Sfm ℂ = -(Sfm ℂ * E) := by
  set S := Sfm ℂ
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
  rw [e, h1, h2]; abel

theorem prS_E {E : Matrix RankFourIndex RankFourIndex ℂ} (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (y z : RankFourIndex → ℂ) :
    prS (E *ᵥ y) z = -prS y (E *ᵥ z) := by
  have : star y ⬝ᵥ (Eᴴ *ᵥ (Sfm ℂ *ᵥ z)) = star (E *ᵥ y) ⬝ᵥ (Sfm ℂ *ᵥ z) := by
    rw [pair_mv, Matrix.conjTranspose_conjTranspose]
  rw [prS, ← this, Matrix.mulVec_mulVec, h3, Matrix.neg_mulVec, dotProduct_neg, prS,
    Matrix.mulVec_mulVec]

theorem pairing_mulVec_mulVec_eq_zero {E : Matrix RankFourIndex RankFourIndex ℂ} (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hsq : E * E = 0) (y z : RankFourIndex → ℂ) :
    prS (E *ᵥ y) (E *ᵥ z) = 0 := by
  rw [prS_E h3, Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec, pairing_zero_right₄, neg_zero]

theorem detTwoRows_vecMul (r t : Fin 2 → ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) :
    detTwoRows (r ᵥ* h) (t ᵥ* h) = detTwoRows r t * h.det := by
  simp only [detTwoRows, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem detTwoRows_sub (r r' t : Fin 2 → ℂ) : detTwoRows (r - r') t = detTwoRows r t - detTwoRows r' t := by
  simp only [detTwoRows, Pi.sub_apply]; ring

theorem detTwoRows_swap (r t : Fin 2 → ℂ) : detTwoRows t r = -detTwoRows r t := by
  simp only [detTwoRows]; ring

theorem cross3 (ra rb rx : Fin 2 → ℂ) : detTwoRows rb rx • ra + detTwoRows rx ra • rb + detTwoRows ra rb • rx = 0 := by
  funext i; fin_cases i <;> simp [detTwoRows] <;> ring

theorem pairingRow_monodromy {M E : Matrix RankFourIndex RankFourIndex ℂ} (hM : Sfm ℂ * M = (1 - E)ᴴ * Sfm ℂ) (y : RankFourIndex → ℂ)
    (Z : Matrix RankFourIndex (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) :
    pairingRow y (M * Z * h) = pairingRow ((1 - E) *ᵥ y) Z ᵥ* h := by
  rw [pairingRow, pairingRow, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul (star y), hM,
    ← Matrix.vecMul_vecMul, Matrix.star_mulVec]

theorem mulVec_eq_star_pairingRow (y : RankFourIndex → ℂ) (Z : Matrix RankFourIndex (Fin 2) ℂ) : (Zᴴ * Sfm ℂ) *ᵥ y = star (pairingRow y Z) := by
  rw [pairingRow, Matrix.vecMul_vecMul, Matrix.star_vecMul, star_star, Matrix.conjTranspose_mul, hermitian_splitForm_conjTranspose_eq]

theorem pairingRow_add (y y' : RankFourIndex → ℂ) (Z : Matrix RankFourIndex (Fin 2) ℂ) : pairingRow (y + y') Z = pairingRow y Z + pairingRow y' Z := by
  simp [pairingRow, star_add, Matrix.add_vecMul]

theorem pairingRow_sub (y y' : RankFourIndex → ℂ) (Z : Matrix RankFourIndex (Fin 2) ℂ) : pairingRow (y - y') Z = pairingRow y Z - pairingRow y' Z := by
  simp [pairingRow, star_sub, Matrix.sub_vecMul]

theorem pairingRow_smul (α : ℂ) (y : RankFourIndex → ℂ) (Z : Matrix RankFourIndex (Fin 2) ℂ) : pairingRow (α • y) Z = star α • pairingRow y Z := by
  simp [pairingRow, star_smul, Matrix.smul_vecMul]

end MonodromySignMean
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MonodromySignMean
open MonodromyMajorant

theorem pairing_eq_sum_coordinates (y z : RankFourIndex → ℂ) :
    prS y z = star (y (Sum.inl 0)) * z (Sum.inr 0) + star (y (Sum.inl 1)) * z (Sum.inr 1) +
      (star (y (Sum.inr 0)) * z (Sum.inl 0) + star (y (Sum.inr 1)) * z (Sum.inl 1)) := by
  simp only [prS, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.star_apply,
    (splitForm_mulVec_apply z _).1, (splitForm_mulVec_apply z _).2]

def isotropicPartner (a : RankFourIndex → ℂ) : RankFourIndex → ℂ :=
  Sum.elim ![star (a (Sum.inr 1)), -star (a (Sum.inr 0))] ![star (a (Sum.inl 1)), -star (a (Sum.inl 0))]

theorem pairing_isotropicPartner_eq_zero (a : RankFourIndex → ℂ) : prS (isotropicPartner a) a = 0 := by
  rw [pairing_eq_sum_coordinates]; simp [isotropicPartner]; ring

theorem pairing_isotropicPartner_self (a : RankFourIndex → ℂ) : prS (isotropicPartner a) (isotropicPartner a) = prS a a := by
  rw [pairing_eq_sum_coordinates, pairing_eq_sum_coordinates]; simp [isotropicPartner]; ring

theorem sq_pair (p q : ℂ) (h : p * star p = -(star q * q)) : p = 0 ∧ q = 0 := by
  have h1 := Complex.mul_conj p
  have h2 := Complex.mul_conj q
  have h' : p * (starRingEnd ℂ) p = -((starRingEnd ℂ) q * q) := h
  rw [mul_comm ((starRingEnd ℂ) q) q, h1, h2] at h'
  clear h
  have h'' : Complex.normSq p = -Complex.normSq q := by exact_mod_cast h'
  have hp := Complex.normSq_nonneg p
  have hq := Complex.normSq_nonneg q
  exact ⟨Complex.normSq_eq_zero.mp (by linarith), Complex.normSq_eq_zero.mp (by linarith)⟩

theorem eq_zero_of_isotropicPartner_eq_smul (a : RankFourIndex → ℂ) (l : ℂ) (h : isotropicPartner a = l • a) : a = 0 := by
  have e1 := congrFun h (Sum.inl 0)
  have e2 := congrFun h (Sum.inl 1)
  have e3 := congrFun h (Sum.inr 0)
  have e4 := congrFun h (Sum.inr 1)
  simp only [isotropicPartner, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  have k1 : a (Sum.inr 1) * star (a (Sum.inr 1)) = -(star (a (Sum.inl 0)) * a (Sum.inl 0)) := by
    rw [e1]; linear_combination (-a (Sum.inl 0)) * e4
  have k2 : a (Sum.inr 0) * star (a (Sum.inr 0)) = -(star (a (Sum.inl 1)) * a (Sum.inl 1)) := by
    have : star (a (Sum.inr 0)) = -(l * a (Sum.inl 1)) := by rw [← e2]; ring
    rw [this]; linear_combination (a (Sum.inl 1)) * e3
  obtain ⟨p1, p2⟩ := sq_pair _ _ k1
  obtain ⟨p3, p4⟩ := sq_pair _ _ k2
  funext i; rcases i with i | i <;> fin_cases i <;> simp_all

theorem ker_of_rank_one {E : Matrix RankFourIndex RankFourIndex ℂ} (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) {a : RankFourIndex → ℂ} (ha : a ≠ 0)
    (hA : ∀ y, ∃ α β : ℂ, α • a + β • (E *ᵥ y) = 0 ∧ (α = 0 → β ≠ 0)) (v : RankFourIndex → ℂ) (hv : prS a v = 0) :
    E *ᵥ v = 0 := by
  have hS : ∀ y, prS y (E *ᵥ v) = 0 := by
    intro y
    obtain ⟨α, β, h, hne⟩ := hA y
    have hβ : β ≠ 0 := by
      intro hβ
      rw [hβ, zero_smul, add_zero, smul_eq_zero] at h
      exact (h.elim (fun h' => hne h') (fun h' => absurd h' ha)) hβ
    have hEy : E *ᵥ y = (-(α / β)) • a := by
      have h' : β • (E *ᵥ y) = -(α • a) := eq_neg_of_add_eq_zero_right h
      calc E *ᵥ y = β⁻¹ • (β • (E *ᵥ y)) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
        _ = _ := by rw [h', smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
    rw [← neg_neg (prS y _), ← prS_E h3, hEy, pairing_smul_left₂, hv, mul_zero, neg_zero]
  have h0 : Sfm ℂ *ᵥ (E *ᵥ v) = 0 := by
    have := hS (Sfm ℂ *ᵥ (E *ᵥ v))
    rw [prS] at this
    exact dotProduct_star_self_eq_zero.mp this
  rw [← Matrix.one_mulVec (E *ᵥ v), ← splitForm_mul_self₃, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

end MonodromySignMean
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MonodromySignMean
open MonodromyMajorant

theorem indep_shift {a b c : RankFourIndex → ℂ} (μ : ℂ)
    (hy : ∀ α β : ℂ, α • a + β • b = 0 → α = 0 ∧ β = 0) (hc : c = b + μ • a) :
    ∀ α β : ℂ, α • a + β • c = 0 → α = 0 ∧ β = 0 := by
  intro α β h
  have h' : (α + β * μ) • a + β • b = 0 := by
    rw [← h, hc, smul_add, smul_smul, add_smul]; abel
  obtain ⟨h1, h2⟩ := hy _ _ h'
  rw [h2, zero_mul, add_zero] at h1
  exact ⟨h1, h2⟩

theorem exists_b {E : Matrix RankFourIndex RankFourIndex ℂ} (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hsq : E * E = 0) (x : RankFourIndex → ℂ)
    (hσ : prS x (E *ᵥ x) ≠ 0) : ∃ b : RankFourIndex → ℂ, E *ᵥ b = 0 ∧ prS b b = 0 ∧ prS b (E *ᵥ x) = 0 ∧
      prS b x = 0 ∧ ∀ α β : ℂ, α • (E *ᵥ x) + β • b = 0 → α = 0 ∧ β = 0 := by
  set a := E *ᵥ x with ha
  have ha0 : a ≠ 0 := fun h => hσ (by rw [h, pairing_zero_right₄])
  have hax : prS a x ≠ 0 := by
    rw [pairing_swap₂ x a]; exact fun h => hσ (star_eq_zero.mp h)
  have haa : prS a a = 0 := pairing_mulVec_mulVec_eq_zero h3 hsq x x
  by_cases hA : ∃ y, ∀ α β : ℂ, α • a + β • (E *ᵥ y) = 0 → α = 0 ∧ β = 0
  · obtain ⟨y, hy⟩ := hA
    set μ : ℂ := star (-(prS y a) / prS x a) with hμ
    have hEb : E *ᵥ (y + μ • x) = E *ᵥ y + μ • a := by rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    refine ⟨E *ᵥ (y + μ • x), ?_, pairing_mulVec_mulVec_eq_zero h3 hsq _ _, pairing_mulVec_mulVec_eq_zero h3 hsq _ _, ?_,
      indep_shift μ hy hEb⟩
    · rw [Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec]
    · rw [prS_E h3, pairing_add_left₅, pairing_smul_left₂, ← ha, hμ, star_star]
      field_simp
      ring
  · push Not at hA
    have hker := ker_of_rank_one h3 ha0 hA
    set b0 := isotropicPartner a with hb0
    have hb0a : prS b0 a = 0 := pairing_isotropicPartner_eq_zero a
    have hab0 : prS a b0 = 0 := by rw [pairing_swap₂, hb0a, star_zero]
    set μ : ℂ := star (-(prS b0 x) / prS a x) with hμ
    refine ⟨b0 + μ • a, hker _ ?_, ?_, ?_, ?_, ?_⟩
    · rw [pairing_add_right₃, pairing_smul_right₂, hab0, haa, mul_zero, add_zero]
    · have hbb : prS b0 b0 = 0 := by rw [hb0, pairing_isotropicPartner_self, haa]
      simp only [pairing_add_left₅, pairing_add_right₃, pairing_smul_left₂, pairing_smul_right₂, hbb, haa, hb0a, hab0]
      ring
    · rw [pairing_add_left₅, pairing_smul_left₂, hb0a, haa, mul_zero, add_zero]
    · rw [pairing_add_left₅, pairing_smul_left₂, hμ, star_star]
      field_simp
      ring
    · intro α β h
      by_cases hβ : β = 0
      · rw [hβ, zero_smul, add_zero, smul_eq_zero] at h
        exact ⟨h.resolve_right ha0, hβ⟩
      · exfalso
        apply ha0
        apply eq_zero_of_isotropicPartner_eq_smul a (-(α + β * μ) / β)
        have h' : β • b0 = -((α + β * μ) • a) := by
          rw [add_smul, ← smul_smul]
          rw [smul_add] at h
          exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
        calc isotropicPartner a = β⁻¹ • (β • b0) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
          _ = _ := by rw [h', smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul, neg_mul_eq_mul_neg,
                mul_comm]

end MonodromySignMean
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MonodromySignMean
open MonodromyMajorant

theorem iso_zero (Z : Matrix RankFourIndex (Fin 2) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) (v : RankFourIndex → ℂ)
    (hr : pairingRow v Z = 0) (hv : (prS v v).re ≤ 0) : v = 0 := by
  by_contra h0
  have := orth_pos Z hZ v (by rw [mulVec_eq_star_pairingRow, hr, star_zero]) h0
  exact absurd hv (not_le.mpr this)

theorem ineq_alg (N δ σ κ : ℂ) (hδ : δ ≠ 0) (hre : σ.re = 0)
    (h : 0 < (-N * star δ * star σ + δ * star (-N) * σ + δ * star δ * κ).re) :
    2 * σ.im * (N / δ).im < κ.re := by
  have hn : 0 < Complex.normSq δ := Complex.normSq_pos.mpr hδ
  have e : (N / δ).im = (N.im * δ.re - N.re * δ.im) / Complex.normSq δ := by
    rw [Complex.div_im]; ring
  rw [e, mul_div_assoc', div_lt_iff₀ hn]
  rw [Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im, hre, map_neg] at h
  nlinarith [h]

theorem frame_ineq (Z : Matrix RankFourIndex (Fin 2) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) {a b x : RankFourIndex → ℂ}
    (haa : prS a a = 0) (hbb : prS b b = 0) (hba : prS b a = 0) (hbx : prS b x = 0)
    (hind : ∀ α β : ℂ, α • a + β • b = 0 → α = 0 ∧ β = 0) (hσ : prS x a ≠ 0) (hre : (prS x a).re = 0) :
    detTwoRows (pairingRow a Z) (pairingRow b Z) ≠ 0 ∧
      2 * (prS x a).im * (detTwoRows (pairingRow x Z) (pairingRow b Z) / detTwoRows (pairingRow a Z) (pairingRow b Z)).im < (prS x x).re := by
  have hab : prS a b = 0 := by rw [pairing_swap₂, hba, star_zero]
  have hxb : prS x b = 0 := by rw [pairing_swap₂, hbx, star_zero]
  have hax : prS a x = star (prS x a) := pairing_swap₂ x a
  set ra := pairingRow a Z with hra
  set rb := pairingRow b Z with hrb
  set rx := pairingRow x Z with hrx
  have hcomb : ∀ α β : ℂ, star α • ra + star β • rb = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    apply hind
    apply iso_zero Z hZ
    · rw [pairingRow_add, pairingRow_smul, pairingRow_smul]; exact h
    · simp only [pairing_add_left₅, pairing_add_right₃, pairing_smul_left₂, pairing_smul_right₂, haa, hab, hba, hbb]
      simp
  have hra0 : ra ≠ 0 := by
    intro h
    have : a = 0 := iso_zero Z hZ a h (by rw [haa]; simp)
    exact hσ (by rw [this, pairing_zero_right₄])
  have hδ : detTwoRows ra rb ≠ 0 := by
    intro hd
    simp only [detTwoRows] at hd
    have k0 := hcomb (star (rb 0)) (-star (ra 0)) (by
      funext i; fin_cases i <;> simp [star_neg] <;> first | linear_combination hd | linear_combination (-1 : ℂ) * hd | linear_combination (0 : ℂ) * hd)
    have k1 := hcomb (star (rb 1)) (-star (ra 1)) (by
      funext i; fin_cases i <;> simp [star_neg] <;> first | linear_combination hd | linear_combination (-1 : ℂ) * hd | linear_combination (0 : ℂ) * hd)
    apply hra0
    funext i; fin_cases i
    · simpa using k0.2
    · simpa using k1.2
  refine ⟨hδ, ?_⟩
  set v := star (detTwoRows rb rx) • a + star (detTwoRows rx ra) • b + star (detTwoRows ra rb) • x with hv
  have hrv : pairingRow v Z = 0 := by
    rw [hv, pairingRow_add, pairingRow_add, pairingRow_smul, pairingRow_smul, pairingRow_smul, star_star, star_star, star_star]
    exact cross3 ra rb rx
  have hv0 : v ≠ 0 := by
    intro h0
    have : prS a v = star (detTwoRows ra rb) * prS a x := by
      rw [hv]
      simp only [pairing_add_right₃, pairing_smul_right₂, haa, hab]
      ring
    rw [h0, pairing_zero_right₄, hax] at this
    exact mul_ne_zero (star_ne_zero.mpr hδ) (star_ne_zero.mpr hσ) this.symm
  have hpos := orth_pos Z hZ v (by rw [mulVec_eq_star_pairingRow, hrv, star_zero]) hv0
  have hvv : prS v v = -detTwoRows rx rb * star (detTwoRows ra rb) * star (prS x a) +
      detTwoRows ra rb * star (-detTwoRows rx rb) * prS x a + detTwoRows ra rb * star (detTwoRows ra rb) * prS x x := by
    rw [hv, pairing_three_combination_self, haa, hab, hba, hbb, hbx, hxb, hax]
    simp only [star_star, detTwoRows_swap rb rx, neg_neg]
    ring
  exact ineq_alg _ _ _ _ hδ hre (by rw [← hvv]; exact hpos)

end MonodromySignMean
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantNormHolomorphy
open MonodromyMajorant

def hS (x y : RankFourIndex → ℂ) : ℂ := star x ⬝ᵥ (Sfm ℂ *ᵥ y)

def gN (z : Matrix RankFourIndex (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := zᴴ * Sfm ℂ * z

theorem star_frame_splitForm_mulVec (z : Matrix RankFourIndex (Fin 2) ℂ) (v : RankFourIndex → ℂ) :
    star ((zᴴ * Sfm ℂ) *ᵥ v) = star v ᵥ* (Sfm ℂ * z) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_mul, hermitian_splitForm_conjTranspose_eq, Matrix.conjTranspose_conjTranspose]

theorem majorantNormSq_eq_gram_inv (z : Matrix RankFourIndex (Fin 2) ℂ) (v : RankFourIndex → ℂ) :
    majorantNormSq₂ z v = (hS v v).re -
      2 * (star ((zᴴ * Sfm ℂ) *ᵥ v) ⬝ᵥ ((gN z)⁻¹ *ᵥ ((zᴴ * Sfm ℂ) *ᵥ v))).re := by
  rw [star_frame_splitForm_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have e : Sfm ℂ * z * (gN z)⁻¹ * (zᴴ * Sfm ℂ) = Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ := by
    simp only [gN, Matrix.mul_assoc]
  rw [e]
  simp only [majorantNormSq₂, majorantMatrix₂, hS, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    Complex.sub_re, smul_eq_mul]
  simp [Complex.mul_re]

theorem form_frame_mulVec_eq_gram (z : Matrix RankFourIndex (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    hS (z *ᵥ x) (z *ᵥ x) = star x ⬝ᵥ (gN z *ᵥ x) := splitForm_frame_mulVec z x

theorem re_form_frame_mulVec_nonpos (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (x : Fin 2 → ℂ) :
    (hS (z *ᵥ x) (z *ᵥ x)).re ≤ 0 := by
  have h := hz.posSemidef.re_dotProduct_nonneg x
  rw [form_frame_mulVec_eq_gram, gN]
  simp only [Matrix.neg_mulVec, dotProduct_neg, map_neg, RCLike.re_to_complex] at h
  linarith

theorem isUnit_det_frameGram (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : IsUnit (gN z).det := by
  have h := hz.isUnit
  rw [IsUnit.neg_iff] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

theorem majorantNormSq_decomposition₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (v : RankFourIndex → ℂ) :
    ∃ x : Fin 2 → ℂ, x = (gN z)⁻¹ *ᵥ ((zᴴ * Sfm ℂ) *ᵥ v) ∧
      majorantNormSq₂ z v = (hS v v).re - 2 * (hS (z *ᵥ x) (z *ᵥ x)).re ∧
      (hS (z *ᵥ x) (z *ᵥ x)).re = (hS v (z *ᵥ x)).re := by
  set y := (zᴴ * Sfm ℂ) *ᵥ v
  refine ⟨(gN z)⁻¹ *ᵥ y, rfl, ?_⟩
  have hGx : gN z *ᵥ ((gN z)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_frameGram z hz), Matrix.one_mulVec]
  have h1 : hS v (z *ᵥ ((gN z)⁻¹ *ᵥ y)) = star y ⬝ᵥ ((gN z)⁻¹ *ᵥ y) := by
    rw [hS, star_frame_splitForm_mulVec, Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
  have h2 : hS (z *ᵥ ((gN z)⁻¹ *ᵥ y)) (z *ᵥ ((gN z)⁻¹ *ᵥ y)) = star (star y ⬝ᵥ ((gN z)⁻¹ *ᵥ y)) := by
    rw [form_frame_mulVec_eq_gram, hGx, Matrix.star_dotProduct]
  rw [h1, h2, Complex.star_def, Complex.conj_re]
  exact ⟨majorantNormSq_eq_gram_inv z v, rfl⟩

theorem dot_cs (a b : RankFourIndex → ℂ) : ‖star a ⬝ᵥ b‖ ^ 2 ≤ (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re := by
  rw [re_dot, re_dot]
  have h := row_cs (star a) b
  simpa [dotProduct, norm_star] using h

theorem majorantNormSq_eq_of_factor₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (L : Matrix RankFourIndex RankFourIndex ℂ) (hPL : majorantMatrix₂ z = Lᴴ * L) (u : RankFourIndex → ℂ) :
    majorantNormSq₂ z u = (star (L *ᵥ u) ⬝ᵥ (L *ᵥ u)).re := by
  rw [majorantNormSq₂, hPL, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem hS_cs (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (x y : RankFourIndex → ℂ) :
    ‖hS x y‖ ^ 2 ≤ majorantNormSq₂ z x * majorantNormSq₂ z y := by
  obtain ⟨L, Li, h1, h2, hPL⟩ := exists_majorantMatrix_factor₂ z (majorantPosDef_holds₂ z hz)
  have hp := psp z hz
  set M := majorantMatrix₂ z
  set w := Sfm ℂ *ᵥ (M *ᵥ y)
  have e1 : hS x y = star (L *ᵥ x) ⬝ᵥ (L *ᵥ w) := by
    have : Sfm ℂ *ᵥ y = M *ᵥ w := by
      simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hp]
    rw [hS, this, hPL, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have e2 : majorantNormSq₂ z w = majorantNormSq₂ z y := by
    show (star w ⬝ᵥ (M *ᵥ w)).re = (star y ⬝ᵥ (M *ᵥ y)).re
    have hw : star w = star y ᵥ* (M * Sfm ℂ) := by
      rw [Matrix.star_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul, hermitian_majorantMatrix_conjTranspose₂, hermitian_splitForm_conjTranspose_eq]
    rw [hw, ← Matrix.dotProduct_mulVec]
    simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hp]
    rw [Matrix.mul_assoc, splitForm_mul_self₃, Matrix.mul_one]
  rw [e1, majorantNormSq_eq_of_factor₂ z L hPL x, ← e2, majorantNormSq_eq_of_factor₂ z L hPL w]
  exact dot_cs _ _

theorem majorantNormSq_splitForm_majorantMatrix₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (y : RankFourIndex → ℂ) :
    majorantNormSq₂ z (Sfm ℂ *ᵥ (majorantMatrix₂ z *ᵥ y)) = majorantNormSq₂ z y := by
  have hp := psp z hz
  set M := majorantMatrix₂ z
  show (star (Sfm ℂ *ᵥ (M *ᵥ y)) ⬝ᵥ (M *ᵥ (Sfm ℂ *ᵥ (M *ᵥ y)))).re = (star y ⬝ᵥ (M *ᵥ y)).re
  have hw : star (Sfm ℂ *ᵥ (M *ᵥ y)) = star y ᵥ* (M * Sfm ℂ) := by
    rw [Matrix.star_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul, hermitian_majorantMatrix_conjTranspose₂, hermitian_splitForm_conjTranspose_eq]
  rw [hw, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hp]
  rw [Matrix.mul_assoc, splitForm_mul_self₃, Matrix.mul_one]

theorem re_sq_le (a : ℂ) : a.re ^ 2 ≤ ‖a‖ ^ 2 := by
  have h := Complex.abs_re_le_norm a
  nlinarith [abs_nonneg a.re, sq_abs a.re]

theorem re_form_le_majorantNormSq₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (v : RankFourIndex → ℂ) :
    (hS v v).re ≤ majorantNormSq₂ z v := by
  obtain ⟨x, -, e1, -⟩ := majorantNormSq_decomposition₂ z hz v
  have := re_form_frame_mulVec_nonpos z hz x
  linarith

theorem q_le {q m K : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (h : q ^ 2 ≤ m * (K * q)) : q ≤ K * m := by
  by_contra hc
  rw [not_le] at hc
  have hq' : 0 < q := lt_of_le_of_lt (mul_nonneg hK hm) hc
  nlinarith [mul_lt_mul_of_pos_left hc hq']

theorem cmp_up (z₀ z : Matrix RankFourIndex (Fin 2) ℂ) (hz₀ : (-(z₀ᴴ * Sfm ℂ * z₀)).PosDef)
    (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x, majorantNormSq₂ z₀ (z *ᵥ x) ≤ K * -(hS (z *ᵥ x) (z *ᵥ x)).re) (v : RankFourIndex → ℂ) :
    majorantNormSq₂ z v ≤ (1 + 2 * K) * majorantNormSq₂ z₀ v := by
  obtain ⟨x, -, e1, e2⟩ := majorantNormSq_decomposition₂ z hz v
  have hq := re_form_frame_mulVec_nonpos z hz x
  have hcs := hS_cs z₀ hz₀ v (z *ᵥ x)
  have hre := re_sq_le (hS v (z *ᵥ x))
  have hm := majorantNormSq_nonneg₂ z₀ (majorantPosDef_holds₂ z₀ hz₀) v
  have hx := h x
  have hl := re_form_le_majorantNormSq₂ z₀ hz₀ v
  set q := -(hS (z *ᵥ x) (z *ᵥ x)).re
  have hq2 : q ^ 2 ≤ majorantNormSq₂ z₀ v * (K * q) := by
    have : q ^ 2 = (hS v (z *ᵥ x)).re ^ 2 := by rw [← e2]; ring
    rw [this]
    calc _ ≤ _ := hre
      _ ≤ _ := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hm
  have := q_le hm hK hq2
  rw [e1]
  nlinarith

theorem cmp_low (z₀ z : Matrix RankFourIndex (Fin 2) ℂ) (hz₀ : (-(z₀ᴴ * Sfm ℂ * z₀)).PosDef)
    (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ v, majorantNormSq₂ z v ≤ K * majorantNormSq₂ z₀ v) (v : RankFourIndex → ℂ) : majorantNormSq₂ z₀ v ≤ K * majorantNormSq₂ z v := by
  set y := Sfm ℂ *ᵥ (majorantMatrix₂ z₀ *ᵥ v)
  have e1 : (hS v y).re = majorantNormSq₂ z₀ v := by
    simp only [hS, y, majorantNormSq₂, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, splitForm_mul_self₃, Matrix.one_mul]
  have hcs := hS_cs z hz v y
  have hre := re_sq_le (hS v y)
  have hy := h y
  rw [majorantNormSq_splitForm_majorantMatrix₂ z₀ hz₀] at hy
  have hm := majorantNormSq_nonneg₂ z₀ (majorantPosDef_holds₂ z₀ hz₀) v
  have hmz := majorantNormSq_nonneg₂ z (majorantPosDef_holds₂ z hz) v
  rw [e1] at hre
  apply q_le hmz hK
  calc _ ≤ _ := hre
    _ ≤ _ := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left hy hmz

end MajorantNormHolomorphy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology Metric
noncomputable section
namespace UniformisedCompactification
namespace MajorantNormHolomorphy

def refl (c : ℝ) (u₀ : ℂ) : ℂ := ⟨u₀.re, 2 * c - u₀.im⟩

def cay (c : ℝ) (u₀ q : ℂ) : ℂ := (u₀.re : ℂ) + c * Complex.I + (u₀.im - c : ℝ) * Complex.I * ((1 + q) / (1 - q))

theorem lt_im_cayley_of_norm_lt_one (c : ℝ) (u₀ q : ℂ) (hc : c < u₀.im) (hq : ‖q‖ < 1) : c < (cay c u₀ q).im := by
  have hn : Complex.normSq q < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg q]
  have h1 : (1 - q) ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hq; simp at hq
  have hN : 0 < Complex.normSq (1 - q) := Complex.normSq_pos.mpr h1
  have hre : 0 < ((1 + q) / (1 - q)).re := by
    rw [Complex.div_re]
    rw [Complex.normSq_apply] at hn
    have : (1 + q).re * (1 - q).re / Complex.normSq (1 - q) + (1 + q).im * (1 - q).im / Complex.normSq (1 - q)
        = (1 - (q.re * q.re + q.im * q.im)) / Complex.normSq (1 - q) := by
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
        Complex.sub_im]
      field_simp; ring
    rw [this]; apply div_pos <;> linarith
  simp only [cay, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, Complex.mul_re]
  nlinarith [mul_pos (sub_pos.mpr hc) hre]

theorem cayley_moebius_eq (c : ℝ) (u₀ u : ℂ) (hc : c < u₀.im) (hu : c < u.im) :
    cay c u₀ ((u - u₀) / (u - refl c u₀)) = u := by
  have hr : u - refl c u₀ ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [refl] at this; linarith
  have e1 : u₀ - refl c u₀ = 2 * ((u₀.im - c : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [refl] <;> ring
  have e2 : u₀ + refl c u₀ = 2 * (u₀.re : ℂ) + 2 * (c : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [refl] <;> ring
  have ha : ((u₀.im - c : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith
  have h1 : 1 - (u - u₀) / (u - refl c u₀) = 2 * ((u₀.im - c : ℝ) : ℂ) * Complex.I / (u - refl c u₀) := by
    rw [← e1]; field_simp; ring
  have h2 : 1 + (u - u₀) / (u - refl c u₀) = (2 * u - (u₀ + refl c u₀)) / (u - refl c u₀) := by
    field_simp; ring
  rw [cay, h1, h2, e2]
  field_simp
  ring

theorem refl_lt (c : ℝ) (u₀ u : ℂ) (hc : c < u₀.im) (hu : c < u.im) : ‖u - u₀‖ < ‖u - refl c u₀‖ := by
  have h : ‖u - u₀‖ ^ 2 < ‖u - refl c u₀‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [refl]
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hu)]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h

theorem schwarz_lemma_halfPlane (f : ℂ → ℂ) (c : ℝ) (u₀ : ℂ) (hc : c < u₀.im) (hf : DifferentiableOn ℂ f {u | c < u.im})
    (hb : ∀ u, c < u.im → ‖f u‖ ≤ 1) (h0 : f u₀ = 0) (u : ℂ) (hu : c < u.im) :
    ‖f u‖ * ‖u - refl c u₀‖ ≤ ‖u - u₀‖ := by
  have hO : IsOpen {u : ℂ | c < u.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmaps : Set.MapsTo (cay c u₀) (ball 0 1) {u | c < u.im} := fun q hq =>
    lt_im_cayley_of_norm_lt_one c u₀ q hc (by simpa using hq)
  have hd : DifferentiableOn ℂ (f ∘ cay c u₀) (ball 0 1) := by
    apply hf.comp _ hmaps
    intro q hq
    have hq' : ‖q‖ < 1 := by simpa using hq
    have h1 : (1 - q) ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [← h] at hq'; simp at hq'
    apply DifferentiableAt.differentiableWithinAt
    unfold cay
    fun_prop (disch := exact h1)
  have hm : Set.MapsTo (f ∘ cay c u₀) (ball 0 1) (closedBall 0 1) := fun q hq => by
    simpa using hb _ (hmaps hq)
  have hz : (f ∘ cay c u₀) 0 = 0 := by
    have : cay c u₀ 0 = u₀ := by
      apply Complex.ext <;> simp [cay]
    simp [this, h0]
  set q := (u - u₀) / (u - refl c u₀)
  have hr : 0 < ‖u - refl c u₀‖ := lt_of_le_of_lt (norm_nonneg _) (refl_lt c u₀ u hc hu)
  have hq : ‖q‖ < 1 := by
    rw [norm_div, div_lt_one hr]; exact refl_lt c u₀ u hc hu
  have hs := Complex.norm_le_norm_of_mapsTo_ball hd hm hz hq
  rw [Function.comp_apply, cayley_moebius_eq c u₀ u hc hu, norm_div, le_div_iff₀ hr] at hs
  exact hs

end MajorantNormHolomorphy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantNormHolomorphy
open MonodromyMajorant

section diff
variable {s : Set ℂ} {l m n : Type} [Fintype m] [Fintype n]

def EDf (s : Set ℂ) (A : ℂ → Matrix l m ℂ) : Prop := ∀ i j, DifferentiableOn ℂ (fun u => A u i j) s

def VDf (s : Set ℂ) (v : ℂ → m → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun u => v u i) s

theorem entrywiseDifferentiable_mul₂ {A : ℂ → Matrix l m ℂ} {B : ℂ → Matrix m n ℂ} (hA : EDf s A) (hB : EDf s B) :
    EDf s (fun u => A u * B u) := fun i j => by
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (hA i k).fun_mul (hB k j)

theorem entrywiseDifferentiable_const₂ (A : Matrix l m ℂ) : EDf s (fun _ => A) := fun _ _ => differentiableOn_const _

theorem vectorDifferentiable_mulVec {A : ℂ → Matrix l n ℂ} {v : ℂ → n → ℂ} (hA : EDf s A) (hv : VDf s v) :
    VDf s (fun u => A u *ᵥ v u) := fun i => by
  simp only [Matrix.mulVec, dotProduct]
  exact DifferentiableOn.fun_sum fun k _ => (hA i k).fun_mul (hv k)

theorem vectorDifferentiable_const (v : m → ℂ) : VDf s (fun _ => v) := fun _ => differentiableOn_const _

theorem entrywiseDifferentiable_inv₂ {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hA : EDf s A) (hdet : ∀ u ∈ s, (A u).det ≠ 0) :
    EDf s (fun u => (A u)⁻¹) := by
  intro i j
  have hd : DifferentiableOn ℂ (fun u => (A u).det) s := by
    simp only [Matrix.det_fin_two]; exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have hi : DifferentiableOn ℂ (fun u => ((A u).det)⁻¹) s := hd.inv hdet
  have e : ∀ u, (A u)⁻¹ i j = ((A u).det)⁻¹ * (A u).adjugate i j := fun u => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  simp only [e]
  apply hi.mul
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> exact hA _ _

theorem hS_diff {v : ℂ → RankFourIndex → ℂ} (hv : VDf s v) (b : RankFourIndex → ℂ) :
    DifferentiableOn ℂ (fun u => hS b (v u)) s := by
  simp only [hS, dotProduct, Matrix.mulVec]
  exact DifferentiableOn.fun_sum fun i _ => (differentiableOn_const _).fun_mul
    (DifferentiableOn.fun_sum fun k _ => (differentiableOn_const _).fun_mul (hv k))

end diff

section proj
variable (z₀ : Matrix RankFourIndex (Fin 2) ℂ)

theorem hS_add_left (x y w : RankFourIndex → ℂ) : hS (x + y) w = hS x w + hS y w := by
  simp [hS, star_add, add_dotProduct]

theorem hS_add_right (x y w : RankFourIndex → ℂ) : hS w (x + y) = hS w x + hS w y := by
  simp [hS, Matrix.mulVec_add, dotProduct_add]

theorem frameCovector_mulVec_frame (x : Fin 2 → ℂ) : (z₀ᴴ * Sfm ℂ) *ᵥ (z₀ *ᵥ x) = gN z₀ *ᵥ x := by
  rw [Matrix.mulVec_mulVec, gN]

def prj (n : RankFourIndex → ℂ) : RankFourIndex → ℂ := z₀ *ᵥ ((gN z₀)⁻¹ *ᵥ ((z₀ᴴ * Sfm ℂ) *ᵥ n))

variable (hz₀ : (-(z₀ᴴ * Sfm ℂ * z₀)).PosDef)
include hz₀

theorem frameCovector_mulVec_proj (n : RankFourIndex → ℂ) : (z₀ᴴ * Sfm ℂ) *ᵥ prj z₀ n = (z₀ᴴ * Sfm ℂ) *ᵥ n := by
  rw [prj, frameCovector_mulVec_frame, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_frameGram z₀ hz₀), Matrix.one_mulVec]

theorem frameCovector_mulVec_sub_proj (n : RankFourIndex → ℂ) : (z₀ᴴ * Sfm ℂ) *ᵥ (n - prj z₀ n) = 0 := by
  rw [Matrix.mulVec_sub, frameCovector_mulVec_proj z₀ hz₀, sub_self]

theorem majorantNormSq_of_orthogonal (b : RankFourIndex → ℂ) (hb : (z₀ᴴ * Sfm ℂ) *ᵥ b = 0) : majorantNormSq₂ z₀ b = (hS b b).re := by
  rw [majorantNormSq_eq_gram_inv, hb]; simp

theorem majorantNormSq_orthogonal_split (n : RankFourIndex → ℂ) :
    majorantNormSq₂ z₀ n = (hS (n - prj z₀ n) (n - prj z₀ n)).re - (hS (prj z₀ n) (prj z₀ n)).re ∧
    (hS n n).re = (hS (n - prj z₀ n) (n - prj z₀ n)).re + (hS (prj z₀ n) (prj z₀ n)).re := by
  set a := prj z₀ n
  set b := n - a
  have hb := frameCovector_mulVec_sub_proj z₀ hz₀ n
  have c1 := cross0 z₀ ((gN z₀)⁻¹ *ᵥ ((z₀ᴴ * Sfm ℂ) *ᵥ n)) b hb
  have hab : hS a b = 0 := c1.2
  have hba : hS b a = 0 := c1.1
  have hn : n = a + b := by simp [b]
  have hnn : hS n n = hS a a + hS b b := by
    rw [hn, hS_add_left, hS_add_right, hS_add_right, hab, hba]; ring
  obtain ⟨x, rfl, e1, -⟩ := majorantNormSq_decomposition₂ z₀ hz₀ n
  refine ⟨?_, by rw [hnn, Complex.add_re]; ring⟩
  have hx : z₀ *ᵥ ((gN z₀)⁻¹ *ᵥ ((z₀ᴴ * Sfm ℂ) *ᵥ n)) = a := rfl
  rw [e1, hx, hnn, Complex.add_re]; ring

end proj

end MajorantNormHolomorphy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantNormHolomorphy
open MonodromyMajorant

theorem x_det (z₀ z : Matrix RankFourIndex (Fin 2) ℂ) (hz₀ : (-(z₀ᴴ * Sfm ℂ * z₀)).PosDef)
    (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : (z₀ᴴ * Sfm ℂ * z).det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hn : (z₀ᴴ * Sfm ℂ) *ᵥ (z *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec]; exact hx
  have hneg := re_form_frame_mulVec_nonpos z hz x
  have hzero : z *ᵥ x = 0 := by
    by_contra hne
    have := orth_pos z₀ hz₀ _ hn hne
    exact absurd hneg (not_le.mpr this)
  have hp := hz.re_dotProduct_pos hx0
  have e : (star x ⬝ᵥ (zᴴ * Sfm ℂ * z) *ᵥ x) = 0 := by
    have := form_frame_mulVec_eq_gram z x
    rw [hzero] at this
    rw [gN] at this
    rw [← this]; simp [hS]
  simp only [Matrix.neg_mulVec, dotProduct_neg, e] at hp
  simp at hp

section
variable (z : ℂ → Matrix RankFourIndex (Fin 2) ℂ) (c : ℝ) (u₀ : ℂ) (hc : c < u₀.im)
  (hd : EDf {u | c < u.im} z) (hn : ∀ u, c < u.im → (-((z u)ᴴ * Sfm ℂ * z u)).PosDef)

def nfP (c₁ : Fin 2 → ℂ) (u : ℂ) : RankFourIndex → ℂ := z u *ᵥ ((((z u₀)ᴴ * Sfm ℂ) * z u)⁻¹ *ᵥ c₁)

include hc hn in
theorem frameCovector_normalisedPoint (c₁ : Fin 2 → ℂ) (u : ℂ) (hu : c < u.im) :
    ((z u₀)ᴴ * Sfm ℂ) *ᵥ nfP z u₀ c₁ u = c₁ := by
  have hdet := x_det (z u₀) (z u) (hn u₀ hc) (hn u hu)
  rw [nfP, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

include hc hd hn in
theorem differentiable_normalisedPoint (c₁ : Fin 2 → ℂ) : VDf {u | c < u.im} (nfP z u₀ c₁) :=
  vectorDifferentiable_mulVec hd (vectorDifferentiable_mulVec (entrywiseDifferentiable_inv₂ (entrywiseDifferentiable_mul₂ (entrywiseDifferentiable_const₂ _) hd)
    fun u hu => x_det (z u₀) (z u) (hn u₀ hc) (hn u hu)) (vectorDifferentiable_const c₁))

include hc hn in
theorem normalisedPoint_orthogonal_bound (n : RankFourIndex → ℂ) (u : ℂ) (hu : c < u.im) :
    ‖hS (n - prj (z u₀) n) (nfP z u₀ (((z u₀)ᴴ * Sfm ℂ) *ᵥ n) u)‖ ^ 2 ≤
      (hS (n - prj (z u₀) n) (n - prj (z u₀) n)).re * -(hS (prj (z u₀) n) (prj (z u₀) n)).re := by
  have hz₀ := hn u₀ hc
  set z₀ := z u₀
  set a := prj z₀ n
  set b := n - a
  set m := nfP z u₀ ((z₀ᴴ * Sfm ℂ) *ᵥ n) u
  have hb : (z₀ᴴ * Sfm ℂ) *ᵥ b = 0 := frameCovector_mulVec_sub_proj z₀ hz₀ n
  have hm : (z₀ᴴ * Sfm ℂ) *ᵥ m = (z₀ᴴ * Sfm ℂ) *ᵥ n := frameCovector_normalisedPoint z c u₀ hc hn _ u hu
  have hpm : prj z₀ m = a := by simp only [a, prj, hm]
  have hbm : (z₀ᴴ * Sfm ℂ) *ᵥ (m - a) = 0 := by rw [← hpm]; exact frameCovector_mulVec_sub_proj z₀ hz₀ m
  have hba : hS b a = 0 := (cross0 z₀ _ b hb).1
  have e1 : hS b m = hS b (m - a) := by
    have : m = a + (m - a) := by simp
    conv_lhs => rw [this]
    rw [hS_add_right, hba, zero_add]
  have hcs := hS_cs z₀ hz₀ b (m - a)
  rw [majorantNormSq_of_orthogonal z₀ hz₀ b hb, majorantNormSq_of_orthogonal z₀ hz₀ _ hbm] at hcs
  have h2 := (majorantNormSq_orthogonal_split z₀ hz₀ m).2
  rw [hpm] at h2
  have h3 := re_form_frame_mulVec_nonpos (z u) (hn u hu) ((((z₀ᴴ * Sfm ℂ) * z u)⁻¹ *ᵥ ((z₀ᴴ * Sfm ℂ) *ᵥ n)))
  have h4 : (hS m m).re ≤ 0 := h3
  have hbn : 0 ≤ (hS b b).re := by
    rw [← majorantNormSq_of_orthogonal z₀ hz₀ b hb]; exact majorantNormSq_nonneg₂ z₀ (majorantPosDef_holds₂ z₀ hz₀) b
  rw [e1]
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ hbn)
  linarith

include hc hd hn in
theorem schwarz_ball_coordinate (u₁ : ℂ) (hu₁ : c < u₁.im) (x₁ : Fin 2 → ℂ) :
    (hS (z u₁ *ᵥ x₁ - prj (z u₀) (z u₁ *ᵥ x₁)) (z u₁ *ᵥ x₁ - prj (z u₀) (z u₁ *ᵥ x₁))).re *
        ‖u₁ - refl c u₀‖ ^ 2 ≤
      -(hS (prj (z u₀) (z u₁ *ᵥ x₁)) (prj (z u₀) (z u₁ *ᵥ x₁))).re * ‖u₁ - u₀‖ ^ 2 := by
  have hz₀ := hn u₀ hc
  have hbd := fun u hu => normalisedPoint_orthogonal_bound z c u₀ hc hn (z u₁ *ᵥ x₁) u hu
  have hdf := differentiable_normalisedPoint z c u₀ hc hd hn (((z u₀)ᴴ * Sfm ℂ) *ᵥ (z u₁ *ᵥ x₁))
  have hm₁ : nfP z u₀ (((z u₀)ᴴ * Sfm ℂ) *ᵥ (z u₁ *ᵥ x₁)) u₁ = z u₁ *ᵥ x₁ := by
    have hdet := x_det (z u₀) (z u₁) hz₀ (hn u₁ hu₁)
    have e : ((z u₀)ᴴ * Sfm ℂ) *ᵥ (z u₁ *ᵥ x₁) = ((z u₀)ᴴ * Sfm ℂ * z u₁) *ᵥ x₁ := Matrix.mulVec_mulVec _ _ _
    rw [nfP, e, Matrix.mulVec_mulVec x₁ ((z u₀)ᴴ * Sfm ℂ * z u₁)⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  set z₀ := z u₀
  set n := z u₁ *ᵥ x₁
  set a := prj z₀ n
  set b := n - a
  set mf := nfP z u₀ ((z₀ᴴ * Sfm ℂ) *ᵥ n)
  set β := (hS b b).re
  set α := -(hS a a).re
  have hb : (z₀ᴴ * Sfm ℂ) *ᵥ b = 0 := frameCovector_mulVec_sub_proj z₀ hz₀ n
  have hβ0 : 0 ≤ β := by
    show 0 ≤ (hS b b).re
    rw [← majorantNormSq_of_orthogonal z₀ hz₀ b hb]; exact majorantNormSq_nonneg₂ z₀ (majorantPosDef_holds₂ z₀ hz₀) b
  have hnn : (hS n n).re ≤ 0 := re_form_frame_mulVec_nonpos (z u₁) (hn u₁ hu₁) x₁
  have hsp := (majorantNormSq_orthogonal_split z₀ hz₀ n).2
  have hαβ : β ≤ α := by simp only [β, α, a, b] at *; linarith
  rcases hβ0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact mul_nonneg (by linarith) (by positivity)
  have hαp : 0 < α := by linarith
  set R := Real.sqrt (β * α)
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hpos hαp)
  have hR2 : R ^ 2 = β * α := Real.sq_sqrt (mul_pos hpos hαp).le
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hdiff : DifferentiableOn ℂ (fun u => hS b (mf u) / (R : ℂ)) {u | c < u.im} :=
    (hS_diff hdf b).div_const _
  have hbound : ∀ u, c < u.im → ‖hS b (mf u) / (R : ℂ)‖ ≤ 1 := fun u hu => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR,
      ← pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero, hR2]
    exact hbd u hu
  have hzero : hS b (mf u₀) / (R : ℂ) = 0 := by
    have : hS b (mf u₀) = 0 := (cross0 z₀ _ b hb).1
    rw [this, zero_div]
  have sw := schwarz_lemma_halfPlane _ c u₀ hc hdiff hbound hzero u₁ hu₁
  have hba : hS b a = 0 := (cross0 z₀ _ b hb).1
  have e1 : hS b (mf u₁) = hS b b := by
    have : mf u₁ = a + b := by
      rw [hm₁]; simp [b]
    rw [this, hS_add_right, hba, zero_add]
  simp only [e1] at sw
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le] at sw
  have hle : β ≤ ‖hS b b‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have h5 : β * ‖u₁ - refl c u₀‖ ≤ R * ‖u₁ - u₀‖ := by
    have h6 : ‖hS b b‖ * ‖u₁ - refl c u₀‖ ≤ R * ‖u₁ - u₀‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR] at sw
      linarith
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans h6
  have h7 := pow_le_pow_left₀ (by positivity) h5 2
  rw [mul_pow, mul_pow, hR2] at h7
  have h8 : β * (β * ‖u₁ - refl c u₀‖ ^ 2) ≤ β * (α * ‖u₁ - u₀‖ ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h8 hpos

include hc hd hn in
theorem schwarz_majorant_bound (u₁ : ℂ) (hu₁ : c < u₁.im) (x₁ : Fin 2 → ℂ) :
    majorantNormSq₂ (z u₀) (z u₁ *ᵥ x₁) * (‖u₁ - refl c u₀‖ ^ 2 - ‖u₁ - u₀‖ ^ 2) ≤
      (‖u₁ - refl c u₀‖ ^ 2 + ‖u₁ - u₀‖ ^ 2) * -(hS (z u₁ *ᵥ x₁) (z u₁ *ᵥ x₁)).re := by
  have h := schwarz_ball_coordinate z c u₀ hc hd hn u₁ hu₁ x₁
  obtain ⟨e1, e2⟩ := majorantNormSq_orthogonal_split (z u₀) (hn u₀ hc) (z u₁ *ᵥ x₁)
  rw [e1, e2]
  nlinarith

end

end MajorantNormHolomorphy
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MonodromySignMean
open MonodromyMajorant
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

omit [IsCMField F] in
theorem differentiableOn_pairingRow {Zf : ℂ → Frame₃ F} {s : Set ℂ} (h : DifferentiableOn ℂ Zf s) (w : InfinitePlace F)
    (y : RankFourIndex → ℂ) (j : Fin 2) : DifferentiableOn ℂ (fun u => pairingRow y (Zf u w) j) s := by
  have e : (fun u => pairingRow y (Zf u w) j) = fun u => ∑ i, (star y ᵥ* Sfm ℂ) i * Zf u w i j := by
    funext u; simp only [pairingRow, Matrix.vecMul, dotProduct]
  rw [e]
  exact DifferentiableOn.fun_sum fun i _ => (differentiableOn_const _).mul (SchwarzPickHalfPlane.differentiableOn_frame_entry₂ h w i j)

omit [IsCMField F] in
theorem differentiableOn_detTwoRows {Zf : ℂ → Frame₃ F} {s : Set ℂ} (h : DifferentiableOn ℂ Zf s) (w : InfinitePlace F)
    (y y' : RankFourIndex → ℂ) : DifferentiableOn ℂ (fun u => detTwoRows (pairingRow y (Zf u w)) (pairingRow y' (Zf u w))) s := by
  simp only [detTwoRows]
  exact ((differentiableOn_pairingRow h w y 0).mul (differentiableOn_pairingRow h w y' 1)).sub ((differentiableOn_pairingRow h w y 1).mul (differentiableOn_pairingRow h w y' 0))

theorem re_zero {E : Matrix RankFourIndex RankFourIndex ℂ} (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (x : RankFourIndex → ℂ) :
    (prS x (E *ᵥ x)).re = 0 := by
  have e1 := pairing_swap₂ x (E *ᵥ x)
  have e2 := prS_E h3 x x
  have := congrArg Complex.re (e1.symm.trans e2)
  simp at this
  linarith

theorem sign_abs (Z : ℂ → Matrix RankFourIndex (Fin 2) ℂ) (c : ℝ) {E : Matrix RankFourIndex RankFourIndex ℂ}
    (h3 : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hsq : E * E = 0)
    (hd : ∀ y y', DifferentiableOn ℂ (fun u => detTwoRows (pairingRow y (Z u)) (pairingRow y' (Z u))) {u | c < u.im})
    (hneg : ∀ u : ℂ, c < u.im → (-((Z u)ᴴ * Sfm ℂ * Z u)).PosDef)
    (hmon : ∀ u : ℂ, c < u.im → ∃ h : Matrix (Fin 2) (Fin 2) ℂ, h.det ≠ 0 ∧ Z (u + 1) = (1 + E) * Z u * h)
    (x : RankFourIndex → ℂ) : 0 ≤ (prS x (E *ᵥ x)).im := by
  by_contra hlt
  push Not at hlt
  have hre := re_zero h3 x
  set a := E *ᵥ x with ha
  have hσ : prS x a ≠ 0 := fun h => by rw [h] at hlt; simp at hlt
  obtain ⟨b, hEb, hbb, hba, hbx, hind⟩ := exists_b h3 hsq x hσ
  have haa : prS a a = 0 := pairing_mulVec_mulVec_eq_zero h3 hsq x x
  have hEa : E *ᵥ a = 0 := by rw [ha, Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec]
  have hfr := fun u hu => frame_ineq (Z u) (hneg u hu) haa hbb hba hbx hind hσ hre
  have hM : Sfm ℂ * (1 + E) = (1 - E)ᴴ * Sfm ℂ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, h3, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, sub_neg_eq_add]
  have hda : (1 - E) *ᵥ a = a := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hEa, sub_zero]
  have hdb : (1 - E) *ᵥ b = b := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hEb, sub_zero]
  have hdx : (1 - E) *ᵥ x = x - a := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hstep : ∀ u : ℂ, c < u.im →
      detTwoRows (pairingRow x (Z (u + 1))) (pairingRow b (Z (u + 1))) / detTwoRows (pairingRow a (Z (u + 1))) (pairingRow b (Z (u + 1))) =
        detTwoRows (pairingRow x (Z u)) (pairingRow b (Z u)) / detTwoRows (pairingRow a (Z u)) (pairingRow b (Z u)) - 1 := by
    intro u hu
    obtain ⟨h, hdet, hz⟩ := hmon u hu
    have hd0 := (hfr u hu).1
    rw [hz, pairingRow_monodromy hM, pairingRow_monodromy hM, pairingRow_monodromy hM, hda, hdb, hdx, detTwoRows_vecMul, detTwoRows_vecMul, pairingRow_sub, detTwoRows_sub]
    field_simp
  have hs : 2 * (prS x a).im < 0 := by linarith
  refine no_bound (fun u => -(detTwoRows (pairingRow x (Z u)) (pairingRow b (Z u)) / detTwoRows (pairingRow a (Z u)) (pairingRow b (Z u)) + u))
    c (-(prS x x).re / (2 * (prS x a).im)) ?_ ?_ ?_
  · exact (((hd x b).div (hd a b) fun u hu => (hfr u hu).1).add differentiableOn_id).neg
  · intro u hu
    rw [hstep u hu]; ring
  · intro u hu
    have h1 := (hfr u hu).2
    simp only [Complex.neg_im, Complex.add_im]
    rw [le_div_iff_of_neg hs]
    nlinarith [h1]

end MonodromySignMean

open MonodromySignMean MonodromyMajorant in
theorem monodromySignSemidefinite_holds (F : Type) [Field F] [NumberField F] [IsCMField F] : MonodromySignSemidefinite F := by
  intro Zf c T hU harc _ hnil w
  set E := (T - 1).map w.embedding with hE
  have hT' : T.map w.embedding = 1 + E := by
    ext i j; by_cases h : i = j <;> simp [hE, h]
  have hU' := uni_map hU w
  rw [hT'] at hU'
  have hsq : E * E = 0 := by rw [hE, ← Matrix.map_mul, hnil]; simp
  have h3 := e_skew E hU' hsq
  have hsign := sign_abs (fun u => Zf u w) c h3 hsq (fun y y' => differentiableOn_detTwoRows harc.hol w y y')
    (fun u hu => harc.neg u hu w) (fun u hu => by
      obtain ⟨h, hd, hz⟩ := harc.mon u hu
      refine ⟨h w, Finset.prod_ne_zero_iff.mp hd w (Finset.mem_univ w), ?_⟩
      have := congrFun hz w
      simp only [changeFrame₃, actF] at this
      rw [this, hT'])
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · show ((-Complex.I) • (Sfm ℂ * E))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hermitian_splitForm_conjTranspose_eq, h3]
    simp [smul_neg, neg_smul]
  · have e : star x ⬝ᵥ (((-Complex.I) • (Sfm ℂ * E)) *ᵥ x) = -Complex.I * prS x (E *ᵥ x) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, prS, Matrix.mulVec_mulVec]
    have h1 := hsign x
    have h2 := re_zero h3 x
    rw [e, Complex.le_def]
    simp [h2, h1]

end UniformisedCompactification
end
end
