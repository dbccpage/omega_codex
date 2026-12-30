import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Defs
import Gln.GaussianModel.AllRanks.Values.Rank.Forms
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.GaussianLaws
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.𝔸 Grand.Value.Rank
open Matrix hiding vec
open Complex (I)

variable {n k : ℕ}

structure Complexify (n k : ℕ) where
  e : (Fin n → ℝ) ≃ₗ[ℝ] Vec k
  f : (Fin n → ℤ) ≃+ Atom k
  comm (v : Fin n → ℤ) : e (fun i => v i) = atomVec (f v)

theorem int_single (i : Fin n) {R : Type} [Ring R] : (fun a => ((Pi.single i 1 : Fin n → ℤ) a : R)) = Pi.single i 1 := by
  ext a; by_cases e : a = i <;> simp [e]

theorem exists_complexify (f : (Fin n → ℤ) ≃+ Atom k) : ∃ K : Complexify n k, K.f = f := by
  let A : Atom k →+ Vec k := GaussianInt.toComplex.toAddMonoidHom.compLeft _
  let B : (Fin n → ℤ) →+ Fin n → ℝ := (Int.castAddHom ℝ).compLeft _
  let L := Fintype.linearCombination ℝ fun i => A (f (Pi.single i 1))
  let L' : Vec k →ₗ[ℝ] Fin n → ℝ := ∑ a, ((Complex.reLm ∘ₗ .proj a).smulRight (B (f.symm (Pi.single a 1))) +
    (Complex.imLm ∘ₗ .proj a).smulRight (B (f.symm (Pi.single a ⟨0, 1⟩))))
  have h (v : Fin n → ℤ) : L (B v) = A (f v) := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_zsmul, L, Fintype.linearCombination_apply, ← Int.cast_smul_eq_zsmul ℝ]; rfl
  have h' (t : Atom k) : L' (A t) = B (f.symm t) := by
    have : t = ∑ a, ((t a).re • Pi.single a 1 + (t a).im • Pi.single a ⟨0, 1⟩) := by
      ext a <;> simp [Finset.sum_add_distrib, Pi.single_apply]
    conv_rhs => rw [this]
    simp only [map_sum, map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    simp [L', A]
  refine ⟨⟨.ofLinearMap L L' ((Pi.basis fun _ => Complex.basisOneI).ext fun ⟨a, i⟩ => ?_)
    ((Pi.basisFun ℝ _).ext fun i => ?_), f, h⟩, rfl⟩
  · have : Pi.basis (fun _ : Fin k => Complex.basisOneI) ⟨a, i⟩ = A (Pi.single a (![1, ⟨0, 1⟩] i)) := by
      ext b; by_cases e : b = a <;> fin_cases i <;> simp [A, e, GaussianInt.toComplex_def']
    simp [this, h, h']
  · rw [Pi.basisFun_apply, ← show B (Pi.single i 1) = _ from int_single i]; simp [h, h']

namespace Complexify

variable (K : Complexify n k)

def rot : Matrix (Fin n) (Fin n) ℤ := of fun a i => K.f.symm ((⟨0, 1⟩ : GaussianInt) • K.f (Pi.single i 1)) a

def J : Matrix (Fin n) (Fin n) ℝ := K.rot.map Int.cast

@[simp] theorem e_J (v) : K.e (K.J *ᵥ v) = I • K.e v := by
  refine LinearMap.congr_fun (f := K.e ∘ₗ K.J.mulVecLin) (g := I • K.e.toLinearMap) ((Pi.basisFun ℝ _).ext fun i => ?_) v
  simp only [LinearMap.comp_apply, mulVecLin_apply, Pi.basisFun_apply, mulVec_single_one, LinearMap.smul_apply, LinearEquiv.coe_coe]
  rw [← int_single i, K.comm]
  refine (K.comm (K.f.symm _)).trans ?_
  ext; simp [atomVec, GaussianInt.toComplex_def']

theorem J_sq : K.J * K.J = -1 := ext_iff_mulVec.2 fun v => K.e.injective (by
  rw [← mulVec_mulVec, e_J, e_J]; simp [smul_smul, neg_mulVec])

end Complexify

structure Represents (K : Complexify n k) (b : BallForms n n) (x : Point k) : Prop where
  pos (v) : K.e (b.g *ᵥ v) = of x.1 *ᵥ K.e v
  quad (v) : b.quad v = ‖x.2.2 ⬝ᵥ K.e v‖ ^ 2
  blur (ξ) : ξ ⬝ᵥ b.q' *ᵥ ξ = (ξ ⬝ᵥ K.e.symm x.2.1) ^ 2 + (ξ ⬝ᵥ K.e.symm (I • x.2.1)) ^ 2

theorem exists_square {q J : Matrix (Fin n) (Fin n) ℝ} (p : q.PosSemidef) (r : q.rank ≤ 2) (sq : J * J = -1)
    (inv : Jᵀ * q * J = q) : ∃ u : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ t, t ⬝ᵥ q *ᵥ t = u t ^ 2 + u (J *ᵥ t) ^ 2 := by
  obtain ⟨l, hl⟩ := exists_complex p r
  have h (t) : ‖l (J *ᵥ t)‖ ^ 2 = ‖l t‖ ^ 2 := by
    rw [← hl, ← hl]; conv_rhs => rw [← inv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨Complex.reLm ∘ₗ l, fun t => ?_⟩
  have a := h t
  have b := h (J *ᵥ t + t)
  simp only [mulVec_add, mulVec_mulVec, sq, neg_mulVec, one_mulVec, map_add, map_neg] at b
  obtain e | e := eq_mul_or (u := l (J *ᵥ t)) (v := l t) (s := I) (by simpa using a)
    (by simp [Complex.sq_norm, Complex.normSq_apply] at a b ⊢; linarith) <;>
  · simp [hl, sub_eq_zero.1 e, Complex.sq_norm, Complex.normSq_apply]; ring

theorem exists_represents (K : Complexify n k) {b : BallForms n n} (r : b.q.rank ≤ 2) (r' : b.q'.rank ≤ 2)
    (hg : b.g * K.J = K.J * b.g) (hq : K.Jᵀ * b.q * K.J = b.q) (hq' : K.J * b.q' * K.Jᵀ = b.q') :
    ∃ x, Represents K b x := by
  obtain ⟨u, hu⟩ := exists_square b.q_nonneg r K.J_sq hq
  obtain ⟨v, hv⟩ := exists_square (J := K.Jᵀ) b.q'_nonneg r' (by simp [← transpose_mul, K.J_sq]) hq'
  have lin (L : (Fin n → ℝ) →ₗ[ℝ] ℂ) (h : ∀ t, L (K.J *ᵥ t) = I * L t) : ∃ α : Vec k, ∀ t, L t = α ⬝ᵥ K.e t := by
    refine ⟨fun a => L (K.e.symm (Pi.single a 1)), fun t => ?_⟩
    have : t = ∑ a, ((K.e t a).re • K.e.symm (Pi.single a 1) + (K.e t a).im • K.J *ᵥ K.e.symm (Pi.single a 1)) :=
      K.e.injective (by ext a; simp [Finset.sum_add_distrib, Pi.single_apply])
    conv_lhs => rw [this]
    simp only [map_sum, map_add, map_smul, h, dotProduct, Complex.real_smul]
    exact Finset.sum_congr rfl fun a _ => by linear_combination L (K.e.symm (Pi.single a 1)) * (K.e t a).re_add_im
  choose g G using fun a => lin (.proj a ∘ₗ K.e.toLinearMap ∘ₗ b.g.mulVecLin) fun t => by
    change K.e (b.g *ᵥ K.J *ᵥ t) a = _
    rw [mulVec_mulVec, hg, ← mulVec_mulVec, K.e_J]; rfl
  obtain ⟨α, hα⟩ := lin (u.smulRight 1 - (u ∘ₗ K.J.mulVecLin).smulRight I) fun t => by
    simp [K.J_sq, neg_mulVec, Complex.ext_iff]
  obtain ⟨p, hp⟩ : ∃ p, ∀ ξ, v ξ = ξ ⬝ᵥ p := ⟨_, v.pi_apply_eq_sum_univ⟩
  refine ⟨(g, K.e p, α), fun t => funext fun a => G a t, fun t => ?_, fun ξ => ?_⟩
  · rw [← hα, BallForms.quad, hu]; simp [Complex.sq_norm, Complex.normSq_apply]; ring
  · rw [hv, hp, hp, ← K.e_J, K.e.symm_apply_apply, K.e.symm_apply_apply, mulVec_transpose, dotProduct_mulVec]

namespace Represents

variable {K : Complexify n k} {b : BallForms n n} {x : Point k} (h : Represents K b x)
include h

theorem exists_blur : ∃ B : Matrix (Fin n) (Fin 2) ℝ, b.q' = B * Bᵀ ∧ ∀ y, K.e (B *ᵥ y) = (y 0 + y 1 * I) • x.2.1 := by
  let B := of ![K.e.symm x.2.1, K.e.symm (I • x.2.1)]
  refine ⟨Bᵀ, BallForms.eq_of_form_eq b.q'_nonneg.1 (isHermitian_conjTranspose_mul_self B) fun t => ?_, fun y => ?_⟩
  · rw [h.blur, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, transpose_transpose]
    simp [B, sq, dotProduct_comm]
  · rw [mulVec_transpose, vecMul_eq_sum, Fin.sum_univ_two]
    change K.e (y 0 • K.e.symm _ + y 1 • K.e.symm _) = _
    simp [add_smul, mul_smul]

theorem integral_blur {F : Vec k → ℝ} (hF : Continuous F) :
    ∫ v, F (K.e v) ∂BallForms.gauss b.q' = ∫ ζ : ℂ, exp (-π * ‖ζ‖ ^ 2) * F (ζ • x.2.1) := by
  obtain ⟨B, e, H⟩ := h.exists_blur
  have := BallForms.map_gauss PosSemidef.one B
  have c := K.e.toLinearMap.continuous_of_finiteDimensional
  rw [Matrix.mul_one, ← e] at this
  rw [← this, integral_map (toEuclideanLin B).continuous_of_finiteDimensional.aemeasurable
    (by exact (hF.comp (c.comp (by fun_prop))).aestronglyMeasurable), Entry.integral_gauss_one,
    ← Complex.orthonormalBasisOneI.measurePreserving_repr.integral_comp Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding]
  congr with ζ
  rw [LinearIsometryEquiv.norm_map]
  congr 2
  exact (H _).trans (by simp)

theorem flow (a : ℝ) : Represents K (b.flow a) (rescale (exp a) (exp (-a)) x) where
  pos := h.pos
  quad v := by
    change v ⬝ᵥ (exp (-2 * a) • b.q) *ᵥ v = ‖(((exp (-a) : ℝ) : ℂ) • x.2.2) ⬝ᵥ _‖ ^ 2
    rw [smul_mulVec, dotProduct_smul, ← BallForms.quad, h.quad, smul_dotProduct, norm_smul, Complex.norm_real,
      norm_of_nonneg (exp_nonneg _), mul_pow, ← exp_nat_mul]
    simp
  blur ξ := by
    change ξ ⬝ᵥ (exp (2 * a) • b.q') *ᵥ ξ = _
    simp only [smul_mulVec, dotProduct_smul, h.blur, rescale, smul_comm I, Complex.coe_smul, map_smul, smul_eq_mul, two_mul, exp_add]
    ring

theorem det_g : b.g.det = ‖detAt x‖ ^ 2 := by
  have : (toLin' (of x.1)).restrictScalars ℝ = K.e ∘ₗ toLin' b.g ∘ₗ K.e.symm := LinearMap.ext fun v => by simp [h.pos]
  have := congrArg LinearMap.det this
  rw [LinearMap.det_conj, LinearMap.det_restrictScalars, LinearMap.det_toLin', LinearMap.det_toLin',
    Algebra.norm_complex_apply, ← Complex.sq_norm] at this
  exact this.symm

theorem det_block (ne : detAt x ≠ 0) : b.block.det = (‖detAt x‖ ^ 2 * (1 + ‖yAt x‖ ^ 2)) ^ 2 := by
  obtain ⟨B, eB, hB⟩ := h.exists_blur
  let l : (Fin n → ℝ) →ₗ[ℝ] ℂ := (dotProductBilin ℂ ℂ x.2.2).restrictScalars ℝ ∘ₗ K.e
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 2) (Fin n) ℝ, ∀ t, A *ᵥ t = ![(x.2.2 ⬝ᵥ K.e t).re, (x.2.2 ⬝ᵥ K.e t).im] :=
    ⟨LinearMap.toMatrix' (Complex.basisOneI.equivFun ∘ₗ l), fun t => LinearMap.toMatrix'_mulVec ..⟩
  have eA : b.q = Aᵀ * A := BallForms.eq_of_form_eq b.q_nonneg.1 (isHermitian_conjTranspose_mul_self A) fun t => by
    rw [← BallForms.quad, h.quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hA]
    simp [Complex.sq_norm, Complex.normSq_apply]
  have u : IsUnit b.g.det := by simpa [h.det_g]
  have hY (y) : (A * b.g⁻¹ * B) *ᵥ y = ![((y 0 + y 1 * I) * yAt x).re, ((y 0 + y 1 * I) * yAt x).im] := by
    have := congrArg (x.2.2 ⬝ᵥ (of x.1).adjugate *ᵥ ·) (h.pos (b.g⁻¹ *ᵥ B *ᵥ y))
    rw [mulVec_mulVec _ b.g, mul_nonsing_inv _ u, one_mulVec, hB, mulVec_mulVec _ (of x.1).adjugate, adjugate_mul,
      mulVec_smul, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, hA, yAt, ← mul_div_assoc, this, ← detAt, mul_div_cancel_left₀ _ ne]
  obtain ⟨Y, eY⟩ : ∃ Y, Y = A * b.g⁻¹ * B := ⟨_, rfl⟩
  replace hY : Y = !![(yAt x).re, -(yAt x).im; (yAt x).im, (yAt x).re] := ext_iff_mulVec.2 fun y => by
    rw [eY, hY]; simp [vecHead, vecTail]; constructor <;> ring
  have h₁ : fromBlocks b.g⁻¹ᵀ 0 0 1 * b.block * fromBlocks b.g⁻¹ 0 0 1 =
      fromBlocks ((A * b.g⁻¹)ᵀ * (A * b.g⁻¹)) 1 (-1) (B * Bᵀ) := by
    simp [BallForms.block, fromBlocks_multiply, eA, eB, Matrix.mul_assoc, mul_nonsing_inv _ u]
    rw [← transpose_mul, mul_nonsing_inv _ u, transpose_one]
  have h₂ (S T : Matrix (Fin n) (Fin n) ℝ) : (fromBlocks S 1 (-1) T).det = (1 + T * S).det := by
    have : fromBlocks S 1 (-1) T = fromBlocks 1 1 (T - T * S - 1) T * fromBlocks 1 0 (S - 1) 1 := by
      simp [fromBlocks_multiply, mul_sub]; abel
    rw [this, det_mul, det_fromBlocks_one₁₁, det_fromBlocks_zero₁₂, det_one, mul_one, mul_one, mul_one]
    congr 1; abel
  have h₃ : (1 + B * Bᵀ * ((A * b.g⁻¹)ᵀ * (A * b.g⁻¹))).det = (1 + ‖yAt x‖ ^ 2) ^ 2 := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, show Bᵀ * ((A * b.g⁻¹)ᵀ * (A * b.g⁻¹)) * B = Yᵀ * Y by
      simp [eY, Matrix.mul_assoc], hY, det_fin_two]
    simp [mul_apply, Complex.sq_norm, Complex.normSq_apply]; ring
  have := congrArg det h₁
  rw [h₂, h₃] at this
  rw [mul_pow, ← this, ← h.det_g]
  simp only [det_mul, det_fromBlocks_zero₁₂, det_transpose, det_nonsing_inv, det_one, Ring.inverse_eq_inv']
  field_simp [u.ne_zero]

end Represents

end FormsAsCovers.Infinity.Patch
