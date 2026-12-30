import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.StripDecay
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Basic

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

lemma circleExp_add₂ (a b : ℝ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_circleExp_eq_one (a : ℝ) : ‖ee a‖ = 1 := by
  unfold ee
  have : (2 * (Real.pi : ℂ) * I * (a : ℂ)) = ((2 * Real.pi * a : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma symplecticMatrix_mulVec_apply_castAdd {S : Type} [CommRing S] (v : Fin (g + g) → S) (i : Fin g) :
    (StandardAlternatingMatrix₂ S g *ᵥ v) (Fin.castAdd g i) = v (Fin.natAdd g i) := by
  simp [StandardAlternatingMatrix₂, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, Function.comp_def]

lemma symplecticMatrix_mulVec_apply_natAdd {S : Type} [CommRing S] (v : Fin (g + g) → S) (i : Fin g) :
    (StandardAlternatingMatrix₂ S g *ᵥ v) (Fin.natAdd g i) = - v (Fin.castAdd g i) := by
  simp only [StandardAlternatingMatrix₂, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Function.comp_apply,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_mulVec, Sum.elim_inr]
  simp [Function.comp_def, Matrix.neg_mulVec]

lemma dotProduct_eq_fstHalf_add_sndHalf {S : Type} [CommRing S] (x y : Fin (g + g) → S) :
    x ⬝ᵥ y = fs x ⬝ᵥ fs y + sn x ⬝ᵥ sn y := by
  simp [dotProduct, Fin.sum_univ_add, fs, sn]

lemma fstHalf_symplecticMatrix_mulVec {S : Type} [CommRing S] (v : Fin (g + g) → S) : fs (StandardAlternatingMatrix₂ S g *ᵥ v) = sn v :=
  funext fun i => symplecticMatrix_mulVec_apply_castAdd v i

lemma sndHalf_symplecticMatrix_mulVec {S : Type} [CommRing S] (v : Fin (g + g) → S) : sn (StandardAlternatingMatrix₂ S g *ᵥ v) = -fs v :=
  funext fun i => symplecticMatrix_mulVec_apply_natAdd v i

lemma dotProduct_symplecticMatrix_mulVec {S : Type} [CommRing S] (x y : Fin (g + g) → S) :
    x ⬝ᵥ StandardAlternatingMatrix₂ S g *ᵥ y = fs x ⬝ᵥ sn y - sn x ⬝ᵥ fs y := by
  rw [dotProduct_eq_fstHalf_add_sndHalf]
  rw [fstHalf_symplecticMatrix_mulVec, sndHalf_symplecticMatrix_mulVec, dotProduct_neg]; ring

lemma symplecticForm_eq_halves (x y : Fin (g + g) → ℝ) : RealAlternatingForm x y = fs x ⬝ᵥ sn y - sn x ⬝ᵥ fs y := dotProduct_symplecticMatrix_mulVec x y

lemma symplecticForm_antisymm₄ (x y : Fin (g + g) → ℝ) : RealAlternatingForm x y = - RealAlternatingForm y x := by
  rw [symplecticForm_eq_halves, symplecticForm_eq_halves, dotProduct_comm (fs y), dotProduct_comm (sn y)]; ring

lemma symplecticForm_self₅ (x : Fin (g + g) → ℝ) : RealAlternatingForm x x = 0 := by
  have := symplecticForm_antisymm₄ x x; linarith

lemma symplecticForm_add_right₃ (x y z : Fin (g + g) → ℝ) : RealAlternatingForm x (y + z) = RealAlternatingForm x y + RealAlternatingForm x z := by
  simp [RealAlternatingForm, mulVec_add, dotProduct_add]

lemma symplecticForm_add_left₃ (x y z : Fin (g + g) → ℝ) : RealAlternatingForm (x + y) z = RealAlternatingForm x z + RealAlternatingForm y z := by
  simp [RealAlternatingForm, add_dotProduct]

lemma symplecticForm_smul_right₃ (x y : Fin (g + g) → ℝ) (c : ℝ) : RealAlternatingForm x (c • y) = c * RealAlternatingForm x y := by
  simp [RealAlternatingForm, mulVec_smul, dotProduct_smul]

lemma symplecticMatrix_mulVec_mulVec (v : Fin (g + g) → ℝ) : StandardAlternatingMatrix₂ ℝ g *ᵥ (StandardAlternatingMatrix₂ ℝ g *ᵥ v) = -v := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [symplecticMatrix_mulVec_apply_castAdd, symplecticMatrix_mulVec_apply_natAdd]; rfl
  · rw [symplecticMatrix_mulVec_apply_natAdd, symplecticMatrix_mulVec_apply_castAdd]; rfl

noncomputable def complexVectorOfReal (u : Fin (g + g) → ℝ) : Fin g → ℂ := NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) *ᵥ rc u

lemma complexVectorOfReal_apply (u : Fin (g + g) → ℝ) (i : Fin g) :
    complexVectorOfReal u i = I * ((fs u i : ℝ) : ℂ) + ((sn u i : ℝ) : ℂ) := by
  simp only [complexVectorOfReal, NormalizedPeriodMatrix, mulVec, dotProduct, Fin.sum_univ_add, Matrix.of_apply, Fin.append_left,
    Fin.append_right]
  simp [Matrix.one_apply, Pi.single_apply, rc, fs, sn]

lemma circleExp_neg_mul (a : ℝ) : ee (-a) * ee a = 1 := by
  rw [← circleExp_add₂]; simp [ee]

lemma complexVectorOfReal_add (u u' : Fin (g + g) → ℝ) : complexVectorOfReal (u + u') = complexVectorOfReal u + complexVectorOfReal u' := by
  funext i; simp only [complexVectorOfReal_apply, Pi.add_apply, fs, sn]; push_cast; ring

lemma complexVectorOfReal_smul (c : ℝ) (u : Fin (g + g) → ℝ) : complexVectorOfReal (c • u) = (c : ℂ) • complexVectorOfReal u := by
  funext i; simp only [complexVectorOfReal_apply, Pi.smul_apply, smul_eq_mul, fs, sn]; push_cast; ring

lemma complexVectorOfReal_symplecticMatrix_mulVec (v : Fin (g + g) → ℝ) : complexVectorOfReal (StandardAlternatingMatrix₂ ℝ g *ᵥ v) = I • complexVectorOfReal v := by
  funext i
  rw [Pi.smul_apply, complexVectorOfReal_apply, complexVectorOfReal_apply, fstHalf_symplecticMatrix_mulVec, sndHalf_symplecticMatrix_mulVec]
  simp only [Pi.neg_apply, smul_eq_mul]
  push_cast
  linear_combination (-((fs v i : ℝ) : ℂ)) * Complex.I_sq

lemma complexVectorOfReal_re_smul_add_im_smul (v : Fin (g + g) → ℝ) (z : ℂ) :
    complexVectorOfReal (z.re • v + z.im • (StandardAlternatingMatrix₂ ℝ g *ᵥ v)) = z • complexVectorOfReal v := by
  rw [complexVectorOfReal_add, complexVectorOfReal_smul, complexVectorOfReal_smul, complexVectorOfReal_symplecticMatrix_mulVec]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im z]
  ring

lemma ofReal_fstHalf_re_smul_add_im_smul (v : Fin (g + g) → ℝ) (z : ℂ) :
    rc (fs (z.re • v + z.im • (StandardAlternatingMatrix₂ ℝ g *ᵥ v))) = (z.re : ℂ) • rc (fs v) + (z.im : ℂ) • rc (sn v) := by
  funext i
  have h := congrFun (fstHalf_symplecticMatrix_mulVec v) i
  simp only [rc, fs, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [h]; push_cast; rfl

lemma cdecay_key (v : Fin (g + g) → ℝ) :
    I * (rc (fs v) ⬝ᵥ complexVectorOfReal v) = rc (sn v) ⬝ᵥ complexVectorOfReal v - ((v ⬝ᵥ v : ℝ) : ℂ) := by
  rw [dotProduct_eq_fstHalf_add_sndHalf v v]
  simp only [dotProduct, rc, complexVectorOfReal_apply]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination ((fs v i : ℝ) : ℂ) ^ 2 * Complex.I_sq

lemma exponent_identity_on_complex_line (v : Fin (g + g) → ℝ) (z : ℂ) :
    (Real.pi : ℂ) * I * z ^ 2 * (rc (fs v) ⬝ᵥ complexVectorOfReal v) =
      Real.pi * I * (rc (fs (z.re • v + z.im • (StandardAlternatingMatrix₂ ℝ g *ᵥ v))) ⬝ᵥ
        complexVectorOfReal (z.re • v + z.im • (StandardAlternatingMatrix₂ ℝ g *ᵥ v))) + -((Real.pi : ℂ) * I * z * z.im * ((v ⬝ᵥ v : ℝ) : ℂ)) := by
  rw [complexVectorOfReal_re_smul_add_im_smul, ofReal_fstHalf_re_smul_add_im_smul]
  simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have key := cdecay_key v
  have hz : z = z.re + z.im * I := (Complex.re_add_im z).symm
  linear_combination ((Real.pi : ℂ) * I * z * z.im) * key + ((Real.pi : ℂ) * I * z * (rc (fs v) ⬝ᵥ complexVectorOfReal v)) * hz

lemma norm_exp_neg_pi_mul_I_mul_im (V : ℝ) (z : ℂ) :
    ‖Complex.exp (-((Real.pi : ℂ) * I * z * z.im * (V : ℂ)))‖ = Real.exp (Real.pi * z.im ^ 2 * V) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring_nf
  try simp

lemma mul_mul_eq_mul_mul_of_mul_eq (F X Y Z W : ℂ) (h : X * Y = Z * W) : X * F * Y = Z * (F * W) := by
  linear_combination F * h

lemma exists_quasiPeriodic_restriction_to_line (hF : Facts g) {k : Mat ℝ (g + g)} {F : (Fin (g + g) → ℝ) → ℂ} (hk : IsSymplecticMatrix k)
    (hF' : SignSec (per (cx k)) F) (l : Fin (g + g) → ℤ) (x : Fin (g + g) → ℝ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ G 0 = F x ∧ (∀ z, G (z + 1) = ee (2 * RealAlternatingForm x (zr l)) * G z) ∧
      ∀ z : ℂ, ∃ y', ‖G z‖ = ‖F y'‖ * Real.exp (Real.pi * z.im ^ 2 *
        (((2:ℝ) • (k *ᵥ zr l)) ⬝ᵥ ((2:ℝ) • (k *ᵥ zr l)))) := by
  have hsieg : Sieg (per (cx k)) := InU.sieg ⟨k, hk, Sim.refl _⟩
  have hdet : IsUnit k.det := (Matrix.isUnit_iff_isUnit_det k).mp hk.isUnit
  have hkk : k * k⁻¹ = 1 := Matrix.mul_nonsing_inv k hdet
  have hkk' : k⁻¹ * k = 1 := Matrix.nonsing_inv_mul k hdet
  have hsec := hF.act k k⁻¹ (tr x F) hk hk.inv (hF.trans _ F x hsieg hF'.1)
  have hcx : cx (1 : Mat ℝ (g + g)) = 1 := by unfold cx; exact Matrix.map_one _ (by simp) (by simp)
  rw [hkk, hcx, per_one] at hsec
  obtain ⟨f, hf, hf0⟩ := hsec
  have hf1 : ∀ u, tr x F (k⁻¹ *ᵥ u) =
      Complex.exp (Real.pi * I * (rc (fs u) ⬝ᵥ complexVectorOfReal u)) * f (complexVectorOfReal u) := hf0
  have hkv : k⁻¹ *ᵥ ((2:ℝ) • (k *ᵥ zr l)) = (2:ℝ) • zr l := by
    rw [mulVec_smul, mulVec_mulVec, hkk', one_mulVec]
  have hsym : RealAlternatingForm (zr l) (k⁻¹ *ᵥ (StandardAlternatingMatrix₂ ℝ g *ᵥ ((2:ℝ) • (k *ᵥ zr l)))) =
      -((((2:ℝ) • (k *ᵥ zr l)) ⬝ᵥ ((2:ℝ) • (k *ᵥ zr l))) / 2) := by
    rw [hk.inv_eq]
    simp only [RealAlternatingForm, neg_mulVec, ← mulVec_mulVec, symplecticMatrix_mulVec_mulVec, mulVec_neg, neg_neg, dotProduct_neg,
      dotProduct_mulVec, vecMul_transpose]
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  obtain ⟨ε, hε, hεF⟩ := hF'.2 l
  have hstep : ∀ y, F (y + zr l) = ε * ee (-(RealAlternatingForm (zr l) y / 2)) * F y := by
    intro y
    have h := congrFun hεF y
    simp only [tr, Pi.smul_apply, smul_eq_mul] at h
    calc F (y + zr l) = ee (-(RealAlternatingForm (zr l) y / 2)) * (ee (RealAlternatingForm (zr l) y / 2) * F (y + zr l)) := by
          rw [← mul_assoc, circleExp_neg_mul, one_mul]
      _ = _ := by rw [h]; ring
  have hper2 : ∀ y, F (y + zr l + zr l) = ee (-RealAlternatingForm (zr l) y) * F y := by
    intro y
    rw [hstep (y + zr l), hstep y, symplecticForm_add_right₃, symplecticForm_self₅, add_zero]
    have he : ee (-RealAlternatingForm (zr l) y) = ee (-(RealAlternatingForm (zr l) y / 2)) * ee (-(RealAlternatingForm (zr l) y / 2)) := by
      rw [← circleExp_add₂]; congr 1; ring
    rw [he]
    linear_combination (ee (-(RealAlternatingForm (zr l) y / 2))) ^ 2 * F y * hε
  generalize (2:ℝ) • (k *ᵥ zr l) = v at hkv hsym ⊢
  have hshift : ∀ u, tr x F (k⁻¹ *ᵥ (u + v)) =
      ee (2 * RealAlternatingForm x (zr l) - RealAlternatingForm (zr l) (k⁻¹ *ᵥ u)) * tr x F (k⁻¹ *ᵥ u) := by
    intro u
    have h1 : k⁻¹ *ᵥ (u + v) = k⁻¹ *ᵥ u + (2:ℝ) • zr l := by rw [mulVec_add, hkv]
    have h2 : k⁻¹ *ᵥ u + (2:ℝ) • zr l + x = (k⁻¹ *ᵥ u + x) + zr l + zr l := by rw [two_smul]; abel
    simp only [tr]
    rw [h1, h2, hper2, ← mul_assoc, ← mul_assoc, ← circleExp_add₂, ← circleExp_add₂]
    congr 2
    rw [symplecticForm_add_right₃, symplecticForm_smul_right₃, symplecticForm_add_right₃ (zr l), symplecticForm_antisymm₄ (zr l) x]; ring
  have hEr : ∀ z : ℂ, RealAlternatingForm (zr l) (k⁻¹ *ᵥ (z.re • v + z.im • (StandardAlternatingMatrix₂ ℝ g *ᵥ v))) = -(z.im * (v ⬝ᵥ v) / 2) := by
    intro z
    rw [mulVec_add, mulVec_smul, mulVec_smul, symplecticForm_add_right₃, symplecticForm_smul_right₃, symplecticForm_smul_right₃, hkv,
      symplecticForm_smul_right₃, symplecticForm_self₅, hsym]
    ring
  have hG : ∀ z : ℂ, Complex.exp (Real.pi * I * z ^ 2 * (rc (fs v) ⬝ᵥ complexVectorOfReal v)) * f (z • complexVectorOfReal v) =
      tr x F (k⁻¹ *ᵥ (z.re • v + z.im • (StandardAlternatingMatrix₂ ℝ g *ᵥ v))) *
        Complex.exp (-((Real.pi : ℂ) * I * z * z.im * ((v ⬝ᵥ v : ℝ) : ℂ))) := by
    intro z
    rw [hf1]
    conv_rhs => rw [mul_right_comm, ← Complex.exp_add]
    rw [← exponent_identity_on_complex_line v z, complexVectorOfReal_re_smul_add_im_smul]
  clear hf0 hsieg hcx hkk
  have hd : Differentiable ℂ (fun z : ℂ => Complex.exp (Real.pi * I * z ^ 2 * (rc (fs v) ⬝ᵥ complexVectorOfReal v)) *
      f (z • complexVectorOfReal v)) :=
    (Differentiable.cexp (by fun_prop)).mul (hf.comp (differentiable_id.smul_const _))
  have h0 : Complex.exp (Real.pi * I * (0 : ℂ) ^ 2 * (rc (fs v) ⬝ᵥ complexVectorOfReal v)) * f ((0 : ℂ) • complexVectorOfReal v)
      = F x := by
    rw [hG]
    simp [tr, RealAlternatingForm, ee]
  have hp : ∀ z : ℂ, Complex.exp (Real.pi * I * (z + 1) ^ 2 * (rc (fs v) ⬝ᵥ complexVectorOfReal v)) *
      f ((z + 1) • complexVectorOfReal v) = ee (2 * RealAlternatingForm x (zr l)) *
      (Complex.exp (Real.pi * I * z ^ 2 * (rc (fs v) ⬝ᵥ complexVectorOfReal v)) * f (z • complexVectorOfReal v)) := by
    intro z
    rw [hG, hG]
    have hu : (z + 1).re • v + (z + 1).im • (StandardAlternatingMatrix₂ ℝ g *ᵥ v) = (z.re • v + z.im • (StandardAlternatingMatrix₂ ℝ g *ᵥ v)) + v := by
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero, add_smul, one_smul]
      abel
    rw [hu, hshift, hEr]
    refine mul_mul_eq_mul_mul_of_mul_eq _ _ _ _ _ ?_
    simp only [ee, ← Complex.exp_add]
    congr 1
    simp only [Complex.add_im, Complex.one_im, add_zero]
    push_cast
    ring
  have hn : ∀ z : ℂ, ∃ y', ‖Complex.exp (Real.pi * I * z ^ 2 * (rc (fs v) ⬝ᵥ complexVectorOfReal v)) * f (z • complexVectorOfReal v)‖
      = ‖F y'‖ * Real.exp (Real.pi * z.im ^ 2 * (v ⬝ᵥ v)) := by
    intro z
    refine ⟨k⁻¹ *ᵥ (z.re • v + z.im • (StandardAlternatingMatrix₂ ℝ g *ᵥ v)) + x, ?_⟩
    rw [hG, norm_mul, norm_exp_neg_pi_mul_I_mul_im, tr, norm_mul, norm_circleExp_eq_one, one_mul]
  exact ⟨_, hd, h0, hp, hn⟩

end MumfordTateTateForms
