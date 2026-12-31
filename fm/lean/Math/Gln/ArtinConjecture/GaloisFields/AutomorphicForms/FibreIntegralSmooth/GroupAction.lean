import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.Scaling
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.ThetaIntegralHolomorphy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m : ℕ}

section eqv
variable (g : GL (Fin N) K)

theorem one_map (σ : K →+* ℂ) : ((1 : GL (Fin N) K).val.map σ) = 1 := by simp

theorem hermitianMatrix_act_inv {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) :
    (hm (X.act g x σ))⁻¹ = ((g⁻¹).val.map σ.1)ᴴ * (hm (x σ))⁻¹ * (g⁻¹).val.map σ.1 := by
  rw [ArtinGaloisProofs.z6quo.hermitianMatrix_act₄]
  refine Matrix.inv_eq_left_inv ?_
  have hu : IsUnit (hm (x σ)).det := (det_hm_ne_zero X hx σ).isUnit
  have e1 : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (g⁻¹).val.map σ.1 * (g.val.map σ.1 * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, map_inv_mul_map_eq_one₂, Matrix.one_mul]
  have e2 : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (hm (x σ))⁻¹ * (hm (x σ) * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  simp only [Matrix.mul_assoc, e1, e2]
  rw [← conjTranspose_mul, map_mul_map_inv_eq_one₂, conjTranspose_one]

theorem u_act {x : X.H} (hx : x ∈ X.cone) (y : X.H) (σ : X.Φ) :
    X.u (X.act g x) (X.act g y) 1 σ = g.val.map σ.1 * X.u x y 1 σ * (g⁻¹).val.map σ.1 := by
  have e : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (g.val.map σ.1)ᴴ * (((g⁻¹).val.map σ.1)ᴴ * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, map_inv_mul_map_eq_one₂, conjTranspose_one, Matrix.one_mul]
  simp only [Setup.u]
  rw [hermitianMatrix_act_inv X g hx]
  simp only [one_map, conjTranspose_one, Matrix.mul_one, ArtinGaloisProofs.z6quo.hermitianMatrix_act₄, Matrix.mul_assoc, e]

theorem du_act_eq_conj {x : X.H} (hx : x ∈ X.cone) (y : X.H) (w : X.H × X.H) (σ : X.Φ) :
    X.du (X.act g x) (X.act g y) 1 (diagonalActionOnPair X g w) σ = g.val.map σ.1 * (X.du x y 1 w σ * (g⁻¹).val.map σ.1) := by
  have e : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (g.val.map σ.1)ᴴ * (((g⁻¹).val.map σ.1)ᴴ * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, map_inv_mul_map_eq_one₂, conjTranspose_one, Matrix.one_mul]
  have e1 : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (g⁻¹).val.map σ.1 * (g.val.map σ.1 * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, map_inv_mul_map_eq_one₂, Matrix.one_mul]
  simp only [Setup.du, diagonalActionOnPair, u_act X g hx]
  rw [hermitianMatrix_act_inv X g hx]
  simp only [one_map, conjTranspose_one, Matrix.mul_one, ArtinGaloisProofs.z6quo.hermitianMatrix_act₄, Matrix.mul_assoc, e, e1, Matrix.mul_sub,
    Matrix.sub_mul]

theorem det_act {x : X.H} (hx : x ∈ X.cone) (y : X.H) (W : X.ι → X.H × X.H) :
    (Matrix.of fun i j : X.ι => X.du (X.act g x) (X.act g y) 1 (diagonalActionOnPair X g (W i)) j.1 j.2.1 j.2.2).det =
      (Matrix.of fun i j : X.ι => X.du x y 1 (W i) j.1 j.2.1 j.2.2).det := by
  simp only [du_act_eq_conj X g hx]
  rw [det_left X (fun i σ => X.du x y 1 (W i) σ * (g⁻¹).val.map σ.1) (fun σ => g.val.map σ.1),
    det_right X (fun i σ => X.du x y 1 (W i) σ) (fun σ => (g⁻¹).val.map σ.1), mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.prod_eq_one fun σ _ => by rw [← mul_pow, ← det_mul, map_inv_mul_map_eq_one₂, det_one, one_pow], mul_one]

theorem tr_act {x : X.H} (hx : x ∈ X.cone) (y : X.H) (σ : X.Φ) :
    (X.u (X.act g x) (X.act g y) 1 σ).trace = (X.u x y 1 σ).trace := by
  rw [u_act X g hx, Matrix.trace_mul_comm, ← Matrix.mul_assoc, map_inv_mul_map_eq_one₂, Matrix.one_mul]

theorem dete_act_eq_prod_normSq_mul (y : X.H) : X.detProduct₂ (X.act g y) = (∏ σ : X.Φ, Complex.normSq (g.val.map σ.1).det) * X.detProduct₂ y := by
  simp only [Setup.detProduct₂, ArtinGaloisProofs.z6quo.hermitianMatrix_act₄, det_mul, det_conjTranspose, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have h := Complex.mul_conj ((g.val.map σ.1).det)
  rw [mul_right_comm, show ((g.val.map σ.1).det * star ((g.val.map σ.1).det)) = (Complex.normSq (g.val.map σ.1).det : ℂ) from h,
    Complex.re_ofReal_mul]

theorem c0_act (s : ℂ) {x : X.H} (hx : x ∈ X.cone) (y : X.H) :
    c0 X s m (X.act g x) (X.act g y) = c0 X s m x y := by
  have hP : (∏ σ : X.Φ, Complex.normSq (g.val.map σ.1).det) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => (Complex.normSq_pos.mpr (det_map_ne g σ.1)).ne'
  simp only [c0, dete_act_eq_prod_normSq_mul, mul_div_mul_left _ _ hP, tr_act X g hx]

theorem Q_act {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) :
    X.Q (X.act g x) (X.act g y) 1 = X.ρ false g * X.Q x y 1 * X.tensorRepMatrix (fun σ => (g⁻¹).val.map σ) := by
  have hdet : ∀ σ : X.Φ, (X.u (X.act g x) (X.act g y) 1 σ).det = (X.u x y 1 σ).det := fun σ => by
    rw [u_act X g hx, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, map_inv_mul_map_eq_one₂, det_one, one_mul]
  have hinv : ∀ σ : X.Φ, (X.u (X.act g x) (X.act g y) 1 σ)⁻¹ =
      g.val.map σ.1 * (X.u x y 1 σ)⁻¹ * (g⁻¹).val.map σ.1 := fun σ => by
    rw [u_act X g hx]
    refine Matrix.inv_eq_left_inv ?_
    have hu : IsUnit (X.u x y 1 σ).det := (u_det_ne X hx hy 1 σ).isUnit
    have e1 : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (g⁻¹).val.map σ.1 * (g.val.map σ.1 * Y) = Y := fun Y => by
      rw [← Matrix.mul_assoc, map_inv_mul_map_eq_one₂, Matrix.one_mul]
    have e2 : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (X.u x y 1 σ)⁻¹ * (X.u x y 1 σ * Y) = Y := fun Y => by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    simp only [Matrix.mul_assoc, e1, e2, map_mul_map_inv_eq_one₂]
  have hy' : ∀ σ : K →+* ℂ, (if h : σ ∈ X.Φ then (X.u x y 1 ⟨σ, h⟩)⁻¹ else (1 : GL (Fin N) K).val.map σ).det ≠ 0 :=
    fun σ => by
      split_ifs with h
      · rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (u_det_ne X hx hy 1 _)
      · rw [one_map, det_one]; exact one_ne_zero
  have ey : (fun σ : K →+* ℂ => if h : σ ∈ X.Φ then (X.u (X.act g x) (X.act g y) 1 ⟨σ, h⟩)⁻¹
      else (1 : GL (Fin N) K).val.map σ) = fun σ : K →+* ℂ => g.val.map σ * ((if h : σ ∈ X.Φ then (X.u x y 1 ⟨σ, h⟩)⁻¹
      else (1 : GL (Fin N) K).val.map σ) * (g⁻¹).val.map σ) := by
    funext σ
    split_ifs with h
    · rw [hinv, Matrix.mul_assoc]
    · rw [one_map, Matrix.one_mul, map_mul_map_inv_eq_one₂]
  simp only [Setup.Q, hdet]
  rw [ey, tensorMatrix_mul₃ X _ _ (fun σ => det_map_ne g σ) (fun σ => by rw [det_mul]; exact mul_ne_zero (hy' σ) (det_map_ne _ σ)),
    tensorMatrix_mul₃ X _ _ hy' (fun σ => det_map_ne _ σ)]
  simp only [Setup.ρ, Bool.false_eq_true, if_false, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem Fm_equivariant {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) {Ω : TwoVariableForm X m} (hΩ : IsEqv2 X Ω) (a : FiniteAdelicGeneralLinear₂ K N)
    (W : X.ι ⊕ Fin m → X.H × X.H) :
    FibreIntegrandMultilinear X (X.act g x) (X.act g y) (X.Q (X.act g x) (X.act g y) 1) (Ω (iK K N g * a) (X.act g x, X.act g y))
      (fun k => diagonalActionOnPair X g (W k)) = X.ρ false g *ᵥ FibreIntegrandMultilinear X x y (X.Q x y 1) (Ω a (x, y)) W := by
  rw [fibreIntegrandMultilinear_apply, fibreIntegrandMultilinear_apply, det_act X g hx, Q_act X g hx hy]
  have hΩg := hΩ.eqv g (x, y) ⟨hx, hy⟩ a (fun i => W (.inr i))
  simp only [diagonalActionOnPair] at hΩg
  simp only [diagonalActionOnPair]
  rw [hΩg]
  have rho_f : X.ρ false g = X.tensorRepMatrix (fun σ => g.val.map σ) := by simp [Setup.ρ]
  rw [rho_f]
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mul_assoc, ten_map_inv_mul_ten_map, Matrix.mul_one]

theorem Am_act {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) {Ω : TwoVariableForm X m} (hΩ : IsEqv2 X Ω) (a : FiniteAdelicGeneralLinear₂ K N)
    (W : X.ι ⊕ Fin m → X.H × X.H) :
    FibreIntegrandAlternation X (X.act g x) (X.act g y) (X.Q (X.act g x) (X.act g y) 1) (Ω (iK K N g * a) (X.act g x, X.act g y))
      (fun k => diagonalActionOnPair X g (W k)) = X.ρ false g *ᵥ FibreIntegrandAlternation X x y (X.Q x y 1) (Ω a (x, y)) W := by
  simp only [FibreIntegrandAlternation, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply, Fm_equivariant X g hx hy hΩ a,
    Units.smul_def]
  rw [← Matrix.mulVecLin_apply, map_sum]
  simp only [map_zsmul, Matrix.mulVecLin_apply]
end eqv
end ArtinGaloisProofs.FiberIntegralSmoothness
