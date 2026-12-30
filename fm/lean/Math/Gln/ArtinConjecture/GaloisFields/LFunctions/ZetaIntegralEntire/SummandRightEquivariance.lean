import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.MeasurableFiniteReduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness

variable {N : ℕ}

lemma hermitianMatrix_map_add₃ (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b; simp only [hermitianMatrix_apply, Pi.add_apply, Matrix.add_apply]; push_cast; ring

lemma hermitianMatrix_map_smul₃ (c : ℝ) (x : Fin N → Fin N → ℝ) : hm (c • x) = (c : ℂ) • hm x := by
  ext a b; simp only [hermitianMatrix_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; push_cast; ring

lemma realCoords_add₂ (m m' : Matrix (Fin N) (Fin N) ℂ) : un (m + m') = un m + un m' := by
  funext a b; simp only [un, Matrix.add_apply, Complex.add_re, Complex.add_im, Pi.add_apply]; ring

lemma realCoords_smul₂ (c : ℝ) (m : Matrix (Fin N) (Fin N) ℂ) : un ((c : ℂ) • m) = c • un m := by
  funext a b; simp only [un, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Pi.smul_apply]; ring

variable {K : Type} [Field K] [NumberField K] (X : Setup K N)

def actLinearMap₃ (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' x y := by
    funext σ
    simp only [Setup.act, Pi.add_apply, hermitianMatrix_map_add₃, mul_add, add_mul, realCoords_add₂]
  map_smul' c x := by
    funext σ
    simp only [Setup.act, Pi.smul_apply, hermitianMatrix_map_smul₃, Matrix.mul_smul, Matrix.smul_mul, realCoords_smul₂, RingHom.id_apply]

lemma actLinearMap_apply (g : GL (Fin N) K) (x : X.H) : actLinearMap₃ X g x = X.act g x := rfl

lemma map_inv_mul_map_eq_one₂ (g : GL (Fin N) K) (σ : K →+* ℂ) : (g⁻¹).val.map σ * g.val.map σ = 1 := by
  show (RingHom.mapMatrix σ) (g⁻¹).val * (RingHom.mapMatrix σ) g.val = 1
  rw [← map_mul, Units.inv_mul, map_one]

lemma map_mul_map_inv_eq_one₂ (g : GL (Fin N) K) (σ : K →+* ℂ) : g.val.map σ * (g⁻¹).val.map σ = 1 := by
  show (RingHom.mapMatrix σ) g.val * (RingHom.mapMatrix σ) (g⁻¹).val = 1
  rw [← map_mul, Units.mul_inv, map_one]

lemma map_mul' (g h : GL (Fin N) K) (σ : K →+* ℂ) : (g * h).val.map σ = g.val.map σ * h.val.map σ := by
  show (RingHom.mapMatrix σ) (g * h).val = (RingHom.mapMatrix σ) g.val * (RingHom.mapMatrix σ) h.val
  rw [Units.val_mul, map_mul]

lemma det_map_ne (g : GL (Fin N) K) (σ : K →+* ℂ) : (g.val.map σ).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (map_inv_mul_map_eq_one₂ g σ)

lemma tensorMatrix_mul₃ (y z : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (hy : ∀ σ, (y σ).det ≠ 0) (hz : ∀ σ, (z σ).det ≠ 0) :
    X.tensorRepMatrix (fun σ => y σ * z σ) = X.tensorRepMatrix y * X.tensorRepMatrix z := by
  have hyz : ∀ σ, (y σ * z σ).det ≠ 0 := fun σ => by rw [det_mul]; exact mul_ne_zero (hy σ) (hz σ)
  have e : ∀ σ, GeneralLinearGroup.mkOfDetNeZero _ (hyz σ) =
      GeneralLinearGroup.mkOfDetNeZero _ (hy σ) * GeneralLinearGroup.mkOfDetNeZero _ (hz σ) := fun σ => Units.ext rfl
  ext a b
  simp only [Setup.tensorRepMatrix, Matrix.of_apply, ne_eq, hy, hz, hyz, not_false_eq_true, dif_pos, e, map_mul, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorMatrix_one₃ : X.tensorRepMatrix (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
  have h1 : ((1 : Matrix (Fin N) (Fin N) ℂ)).det ≠ 0 := by simp
  have e : GeneralLinearGroup.mkOfDetNeZero (1 : Matrix (Fin N) (Fin N) ℂ) h1 = 1 := Units.ext rfl
  ext a b
  simp only [Setup.tensorRepMatrix, Matrix.of_apply, ne_eq, h1, not_false_eq_true, dif_pos, e, map_one, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases hab : a = b
  · simp [hab]
  · rw [if_neg hab, if_neg]
    intro h
    exact hab (funext fun σ => h σ (Finset.mem_univ _))

lemma ten_map_inv_mul_ten_map (g : GL (Fin N) K) : X.tensorRepMatrix (fun σ => (g⁻¹).val.map σ) * X.tensorRepMatrix (fun σ => g.val.map σ) = 1 := by
  rw [← tensorMatrix_mul₃ X _ _ (fun σ => det_map_ne g⁻¹ σ) (fun σ => det_map_ne g σ)]
  simp only [map_inv_mul_map_eq_one₂]
  exact tensorMatrix_one₃ X

lemma ten_map_mul_ten_map_inv (g : GL (Fin N) K) : X.tensorRepMatrix (fun σ => g.val.map σ) * X.tensorRepMatrix (fun σ => (g⁻¹).val.map σ) = 1 := by
  rw [← tensorMatrix_mul₃ X _ _ (fun σ => det_map_ne g σ) (fun σ => det_map_ne g⁻¹ σ)]
  simp only [map_mul_map_inv_eq_one₂]
  exact tensorMatrix_one₃ X

end ArtinGaloisProofs.ThetaIntegralHolomorphy

namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma det_left (M : X.ι → X.Φ → Matrix (Fin N) (Fin N) ℂ) (G : X.Φ → Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.of fun i j : X.ι => (G j.1 * M i j.1) j.2.1 j.2.2).det =
      (Matrix.of fun i j : X.ι => M i j.1 j.2.1 j.2.2).det * ∏ σ, (G σ).det ^ N := by
  have hB : (Matrix.of fun (k j : X.ι) => if k.1 = j.1 ∧ k.2.2 = j.2.2 then G j.1 j.2.1 k.2.1 else 0) =
      (Matrix.blockDiagonal fun σ => Matrix.kronecker (G σ)ᵀ (1 : Matrix (Fin N) (Fin N) ℂ)).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨σ, c, d⟩ ⟨τ, a, b⟩
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Matrix.blockDiagonal_apply, Matrix.kronecker_apply, Matrix.transpose_apply, Matrix.one_apply]
    by_cases h1 : σ = τ <;> by_cases h2 : d = b <;> simp [h1, h2]
  have hdet : (Matrix.of fun (k j : X.ι) => if k.1 = j.1 ∧ k.2.2 = j.2.2 then G j.1 j.2.1 k.2.1 else 0).det =
      ∏ σ, (G σ).det ^ N := by
    rw [hB, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
    refine Finset.prod_congr rfl fun σ _ => ?_
    erw [Matrix.det_kronecker]
    rw [Matrix.det_transpose, Matrix.det_one, one_pow, mul_one, Fintype.card_fin]
  rw [← hdet, ← Matrix.det_mul]
  congr 1
  ext i ⟨σ, a, b⟩
  simp only [Matrix.of_apply, Matrix.mul_apply]
  symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single σ (fun τ _ h => by simp [h]) (by simp),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single b (fun d _ h => by simp [h]) (by simp)]
  simp only [true_and, if_true]
  ring

lemma det_right (M : X.ι → X.Φ → Matrix (Fin N) (Fin N) ℂ) (G : X.Φ → Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.of fun i j : X.ι => (M i j.1 * G j.1) j.2.1 j.2.2).det =
      (Matrix.of fun i j : X.ι => M i j.1 j.2.1 j.2.2).det * ∏ σ, (G σ).det ^ N := by
  have hB : (Matrix.of fun (k j : X.ι) => if k.1 = j.1 ∧ k.2.1 = j.2.1 then G j.1 k.2.2 j.2.2 else 0) =
      (Matrix.blockDiagonal fun σ => Matrix.kronecker (1 : Matrix (Fin N) (Fin N) ℂ) (G σ)).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨σ, c, d⟩ ⟨τ, a, b⟩
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Matrix.blockDiagonal_apply, Matrix.kronecker_apply, Matrix.one_apply]
    by_cases h1 : σ = τ <;> by_cases h2 : c = a <;> simp [h1, h2]
  have hdet : (Matrix.of fun (k j : X.ι) => if k.1 = j.1 ∧ k.2.1 = j.2.1 then G j.1 k.2.2 j.2.2 else 0).det =
      ∏ σ, (G σ).det ^ N := by
    rw [hB, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
    refine Finset.prod_congr rfl fun σ _ => ?_
    erw [Matrix.det_kronecker]
    rw [Matrix.det_one, one_pow, one_mul, Fintype.card_fin]
  rw [← hdet, ← Matrix.det_mul]
  congr 1
  ext i ⟨σ, a, b⟩
  simp only [Matrix.of_apply, Matrix.mul_apply]
  symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single σ (fun τ _ h => by simp [h]) (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single a (fun c _ h => by simp [h]) (by simp)]
  simp only [true_and, if_true]

end ArtinGaloisProofs.ThetaIntegralHolomorphy

namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev κ : Type := Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q

def dlogKernelSummand (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (l : GL (Fin N) K) (w : κ X → X.H × X.H) : ℂ :=
  X.dlog x (w (.inl ())).1 * (φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
    (Matrix.of fun i j : X.ι => X.du x x' l (w (.inr (.inr (.inl i)))) j.1 j.2.1 j.2.2).det *
    (α (fun i => (w (.inr (.inl i))).1) ⬝ᵥ X.Q x x' l *ᵥ β (fun i => (w (.inr (.inr (.inr i)))).2)))

lemma det_hm_ne_zero {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) : (hm (x σ)).det ≠ 0 :=
  (Complex.pos_iff.mp ((hx σ).det_pos)).1.ne' ∘ fun h => by simp [h]

lemma u_det_ne {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (l : GL (Fin N) K) (σ : X.Φ) :
    (X.u x x' l σ).det ≠ 0 := by
  simp only [Setup.u, det_mul, det_conjTranspose, det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_ne_zero (mul_ne_zero (det_hm_ne_zero X hx' σ) (star_ne_zero.mpr (det_map_ne l σ.1)))
    (inv_ne_zero (det_hm_ne_zero X hx σ))

lemma u_mv2 (x x' : X.H) (g l : GL (Fin N) K) (σ : X.Φ) :
    X.u x (X.act g x') (l * g⁻¹) σ = g.val.map σ.1 * X.u x x' l σ := by
  have e : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (g.val.map σ.1)ᴴ * (((g⁻¹).val.map σ.1)ᴴ * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, map_inv_mul_map_eq_one₂, conjTranspose_one, Matrix.one_mul]
  simp only [Setup.u, hermitianMatrix_act_eq₂, map_mul', conjTranspose_mul, Matrix.mul_assoc, e]

lemma du_act_right (x x' : X.H) (g l : GL (Fin N) K) (v : X.H × X.H) (σ : X.Φ) :
    X.du x (X.act g x') (l * g⁻¹) (v.1, X.act g v.2) σ = g.val.map σ.1 * X.du x x' l v σ := by
  have e : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (g.val.map σ.1)ᴴ * (((g⁻¹).val.map σ.1)ᴴ * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, map_inv_mul_map_eq_one₂, conjTranspose_one, Matrix.one_mul]
  simp only [Setup.du, u_mv2, hermitianMatrix_act_eq₂, map_mul', conjTranspose_mul, Matrix.mul_assoc, e, Matrix.mul_sub]

lemma Q_mv2 {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (g l : GL (Fin N) K) :
    X.Q x (X.act g x') (l * g⁻¹) = (∏ σ : X.Φ, (g.val.map σ.1).det ^ (-(N : ℤ))) •
      (X.Q x x' l * X.tensorRepMatrix (fun σ => (g⁻¹).val.map σ)) := by
  have hy : ∀ σ : K →+* ℂ, (if h : σ ∈ X.Φ then (X.u x x' l ⟨σ, h⟩)⁻¹ else l.val.map σ).det ≠ 0 := fun σ => by
    split_ifs with h
    · rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (u_det_ne X hx hx' l _)
    · exact det_map_ne l σ
  have ey : (fun σ : K →+* ℂ => if h : σ ∈ X.Φ then (X.u x (X.act g x') (l * g⁻¹) ⟨σ, h⟩)⁻¹ else (l * g⁻¹).val.map σ) =
      fun σ => (if h : σ ∈ X.Φ then (X.u x x' l ⟨σ, h⟩)⁻¹ else l.val.map σ) * (g⁻¹).val.map σ := by
    funext σ
    split_ifs with h
    · rw [u_mv2, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (map_inv_mul_map_eq_one₂ g σ)]
    · exact map_mul' l g⁻¹ σ
  simp only [Setup.Q]
  rw [ey, tensorMatrix_mul₃ X _ _ hy (fun σ => det_map_ne g⁻¹ σ)]
  simp only [u_mv2, det_mul, mul_zpow, Finset.prod_mul_distrib, smul_mul_assoc, mul_smul]

theorem smd_right_equivariant (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (g : GL (Fin N) K)
    {u0 : FiniteAdelicGeneralLinear₂ K N} (hu0 : u0 ∈ X.U) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (l : GL (Fin N) K)
    (w : κ X → X.H × X.H) :
    dlogKernelSummand X φ a (iK K N g * a' * u0) x (X.act g x') α (η (X.act g x') (iK K N g * a' * u0)) (l * g⁻¹)
      (fun j => ((w j).1, X.act g (w j).2)) = dlogKernelSummand X φ a a' x x' α (η x' a') l w := by
  have hgx := act_cone X g hx'
  have hβ : ∀ v : Fin X.q → X.H, η (X.act g x') (iK K N g * a' * u0) (fun i => X.act g (v i)) =
      X.tensorRepMatrix (fun σ => g.val.map σ) *ᵥ η x' a' v := fun v => by
    rw [hη.lev u0 hu0 _ hgx, hη.eqv g x' hx' a' v]; simp [Setup.ρ]
  have hφ' : φ (a⁻¹ * iK K N (l * g⁻¹) * (iK K N g * a' * u0)).val = φ (a⁻¹ * iK K N l * a').val := by
    have e : a⁻¹ * iK K N (l * g⁻¹) * (iK K N g * a' * u0) = a⁻¹ * iK K N l * a' * u0 := by
      simp only [map_mul, map_inv]; group
    rw [e, Units.val_mul]; exact (hφ.2.2 u0 hu0 _).1
  have htr : ∀ σ : X.Φ, (X.u x (X.act g x') (l * g⁻¹) σ * (l * g⁻¹).val.map σ.1).trace =
      (X.u x x' l σ * l.val.map σ.1).trace := fun σ => by
    rw [u_mv2, map_mul', show g.val.map σ.1 * X.u x x' l σ * (l.val.map σ.1 * (g⁻¹).val.map σ.1) =
      (g.val.map σ.1 * (X.u x x' l σ * l.val.map σ.1)) * (g⁻¹).val.map σ.1 by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, map_inv_mul_map_eq_one₂, Matrix.one_mul]
  have hdet := det_left X (fun i σ => X.du x x' l (w (.inr (.inr (.inl i)))) σ) (fun σ => g.val.map σ.1)
  have hps : (∏ σ : X.Φ, (g.val.map σ.1).det ^ N) * ∏ σ : X.Φ, (g.val.map σ.1).det ^ (-(N : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (det_map_ne g σ.1))]
  simp only [dlogKernelSummand, hφ', htr, du_act_right, hdet, Q_mv2 X hx hx', hβ]
  rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _
    (X.tensorRepMatrix fun σ => (g⁻¹).val.map σ), ten_map_inv_mul_ten_map, Matrix.one_mulVec, smul_eq_mul]
  linear_combination (X.dlog x (w (.inl ())).1 * (φ (a⁻¹ * iK K N l * a').val *
    cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
    (Matrix.of fun i j : X.ι => X.du x x' l (w (.inr (.inr (.inl i)))) j.1 j.2.1 j.2.2).det *
    ((α fun i => (w (.inr (.inl i))).1) ⬝ᵥ X.Q x x' l *ᵥ η x' a' (fun i => (w (.inr (.inr (.inr i)))).2)))) * hps

end ArtinGaloisProofs.ThetaIntegralHolomorphy
