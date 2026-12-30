import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianCocycle.DensityOfInvertibleMatrices
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaussianFractionEq
open ArtinGalois.Z ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem conjTranspose_hm_eq (x : Fin N → Fin N → ℝ) : (hm x)ᴴ = hm x := by
  ext a b
  apply Complex.ext <;> simp [hm] <;> ring

theorem hermitianMatrix_hermitianCoords_eq (m : Matrix (Fin N) (Fin N) ℂ) (h : mᴴ = m) : hm (un m) = m := by
  ext a b
  have e : (starRingEnd ℂ) (m b a) = m a b := congrFun (congrFun h a) b
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  simp only [Complex.conj_re, Complex.conj_im] at er ei
  apply Complex.ext <;> simp [hm, un, er] <;> linarith

abbrev im (σ : K →+* ℂ) (g : GL (Fin N) K) : GL (Fin N) ℂ := Matrix.GeneralLinearGroup.map σ g

theorem im_val (σ : K →+* ℂ) (g : GL (Fin N) K) : (im σ g).val = g.val.map σ := rfl

theorem hermitianMatrix_act (g : GL (Fin N) K) (x : X.H) (σ : X.Φ) :
    hm (X.act g x σ) = (im σ.1 g).val * hm (x σ) * (im σ.1 g).valᴴ :=
  hermitianMatrix_hermitianCoords_eq _ (by simp [Matrix.mul_assoc, conjTranspose_hm_eq, im_val])

theorem mt_form_mulVec_star (x x' : X.H) (l : X.ι → ℂ) (σ : X.Φ) :
    mt (X.form x x' *ᵥ star l) σ = (hm (x' σ) * (mt l σ)ᴴ * (hm (x σ))⁻¹)ᵀ := by
  ext r c
  simp [mt, Setup.form, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
    mul_assoc, mul_comm]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum, mul_left_comm]

theorem form_left (g : GL (Fin N) K) (x x' : X.H) (l : X.ι → ℂ) :
    X.form (X.act g x) x' *ᵥ star (lEquiv (fun σ : X.Φ => im σ.1 g) l) =
      lmul (fun σ : X.Φ => ((im σ.1 g)⁻¹).valᵀ) *ᵥ (X.form x x' *ᵥ star l) := by
  refine eq_of_mt_eq fun σ => ?_
  rw [mt_form_mulVec_star, mt_lmul_mulVec, mt_form_mulVec_star, show mt (lEquiv _ l) σ = _ from mt_lmul_mulVec _ l σ, hermitianMatrix_act, ← Matrix.transpose_mul]
  congr 1
  have hu : ((im σ.1 g).valᴴ) * ((im σ.1 g).valᴴ)⁻¹ = 1 := by
    refine Matrix.mul_nonsing_inv _ ?_
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (im σ.1 g).isUnit).star
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.conjTranspose_mul, Matrix.coe_units_inv]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (im σ.1 g).valᴴ ((im σ.1 g).valᴴ)⁻¹, hu, Matrix.one_mul]

theorem form_right (g : GL (Fin N) K) (x x' : X.H) (l : X.ι → ℂ) :
    X.form x (X.act g x') *ᵥ star (rEquiv (fun σ : X.Φ => (im σ.1 g)⁻¹) l) =
      rmul (fun σ : X.Φ => (im σ.1 g).valᵀ) *ᵥ (X.form x x' *ᵥ star l) := by
  refine eq_of_mt_eq fun σ => ?_
  rw [mt_form_mulVec_star, mt_rmul_mulVec, mt_form_mulVec_star, show mt (rEquiv _ l) σ = _ from mt_rmul_mulVec _ l σ, hermitianMatrix_act, ← Matrix.transpose_mul]
  congr 1
  have hu : (im σ.1 g).valᴴ * ((im σ.1 g)⁻¹).valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, ← Units.val_mul, inv_mul_cancel]; simp
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (im σ.1 g).valᴴ ((im σ.1 g)⁻¹).valᴴ, hu, Matrix.one_mul]

def kr (A : ∀ σ, Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) : Matrix X.δ X.δ ℂ :=
  Matrix.of fun s t => ∏ σ, A σ (s σ) (t σ)

theorem kroneckerProd_mul (A B : ∀ σ, Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) : kr X (fun σ => A σ * B σ) = kr X A * kr X B := by
  ext s t
  simp only [kr, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem kroneckerProd_smul₂ (c : (K →+* ℂ) → ℂ) (A : ∀ σ, Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) :
    kr X (fun σ => c σ • A σ) = (∏ σ, c σ) • kr X A := by
  ext s t
  simp [kr, Finset.prod_mul_distrib]

theorem tensor_map_eq_kroneckerProd (g : GL (Fin N) K) : (X.tensorRepMatrix fun σ => g.val.map σ) = kr X fun σ => X.ξ σ (im σ g) := by
  ext s t
  simp only [Setup.tensorRepMatrix, kr, Matrix.of_apply]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have hd : (g.val.map σ).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (im σ g).isUnit).ne_zero
  rw [dif_pos hd]
  rw [show Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd = im σ g from Units.ext rfl]

theorem prod_c (f : (K →+* ℂ) → ℂ) : (∏ σ, if σ ∈ X.Φ then f σ else 1) = ∏ σ : X.Φ, f σ.1 := by
  rw [Fintype.prod_ite_mem, ← Finset.prod_coe_sort]

variable {X} {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}

theorem det_inv_eq (G : GL (Fin N) ℂ) : (G⁻¹).val.det = G.val.det⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]; simp)

theorem P_left_mem (hP : X.IsPol P) {σ : K →+* ℂ} (hσ : σ ∈ X.Φ) (G : GL (Fin N) ℂ) (U : Matrix (Fin N) (Fin N) ℂ) :
    P σ (U * (G⁻¹).val) = G.val.det ^ N • (X.ξ σ G * P σ U) := by
  have hc := (hP σ).1
  refine ext_dense (fun U => P σ (U * (G⁻¹).val)) (fun U => G.val.det ^ N • (X.ξ σ G * P σ U))
    (by fun_prop) (by fun_prop) (fun V => ?_) U
  rw [← Units.val_mul, (hP σ).2, (hP σ).2, if_pos hσ, if_pos hσ, Units.val_mul, Matrix.det_mul, det_inv_eq,
    _root_.mul_inv_rev, inv_inv, map_mul, Matrix.mul_smul, smul_smul, mul_zpow, _root_.inv_zpow', neg_neg, zpow_natCast]
  congr 1
  ring

theorem P_left_not (hP : X.IsPol P) {σ : K →+* ℂ} (hσ : σ ∉ X.Φ) (G : GL (Fin N) ℂ) (U : Matrix (Fin N) (Fin N) ℂ) :
    P σ (G.val * U) = X.ξ σ G * P σ U := by
  have hc := (hP σ).1
  refine ext_dense (fun U => P σ (G.val * U)) (fun U => X.ξ σ G * P σ U) (by fun_prop) (by fun_prop) (fun V => ?_) U
  rw [← Units.val_mul, (hP σ).2, (hP σ).2, if_neg hσ, if_neg hσ, map_mul]

theorem P_right_mem (hP : X.IsPol P) {σ : K →+* ℂ} (hσ : σ ∈ X.Φ) (G : GL (Fin N) ℂ) (U : Matrix (Fin N) (Fin N) ℂ) :
    P σ (G.val * U) = (G⁻¹).val.det ^ N • (P σ U * X.ξ σ G⁻¹) := by
  have hc := (hP σ).1
  refine ext_dense (fun U => P σ (G.val * U)) (fun U => (G⁻¹).val.det ^ N • (P σ U * X.ξ σ G⁻¹))
    (by fun_prop) (by fun_prop) (fun V => ?_) U
  rw [← Units.val_mul, (hP σ).2, (hP σ).2, if_pos hσ, if_pos hσ, Units.val_mul, Matrix.det_mul, det_inv_eq,
    _root_.mul_inv_rev, map_mul, Matrix.smul_mul, smul_smul, mul_zpow, zpow_neg G.val.det, zpow_natCast, inv_pow]

theorem P_right_not (hP : X.IsPol P) {σ : K →+* ℂ} (hσ : σ ∉ X.Φ) (G : GL (Fin N) ℂ) (U : Matrix (Fin N) (Fin N) ℂ) :
    P σ (U * G.val) = P σ U * X.ξ σ G := by
  have hc := (hP σ).1
  refine ext_dense (fun U => P σ (U * G.val)) (fun U => P σ U * X.ξ σ G) (by fun_prop) (by fun_prop) (fun V => ?_) U
  rw [← Units.val_mul, (hP σ).2, (hP σ).2, if_neg hσ, if_neg hσ, map_mul]

variable (X P)

def qm (u : X.ι → ℂ) (k : Matrix (Fin N) (Fin N) K) : Matrix X.δ X.δ ℂ :=
  kr X fun σ => P σ (if h : σ ∈ X.Φ then (mt u ⟨σ, h⟩)ᵀ else k.map σ)

theorem frac_eq (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (l u : X.ι → ℂ) :
    X.frac P φ a a' v' v l u = ∑ᶠ (k : Matrix (Fin N) (Fin N) K) (_ : ∀ σ : X.Φ, mt l σ = k.map σ.1),
      φ (a⁻¹.val * k.map (algebraMap K (FiniteAdeles₈ K)) * a'.val) * (v' ⬝ᵥ qm X P u k *ᵥ v) := by
  unfold Setup.frac
  refine finsum_congr fun k => finsum_congr_Prop (propext ⟨fun h σ => Matrix.ext fun r c => h (σ, r, c),
    fun h i => congrFun (congrFun (h i.1) i.2.1) i.2.2⟩) fun _ => ?_
  congr 4

end ArtinGaloisProofs.GaussianFractionEq
