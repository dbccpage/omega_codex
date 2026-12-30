import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.SummandRightEquivariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma inv_conj (H Hi Y : Matrix (Fin N) (Fin N) ℂ) (h1 : Hi * H = 1) (h2 : H * Hi = 1) :
    (H * Y * Hᴴ)⁻¹ = Hiᴴ * Y⁻¹ * Hi := by
  have e : (Hᴴ)⁻¹ = Hiᴴ := Matrix.inv_eq_left_inv (by rw [← conjTranspose_mul, h2, conjTranspose_one])
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv h1, e, Matrix.mul_assoc]

lemma inv_hm_act (h : GL (Fin N) K) (x : X.H) (σ : X.Φ) : (hm (X.act h x σ))⁻¹ =
    ((h⁻¹).val.map σ.1)ᴴ * (hm (x σ))⁻¹ * (h⁻¹).val.map σ.1 := by
  rw [hermitianMatrix_act_eq₂]; exact inv_conj _ _ _ (map_inv_mul_map_eq_one₂ h σ.1) (map_mul_map_inv_eq_one₂ h σ.1)

lemma hcc (h : GL (Fin N) K) (σ : X.Φ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    (h.val.map σ.1)ᴴ * (((h⁻¹).val.map σ.1)ᴴ * Y) = Y := by
  rw [← Matrix.mul_assoc, ← conjTranspose_mul, map_inv_mul_map_eq_one₂, conjTranspose_one, Matrix.one_mul]

lemma hii (h : GL (Fin N) K) (σ : X.Φ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    (h⁻¹).val.map σ.1 * (h.val.map σ.1 * Y) = Y := by
  rw [← Matrix.mul_assoc, map_inv_mul_map_eq_one₂, Matrix.one_mul]

lemma u_mv1 (x x' : X.H) (h l : GL (Fin N) K) (σ : X.Φ) :
    X.u (X.act h x) x' (h * l) σ = X.u x x' l σ * (h⁻¹).val.map σ.1 := by
  simp only [Setup.u, inv_hm_act, map_mul', conjTranspose_mul, Matrix.mul_assoc, hcc]

lemma du_act_left (x x' : X.H) (h l : GL (Fin N) K) (v : X.H × X.H) (σ : X.Φ) :
    X.du (X.act h x) x' (h * l) (X.act h v.1, v.2) σ = X.du x x' l v σ * (h⁻¹).val.map σ.1 := by
  simp only [Setup.du, u_mv1, inv_hm_act]
  simp only [hermitianMatrix_act_eq₂, map_mul', conjTranspose_mul, Matrix.mul_assoc, hcc, hii, Matrix.sub_mul]

lemma dlog_mv1 (x v : X.H) (h : GL (Fin N) K) : X.dlog (X.act h x) (X.act h v) = X.dlog x v := by
  simp only [Setup.dlog]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [inv_hm_act, hermitianMatrix_act_eq₂]
  simp only [Matrix.mul_assoc, hii, hcc]
  rw [Matrix.trace_mul_comm]
  have e : (h.val.map σ.1)ᴴ * ((h⁻¹).val.map σ.1)ᴴ = 1 := by
    rw [← conjTranspose_mul, map_inv_mul_map_eq_one₂, conjTranspose_one]
  simp only [Matrix.mul_assoc, e, Matrix.mul_one]

lemma Q_mv1 {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (h l : GL (Fin N) K) :
    X.Q (X.act h x) x' (h * l) = (∏ σ : X.Φ, ((h⁻¹).val.map σ.1).det ^ (-(N : ℤ))) •
      (X.tensorRepMatrix (fun σ => h.val.map σ) * X.Q x x' l) := by
  have hy : ∀ σ : K →+* ℂ, (if hσ : σ ∈ X.Φ then (X.u x x' l ⟨σ, hσ⟩)⁻¹ else l.val.map σ).det ≠ 0 := fun σ => by
    split_ifs with hσ
    · rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (u_det_ne X hx hx' l _)
    · exact det_map_ne l σ
  have ey : (fun σ : K →+* ℂ => if hσ : σ ∈ X.Φ then (X.u (X.act h x) x' (h * l) ⟨σ, hσ⟩)⁻¹ else (h * l).val.map σ) =
      fun σ : K →+* ℂ => h.val.map σ * (if hσ : σ ∈ X.Φ then (X.u x x' l ⟨σ, hσ⟩)⁻¹ else l.val.map σ) := by
    funext σ
    split_ifs with hσ
    · rw [u_mv1, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (map_mul_map_inv_eq_one₂ h σ)]
    · exact map_mul' h l σ
  simp only [Setup.Q]
  rw [ey, tensorMatrix_mul₃ X _ _ (fun σ => det_map_ne h σ) hy]
  simp only [u_mv1, det_mul, mul_zpow, Finset.prod_mul_distrib, mul_smul_comm, mul_smul]
  rw [smul_comm]

theorem smd_left_equivariant (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (h : GL (Fin N) K)
    {u0 : FiniteAdelicGeneralLinear₂ K N} (hu0 : u0 ∈ X.U) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    {η' : X.ValuedDifferentialForm X.q'} (hη' : X.Closed true η') (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (l : GL (Fin N) K)
    (w : κ X → X.H × X.H) :
    dlogKernelSummand X φ (iK K N h * a * u0) a' (X.act h x) x' (η' (X.act h x) (iK K N h * a * u0)) β (h * l)
      (fun j => (X.act h (w j).1, (w j).2)) = dlogKernelSummand X φ a a' x x' (η' x a) β l w := by
  have hhx := act_cone X h hx
  have hα : ∀ v : Fin X.q' → X.H, η' (X.act h x) (iK K N h * a * u0) (fun i => X.act h (v i)) =
      (X.tensorRepMatrix (fun σ => (h⁻¹).val.map σ))ᵀ *ᵥ η' x a v := fun v => by
    rw [hη'.lev u0 hu0 _ hhx, hη'.eqv h x hx a v]; simp [Setup.ρ]
  have hφ' : φ ((iK K N h * a * u0)⁻¹ * iK K N (h * l) * a').val = φ (a⁻¹ * iK K N l * a').val := by
    have e : (iK K N h * a * u0)⁻¹ * iK K N (h * l) * a' = u0⁻¹ * (a⁻¹ * iK K N l * a') := by
      simp only [map_mul]; group
    rw [e, Units.val_mul]; exact (hφ.2.2 u0⁻¹ (X.U.inv_mem hu0) _).2
  have htr : ∀ σ : X.Φ, (X.u (X.act h x) x' (h * l) σ * (h * l).val.map σ.1).trace =
      (X.u x x' l σ * l.val.map σ.1).trace := fun σ => by
    rw [u_mv1, map_mul', Matrix.mul_assoc, hii]
  have hdet := det_right X (fun i σ => X.du x x' l (w (.inr (.inr (.inl i)))) σ) (fun σ => (h⁻¹).val.map σ.1)
  have hps : (∏ σ : X.Φ, ((h⁻¹).val.map σ.1).det ^ N) * ∏ σ : X.Φ, ((h⁻¹).val.map σ.1).det ^ (-(N : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (det_map_ne h⁻¹ σ.1))]
  simp only [dlogKernelSummand, hφ', htr, du_act_left, hdet, Q_mv1 X hx hx', hα, dlog_mv1]
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ten_map_inv_mul_ten_map, Matrix.one_mul, smul_eq_mul]
  linear_combination (X.dlog x (w (.inl ())).1 * (φ (a⁻¹ * iK K N l * a').val *
    cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
    (Matrix.of fun i j : X.ι => X.du x x' l (w (.inr (.inr (.inl i)))) j.1 j.2.1 j.2.2).det *
    (η' x a (fun i => (w (.inr (.inl i))).1) ⬝ᵥ X.Q x x' l *ᵥ β (fun i => (w (.inr (.inr (.inr i)))).2)))) * hps

end ArtinGaloisProofs.ThetaIntegralHolomorphy
