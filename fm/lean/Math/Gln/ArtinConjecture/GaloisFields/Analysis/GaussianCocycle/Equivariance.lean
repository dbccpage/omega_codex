import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianCocycle.FractionTransformation
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaussianFractionEq
open ArtinGalois.Z ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
  (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)

theorem qm_left_equivariant (hP : X.IsPol P) (g : GL (Fin N) K) (u : X.ι → ℂ) (m : Matrix (Fin N) (Fin N) K) :
    qm X P (lmul (fun σ : X.Φ => ((im σ.1 g)⁻¹).valᵀ) *ᵥ u) (g.val * m) =
      (∏ σ : X.Φ, (im σ.1 g).val.det ^ N) • (X.ρ false g * qm X P u m) := by
  have hr : X.ρ false g = kr X fun σ => X.ξ σ (im σ g) := by simp [Setup.ρ, tensor_map_eq_kroneckerProd]
  rw [hr, qm, qm, ← kroneckerProd_mul, ← prod_c X (fun σ => (im σ g).val.det ^ N), ← kroneckerProd_smul₂]
  congr 1
  funext σ
  by_cases h : σ ∈ X.Φ
  · rw [dif_pos h, dif_pos h, if_pos h, mt_lmul_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact P_left_mem hP h _ _
  · rw [dif_neg h, dif_neg h, if_neg h, one_smul, Matrix.map_mul, ← im_val]
    exact P_left_not hP h _ _

theorem qm_right_equivariant (hP : X.IsPol P) (g : GL (Fin N) K) (u : X.ι → ℂ) (m : Matrix (Fin N) (Fin N) K) :
    qm X P (rmul (fun σ : X.Φ => (im σ.1 g).valᵀ) *ᵥ u) (m * g⁻¹.val) =
      (∏ σ : X.Φ, ((im σ.1 g)⁻¹).val.det ^ N) • (qm X P u m * (X.ρ true g)ᵀ) := by
  have hr : (X.ρ true g)ᵀ = kr X fun σ => X.ξ σ (im σ g⁻¹) := by
    rw [Setup.ρ, if_pos rfl, Matrix.transpose_transpose]; exact tensor_map_eq_kroneckerProd X g⁻¹
  rw [hr, qm, qm, ← kroneckerProd_mul, ← prod_c X (fun σ => ((im σ g)⁻¹).val.det ^ N), ← kroneckerProd_smul₂]
  congr 1
  funext σ
  by_cases h : σ ∈ X.Φ
  · rw [dif_pos h, dif_pos h, if_pos h, mt_rmul_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose,
      show im σ g⁻¹ = (im σ g)⁻¹ from map_inv _ _]
    exact P_right_mem hP h _ _
  · rw [dif_neg h, dif_neg h, if_neg h, one_smul, Matrix.map_mul, ← im_val]
    exact P_right_not hP h _ _

theorem gauss_left (hP : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (g : GL (Fin N) K)
    (u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.ι → X.H) (v' v : X.δ → ℂ) :
    ArtinSoluble.Z.K.gauss (fun i => X.form (X.act g (x i)) (x' i)) (X.frac P φ (iK K N g * a * u) a' v' v) =
      ArtinSoluble.Z.K.gauss (fun i => X.form (x i) (x' i)) (X.frac P φ a a' ((X.ρ false g)ᵀ *ᵥ v') v) := by
  let G : X.Φ → GL (Fin N) ℂ := fun σ => im σ.1 g
  have hdd : ∀ σ, ((G σ)⁻¹).val * (G σ).val = 1 := fun σ => by rw [← Units.val_mul, inv_mul_cancel]; simp
  refine gauss_eq _ _ _ _ (lEquiv G) (lmul fun σ => ((G σ)⁻¹).valᵀ) (fun i l => form_left X g (x i) (x' i) l)
    (fun l w => ?_) (fun l w => ?_)
  · rw [dotProduct_eq_sum_trace, dotProduct_eq_sum_trace]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show mt (lEquiv G l) σ = _ from mt_lmul_mulVec _ l σ, mt_lmul_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hdd, Matrix.one_mul]
  · rw [frac_eq, frac_eq, ← finsum_comp_equiv (Units.mulLeft g), finsum_mul]
    refine finsum_congr fun m => ?_
    rw [finsum_eq_if, finsum_eq_if, ite_mul, zero_mul]
    refine if_congr (forall_congr' fun σ => ?_) ?_ rfl
    · rw [Units.mulLeft_apply, show mt (lEquiv G l) σ = _ from mt_lmul_mulVec _ l σ, Matrix.map_mul]
      exact (G σ).isUnit.mul_right_inj
    · rw [Units.mulLeft_apply, qm_left_equivariant X P hP]
      have hk : (iK K N g * a * u)⁻¹.val * (g.val * m).map (algebraMap K (FiniteAdeles₈ K)) * a'.val =
          u⁻¹.val * (a⁻¹.val * m.map (algebraMap K (FiniteAdeles₈ K)) * a'.val) := by
        rw [Matrix.map_mul, show g.val.map (algebraMap K (FiniteAdeles₈ K)) = (iK K N g).val from rfl]
        simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (iK K N g)⁻¹.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      have hs : (∏ σ : X.Φ, (G σ).val.det ^ N) * (lmul fun σ => ((G σ)⁻¹).valᵀ).det = 1 := by
        rw [det_lmul, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun σ _ => ?_
        rw [Matrix.det_transpose, ← mul_pow, mul_comm, ← Matrix.det_mul, hdd, Matrix.det_one, one_pow]
      rw [hk, (hφ.2.2 _ (inv_mem hu) _).2, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, smul_eq_mul]
      linear_combination (φ (a⁻¹.val * m.map (algebraMap K (FiniteAdeles₈ K)) * a'.val) *
        ((X.ρ false g)ᵀ *ᵥ v' ⬝ᵥ qm X P w m *ᵥ v)) * hs

theorem gauss_right (hP : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (g : GL (Fin N) K)
    (u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.ι → X.H) (v' v : X.δ → ℂ) :
    ArtinSoluble.Z.K.gauss (fun i => X.form (x i) (X.act g (x' i))) (X.frac P φ a (iK K N g * a' * u) v' v) =
      ArtinSoluble.Z.K.gauss (fun i => X.form (x i) (x' i)) (X.frac P φ a a' v' ((X.ρ true g)ᵀ *ᵥ v)) := by
  let G : X.Φ → GL (Fin N) ℂ := fun σ => im σ.1 g
  have hdd : ∀ σ, ((G σ)⁻¹).val * (G σ).val = 1 := fun σ => by rw [← Units.val_mul, inv_mul_cancel]; simp
  refine gauss_eq _ _ _ _ (rEquiv fun σ => (G σ)⁻¹) (rmul fun σ => (G σ).valᵀ)
    (fun i l => form_right X g (x i) (x' i) l) (fun l w => ?_) (fun l w => ?_)
  · rw [dotProduct_eq_sum_trace, dotProduct_eq_sum_trace]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show mt (rEquiv _ l) σ = _ from mt_rmul_mulVec _ l σ, mt_rmul_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ (G σ).val, hdd, Matrix.one_mul]
  · rw [frac_eq, frac_eq, ← finsum_comp_equiv (Units.mulRight g⁻¹), finsum_mul]
    refine finsum_congr fun m => ?_
    rw [finsum_eq_if, finsum_eq_if, ite_mul, zero_mul]
    refine if_congr (forall_congr' fun σ => ?_) ?_ rfl
    · rw [Units.mulRight_apply, show mt (rEquiv _ l) σ = _ from mt_rmul_mulVec _ l σ, Matrix.map_mul,
        show (G σ)⁻¹ = im σ.1 g⁻¹ from (map_inv _ _).symm]
      exact (im σ.1 g⁻¹).isUnit.mul_left_inj
    · rw [Units.mulRight_apply, qm_right_equivariant X P hP]
      have hk : a⁻¹.val * (m * g⁻¹.val).map (algebraMap K (FiniteAdeles₈ K)) * (iK K N g * a' * u).val =
          a⁻¹.val * m.map (algebraMap K (FiniteAdeles₈ K)) * a'.val * u.val := by
        rw [Matrix.map_mul, show g⁻¹.val.map (algebraMap K (FiniteAdeles₈ K)) = (iK K N g)⁻¹.val from rfl]
        simp only [Units.val_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (iK K N g)⁻¹.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      have hs : (∏ σ : X.Φ, ((G σ)⁻¹).val.det ^ N) * (rmul fun σ => (G σ).valᵀ).det = 1 := by
        rw [det_rmul, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun σ _ => ?_
        rw [Matrix.det_transpose, ← mul_pow, ← Matrix.det_mul, hdd, Matrix.det_one, one_pow]
      rw [hk, (hφ.2.2 _ hu _).1, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, smul_eq_mul]
      linear_combination (φ (a⁻¹.val * m.map (algebraMap K (FiniteAdeles₈ K)) * a'.val) *
        (v' ⬝ᵥ qm X P w m *ᵥ ((X.ρ true g)ᵀ *ᵥ v))) * hs

end ArtinGaloisProofs.GaussianFractionEq

theorem ArtinGalois.GaussianPrismHomotopy.gaussEqv_holds : ArtinGalois.GaussianPrismHomotopy.GaussEqv := by
  unfold ArtinGalois.GaussianPrismHomotopy.GaussEqv
  intro K _ _ N X P φ hP hφ _ g u hu a a' x x' _ _ v' v
  exact ⟨ArtinGaloisProofs.GaussianFractionEq.gauss_left X P hP φ hφ g u hu a a' x x' v' v,
    ArtinGaloisProofs.GaussianFractionEq.gauss_right X P hP φ hφ g u hu a a' x x' v' v⟩
