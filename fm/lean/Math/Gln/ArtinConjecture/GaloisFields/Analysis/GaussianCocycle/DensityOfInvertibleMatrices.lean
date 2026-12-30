import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.ComparisonHomotopy
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaussianFractionEq
open ArtinGalois.Z ArtinSoluble

theorem gauss_eq {J : Type} [Fintype J] [DecidableEq J] (H H' : J → Matrix J J ℂ) (α α' : ArtinSoluble.Z.K.Frac J)
    (T : (J → ℂ) ≃ (J → ℂ)) (S : Matrix J J ℂ) (h1 : ∀ i l, H' i *ᵥ star (T l) = S *ᵥ (H i *ᵥ star l))
    (h2 : ∀ l u, T l ⬝ᵥ (S *ᵥ u) = l ⬝ᵥ u) (h3 : ∀ l u, α' (T l) (S *ᵥ u) * S.det = α l u) :
    ArtinSoluble.Z.K.gauss H' α' = ArtinSoluble.Z.K.gauss H α := by
  unfold ArtinSoluble.Z.K.gauss
  congr 1
  funext t
  unfold ArtinSoluble.Z.K.gaussAt
  rw [← T.tsum_eq]
  refine tsum_congr fun l => ?_
  have hs : (∑ i, (t i : ℂ) • H' i) *ᵥ star (T l) = S *ᵥ ((∑ i, (t i : ℂ) • H i) *ᵥ star l) := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, h1, Matrix.mulVec_sum, Matrix.mulVec_smul]
  have hd : (Matrix.of fun i => H' i *ᵥ star (T l)) = (Matrix.of fun i => H i *ᵥ star l) * Sᵀ := by
    ext i j
    rw [Matrix.of_apply, h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [ArtinSoluble.Z.K.herm, hs, hd, h2, Matrix.det_mul, Matrix.det_transpose]
  rw [← h3]
  ring

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {N : ℕ}

def mt (l : Φ × Fin N × Fin N → ℂ) (σ : Φ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun r c => l (σ, r, c)

theorem eq_of_mt_eq {l l' : Φ × Fin N × Fin N → ℂ} (h : ∀ σ, mt l σ = mt l' σ) : l = l' :=
  funext fun i => congrFun (congrFun (h i.1) i.2.1) i.2.2

def eL : Φ × Fin N × Fin N ≃ Fin N × (Φ × Fin N) where
  toFun i := (i.2.1, (i.1, i.2.2))
  invFun i := (i.2.1, i.1, i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def eR : Φ × Fin N × Fin N ≃ Fin N × (Φ × Fin N) where
  toFun i := (i.2.2, (i.1, i.2.1))
  invFun i := (i.2.1, i.2.2, i.1)
  left_inv _ := rfl
  right_inv _ := rfl

def lmul (A : Φ → Matrix (Fin N) (Fin N) ℂ) : Matrix (Φ × Fin N × Fin N) (Φ × Fin N × Fin N) ℂ :=
  (Matrix.blockDiagonal fun k : Φ × Fin N => A k.1).submatrix eL eL

def rmul (A : Φ → Matrix (Fin N) (Fin N) ℂ) : Matrix (Φ × Fin N × Fin N) (Φ × Fin N × Fin N) ℂ :=
  (Matrix.blockDiagonal fun k : Φ × Fin N => (A k.1)ᵀ).submatrix eR eR

theorem mt_lmul_mulVec (A : Φ → Matrix (Fin N) (Fin N) ℂ) (l : Φ × Fin N × Fin N → ℂ) (σ : Φ) :
    mt (lmul A *ᵥ l) σ = A σ * mt l σ := by
  ext r c
  simp [mt, lmul, eL, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, ite_and, Finset.sum_ite_eq]

theorem mt_rmul_mulVec (A : Φ → Matrix (Fin N) (Fin N) ℂ) (l : Φ × Fin N × Fin N → ℂ) (σ : Φ) :
    mt (rmul A *ᵥ l) σ = mt l σ * A σ := by
  ext r c
  simp [mt, rmul, eR, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, ite_and, Finset.sum_ite_eq, mul_comm]

theorem det_lmul (A : Φ → Matrix (Fin N) (Fin N) ℂ) : (lmul A).det = ∏ σ, (A σ).det ^ N := by
  simp [lmul, Matrix.det_blockDiagonal, Fintype.prod_prod_type]

theorem det_rmul (A : Φ → Matrix (Fin N) (Fin N) ℂ) : (rmul A).det = ∏ σ, (A σ).det ^ N := by
  simp [rmul, Matrix.det_blockDiagonal, Fintype.prod_prod_type]

theorem dotProduct_eq_sum_trace (l u : Φ × Fin N × Fin N → ℂ) : l ⬝ᵥ u = ∑ σ, (mt l σ * (mt u σ)ᵀ).trace := by
  simp [dotProduct, Matrix.trace, Matrix.mul_apply, mt, Fintype.sum_prod_type]

def lEquiv (G : Φ → GL (Fin N) ℂ) : (Φ × Fin N × Fin N → ℂ) ≃ (Φ × Fin N × Fin N → ℂ) where
  toFun l := lmul (fun σ => (G σ).val) *ᵥ l
  invFun l := lmul (fun σ => (G σ)⁻¹.val) *ᵥ l
  left_inv l := eq_of_mt_eq fun σ => by rw [mt_lmul_mulVec, mt_lmul_mulVec, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
  right_inv l := eq_of_mt_eq fun σ => by rw [mt_lmul_mulVec, mt_lmul_mulVec, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp

def rEquiv (G : Φ → GL (Fin N) ℂ) : (Φ × Fin N × Fin N → ℂ) ≃ (Φ × Fin N × Fin N → ℂ) where
  toFun l := rmul (fun σ => (G σ).val) *ᵥ l
  invFun l := rmul (fun σ => (G σ)⁻¹.val) *ᵥ l
  left_inv l := eq_of_mt_eq fun σ => by rw [mt_rmul_mulVec, mt_rmul_mulVec, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
  right_inv l := eq_of_mt_eq fun σ => by rw [mt_rmul_mulVec, mt_rmul_mulVec, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp

theorem ext_dense {β : Type} [TopologicalSpace β] [T2Space β] (f h : Matrix (Fin N) (Fin N) ℂ → β)
    (hf : Continuous f) (hh : Continuous h) (e : ∀ G : GL (Fin N) ℂ, f G.val = h G.val)
    (U : Matrix (Fin N) (Fin N) ℂ) : f U = h U := by
  let c : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => U - z • 1
  have hc : Continuous c := by unfold c; fun_prop
  have c0 : c 0 = U := by simp [c]
  have ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (c z) = h (c z) := by
    have hfin := (Polynomial.finite_setOf_isRoot U.charpoly_monic.ne_zero)
    filter_upwards [mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((hfin.diff (t := {0})).isClosed.isOpen_compl.mem_nhds (by simp)))) (fun z hz => hz)] with z hz
    have hd : (c z).det ≠ 0 := by
      have h0 : U.charpoly.eval z ≠ 0 := fun h0 => hz.2 ⟨h0, hz.1⟩
      have hneg : c z = -(Matrix.scalar (Fin N) z - U) := by
        simp [c, Matrix.smul_one_eq_diagonal]
      rw [hneg, Matrix.det_neg, ← Matrix.eval_charpoly]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0
    exact e (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd)
  have t1 : Tendsto (fun z => f (c z)) (𝓝[≠] (0 : ℂ)) (𝓝 (f U)) := by
    simpa only [c0, Function.comp_def] using ((hf.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun z => h (c z)) (𝓝[≠] (0 : ℂ)) (𝓝 (h U)) := by
    simpa only [c0, Function.comp_def] using ((hh.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq t1 t2 ev

end ArtinGaloisProofs.GaussianFractionEq
