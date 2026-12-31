import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.HeckeStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section

namespace ArtinGaloisProofs.InductionPolynomialRoots
open LocalCorrespondence

theorem invN_eq_top_of_unramified₂ {x : LF} {n : ℕ} {V : WD x n} (h : V.Unr) : V.inertiaInvariantsKerMonodromy = ⊤ := by
  rw [WD.inertiaInvariantsKerMonodromy, h.2, h.1]
  simp

theorem det_restrict_top {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (h : ∀ a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)), A.mulVecLin a ∈ (⊤ : Submodule ℂ (Fin n → ℂ))) :
    LinearMap.det (A.mulVecLin.restrict h) = A.det := by
  let e : (⊤ : Submodule ℂ (Fin n → ℂ)) ≃ₗ[ℂ] (Fin n → ℂ) := Submodule.topEquiv
  rw [← LinearMap.det_conj (A.mulVecLin.restrict h) e]
  have : (e : _ →ₗ[ℂ] _) ∘ₗ A.mulVecLin.restrict h ∘ₗ (e.symm : _ →ₗ[ℂ] _) = Matrix.toLin' A := by
    ext v i
    rfl
  rw [this, LinearMap.det_toLin']

theorem linv_eq_det_of_unramified {x : LF} {n : ℕ} {V : WD x n} (h : V.Unr) (Φ : x.W) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).det := by
  rw [WD.WeilDeligneLFactorInv, invN_eq_top_of_unramified₂ h, detOn, dif_pos (fun _ _ => Submodule.mem_top)]
  exact det_restrict_top _ _

theorem det_one_sub {M : Matrix (Fin 1) (Fin 1) ℂ} (c : ℂ) : (1 - c • M).det = 1 - c * M 0 0 := by
  rw [Matrix.det_unique]; simp

theorem roots_charpoly_one (M : Matrix (Fin 1) (Fin 1) ℂ) : M.charpoly.roots = {M 0 0} := by
  have : M.charpoly = X - C (M 0 0) := by
    rw [Matrix.charpoly, Matrix.det_unique]
    simp
  rw [this, roots_X_sub_C]

theorem det_rho_ne {x : LF} {n : ℕ} (V : WD x n) (w : x.W) : (V.ρ w).det ≠ 0 := by
  intro h
  have e : V.ρ w * V.ρ w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have := congrArg Matrix.det e
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem rho_ne_one {x : LF} (V : WD x 1) (w : x.W) : V.ρ w 0 0 ≠ 0 := by
  have := det_rho_ne V w
  rwa [Matrix.det_unique] at this

theorem isInd_equiv {x : LF} {ι κ : Type} [Fintype ι] [Fintype κ] {y : ι → LF} {m n : ℕ}
    {e : ∀ i, Ext x (y i)} {V : ∀ i, WD (y i) m} {U : WD x n} (h : WD.IsInd e V U) (σ : κ ≃ ι) :
    WD.IsInd (fun k => e (σ k)) (fun k => V (σ k)) U := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  refine ⟨by rw [hn]; exact (Equiv.sum_comp σ (fun i => (e i).deg * m)).symm, fun k => j (σ k), ?_, fun k => hj (σ k)⟩
  rw [← hsp]
  exact Equiv.iSup_comp (g := fun i => ⨆ w, LinearMap.range (U.ρ w * j i).mulVecLin) σ

end ArtinGaloisProofs.InductionPolynomialRoots
