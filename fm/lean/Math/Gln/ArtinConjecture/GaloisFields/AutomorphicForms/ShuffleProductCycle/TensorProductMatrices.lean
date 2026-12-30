import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SimplicialCycles
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

theorem eq_of_gl {m : Type} [Fintype m] [DecidableEq m] {E : Type} [TopologicalSpace E] [T2Space E]
    (f h : Matrix m m ℂ → E) (hf : Continuous f) (hh : Continuous h)
    (H : ∀ M : GL m ℂ, f M.val = h M.val) (M : Matrix m m ℂ) : f M = h M := by
  have hZ : {t : ℂ | (-M).charpoly.IsRoot t}.Finite :=
    Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero
  set A : ℂ → Matrix m m ℂ := fun t => t • (1 : Matrix m m ℂ) + M with hA
  have hcont : Continuous A := (continuous_id.smul continuous_const).add continuous_const
  have ht : Tendsto A (𝓝[≠] 0) (𝓝 M) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa [hA] using this
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f (A t) = h (A t) := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∉ {t : ℂ | (-M).charpoly.IsRoot t} \ {0} :=
      nhdsWithin_le_nhds ((hZ.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [h1, h2] with t ht1 ht2
    have hdet : IsUnit (A t).det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      apply ht1
      refine ⟨?_, ht2⟩
      show Polynomial.IsRoot _ t
      rw [Polynomial.IsRoot, Matrix.eval_charpoly]
      have e : Matrix.scalar m t - -M = A t := by
        simp [hA, Matrix.smul_one_eq_diagonal]
      rw [e]; exact h0
    exact H (Matrix.nonsingInvUnit _ hdet)
  exact tendsto_nhds_unique (((hf.tendsto M).comp ht).congr' hev) ((hh.tendsto M).comp ht)

theorem det_inv_gl {m : Type} [Fintype m] [DecidableEq m] (G : GL m ℂ) :
    (G⁻¹).val.det = (G.val.det)⁻¹ := by
  have hd : (G⁻¹).val.det * G.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_left hd

def tens {S : Type} [Fintype S] {d : S → ℕ} (M : ∀ s, Matrix (Fin (d s)) (Fin (d s)) ℂ) :
    Matrix (∀ s, Fin (d s)) (∀ s, Fin (d s)) ℂ := Matrix.of fun a b => ∏ s, M s (a s) (b s)

theorem tens_mul {S : Type} [Fintype S] [DecidableEq S] {d : S → ℕ} (A B : ∀ s, Matrix (Fin (d s)) (Fin (d s)) ℂ) :
    tens (fun s => A s * B s) = tens A * tens B := by
  ext a b
  simp only [tens, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem tens_smul {S : Type} [Fintype S] {d : S → ℕ} (c : S → ℂ) (A : ∀ s, Matrix (Fin (d s)) (Fin (d s)) ℂ) :
    tens (fun s => c s • A s) = (∏ s, c s) • tens A := by
  ext a b
  simp only [tens, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

section pol
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)
  (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)

theorem pol_M1 (hP : X.IsPol P) (σ : K →+* ℂ) (hσ : σ ∈ X.Φ) (G : GL (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    P σ (Y * (G⁻¹).val) = G.val.det ^ (N : ℤ) • (X.ξ σ G * P σ Y) := by
  refine eq_of_gl (fun Y => P σ (Y * (G⁻¹).val)) (fun Y => G.val.det ^ (N : ℤ) • (X.ξ σ G * P σ Y))
    ((hP σ).1.comp (continuous_id.mul continuous_const))
    (by have := (hP σ).1; fun_prop) (fun m => ?_) Y
  have e1 := (hP σ).2 (m * G⁻¹)
  have e2 := (hP σ).2 m
  simp only [if_pos hσ] at e1 e2
  show P σ (m.val * (G⁻¹).val) = _
  rw [← Units.val_mul, e1, e2, Units.val_mul, Matrix.det_mul, det_inv_gl, _root_.mul_inv_rev, inv_inv, map_mul,
    Matrix.mul_smul, smul_smul, mul_zpow, _root_.inv_zpow', neg_neg, mul_comm]

theorem pol_M2 (hP : X.IsPol P) (σ : K →+* ℂ) (hσ : σ ∉ X.Φ) (G : GL (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    P σ ((G⁻¹).val * Z) = X.ξ σ G⁻¹ * P σ Z := by
  refine eq_of_gl (fun Z => P σ ((G⁻¹).val * Z)) (fun Z => X.ξ σ G⁻¹ * P σ Z)
    ((hP σ).1.comp (continuous_const.mul continuous_id))
    (continuous_const.mul (hP σ).1) (fun m => ?_) Z
  have e1 := (hP σ).2 (G⁻¹ * m)
  have e2 := (hP σ).2 m
  simp only [if_neg hσ] at e1 e2
  show P σ ((G⁻¹).val * m.val) = _
  rw [← Units.val_mul, e1, e2, map_mul]

theorem pol_M3 (hP : X.IsPol P) (σ : K →+* ℂ) (hσ : σ ∈ X.Φ) (G : GL (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    P σ (G.val * Y) = G.val.det ^ (-(N : ℤ)) • (P σ Y * X.ξ σ G⁻¹) := by
  refine eq_of_gl (fun Y => P σ (G.val * Y)) (fun Y => G.val.det ^ (-(N : ℤ)) • (P σ Y * X.ξ σ G⁻¹))
    ((hP σ).1.comp (continuous_const.mul continuous_id))
    (by have := (hP σ).1; fun_prop) (fun m => ?_) Y
  have e1 := (hP σ).2 (G * m)
  have e2 := (hP σ).2 m
  simp only [if_pos hσ] at e1 e2
  show P σ (G.val * m.val) = _
  rw [← Units.val_mul, e1, e2, Units.val_mul, Matrix.det_mul, _root_.mul_inv_rev, map_mul,
    Matrix.smul_mul, smul_smul, mul_zpow]

theorem isPol_apply_mul_right_of_notMem (hP : X.IsPol P) (σ : K →+* ℂ) (hσ : σ ∉ X.Φ) (G : GL (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    P σ (Z * G.val) = P σ Z * X.ξ σ G := by
  refine eq_of_gl (fun Z => P σ (Z * G.val)) (fun Z => P σ Z * X.ξ σ G)
    ((hP σ).1.comp (continuous_id.mul continuous_const))
    ((hP σ).1.mul continuous_const) (fun m => ?_) Z
  have e1 := (hP σ).2 (m * G)
  have e2 := (hP σ).2 m
  simp only [if_neg hσ] at e1 e2
  show P σ (m.val * G.val) = _
  rw [← Units.val_mul, e1, e2, map_mul]

end pol
end ArtinGaloisProofs.z6cyc2
