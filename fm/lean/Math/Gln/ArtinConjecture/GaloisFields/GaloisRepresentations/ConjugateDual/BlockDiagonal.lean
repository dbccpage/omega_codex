import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.GeneralizedEigenspaces
set_option autoImplicit false
open Module Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

theorem charpoly_blockDiag {k : ℕ} {d : Fin k → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (Matrix.blockDiagonal' A).charpoly = ∏ i, (A i).charpoly := by
  have e : charmatrix (Matrix.blockDiagonal' A) = Matrix.blockDiagonal' fun i => charmatrix (A i) := by
    ext ⟨i, a⟩ ⟨j, c⟩
    by_cases h : i = j
    · subst h
      by_cases hac : a = c
      · subst hac; simp [charmatrix_apply, Matrix.blockDiagonal'_apply]
      · simp [charmatrix_apply, Matrix.blockDiagonal'_apply, hac]
    · have h' : (⟨i, a⟩ : Σ i, Fin (d i)) ≠ ⟨j, c⟩ := fun h0 => h (congrArg Sigma.fst h0)
      simp [charmatrix_apply, Matrix.blockDiagonal'_apply_ne _ _ _ h, h']
  rw [Matrix.charpoly, e, (Matrix.blockTriangular_blockDiagonal' _).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.charpoly, ← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  congr 1
  ext a c
  simp [Matrix.toSquareBlock_def, Equiv.sigmaSubtype]

theorem charpoly_pi_comp_proj {k : ℕ} {M : Fin k → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, FiniteDimensional ℂ (M i)] (f : ∀ i, M i →ₗ[ℂ] M i) :
    (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i).charpoly = ∏ i, (f i).charpoly := by
  let b := fun i => Module.finBasis ℂ (M i)
  have e : LinearMap.toMatrix (Pi.basis b) (Pi.basis b) (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) =
      Matrix.blockDiagonal' fun i => LinearMap.toMatrix (b i) (b i) (f i) := by
    ext ⟨i, a⟩ ⟨j, c⟩
    by_cases h : i = j
    · subst h
      simp [LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr]
    · simp [LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr, Matrix.blockDiagonal'_apply_ne _ _ _ h,
        Pi.single_eq_of_ne h]
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basis b), e, charpoly_blockDiag]
  exact Finset.prod_congr rfl fun i _ => LinearMap.charpoly_toMatrix (f i) (b i)

section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem nrm_ne' (s : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm s w ≠ 0 := by
  unfold LocalCorrespondence.LF.nrm
  rw [Ne, Complex.cpow_eq_zero_iff]
  have : 0 < x.q := Nat.pos_of_ne_zero (by
    unfold LocalCorrespondence.LF.q; rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot)
  exact fun h0 => (Nat.cast_ne_zero.2 this.ne') h0.1

theorem nrm_deg0 (s : ℂ) {w : x.W} (hw : LocalCorrespondence.LF.deg w = 0) : LocalCorrespondence.LF.nrm s w = 1 := by
  unfold LocalCorrespondence.LF.nrm; simp [hw]

theorem sum_equiv' {k : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n}
    (h : WD.IsSum V s U) :
    ∃ ψ : (∀ i, Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), (∀ c, U.N *ᵥ ψ c = ψ fun i => (V i).N *ᵥ c i) ∧
      ∀ w c, U.ρ w *ᵥ ψ c = ψ fun i => LocalCorrespondence.LF.nrm (s i) w • ((V i).ρ w *ᵥ c i) := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  let f : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hf : ∀ c, f c = ∑ i, j i *ᵥ c i := fun c => by simp [f, LinearMap.sum_apply]
  have hs : Function.Surjective f := by
    refine LinearMap.range_eq_top.1 ?_
    rw [eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨Pi.single i b, ?_⟩
    rw [hf, Finset.sum_eq_single i (fun o _ ho => by simp [ho]) (by simp)]
    simp
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_pi_fintype, hn])).2 hs
  refine ⟨LinearEquiv.ofBijective f ⟨hi, hs⟩, fun c => ?_, fun w c => ?_⟩
  · show U.N *ᵥ f c = f _
    simp only [hf, Matrix.mulVec_sum, Matrix.mulVec_mulVec, (hj _).1]
  · show U.ρ w *ᵥ f c = f _
    simp only [hf, Matrix.mulVec_sum, Matrix.mulVec_mulVec, (hj _).2 w, Matrix.smul_mulVec, Matrix.mulVec_smul]

end wd
end ArtinGaloisProofs.a12_b41
