import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.UnramifiedCharacters
set_option autoImplicit false
open Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompatibilityOffP
open LocalCorrespondence

theorem sum_mat {x : LF} {n : ℕ} {V : WD x n} {U : Fin n → WD x 1} (h : WD.IsSum U 0 V) (π : Equiv.Perm (Fin n)) :
    ∃ J : GL (Fin n) ℂ, V.N * J.val = 0 ∧
      ∀ w, V.ρ w * J.val = J.val * diagonal (fun c => (U (π c)).ρ w 0 0) := by
  obtain ⟨-, j, hspan, hj⟩ := h
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c => j (π c) r 0
  have hcol : ∀ i (y : Fin 1 → ℂ), (j i) *ᵥ y = M *ᵥ (Pi.single (π.symm i) (y 0)) := by
    intro i y
    ext r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, M, Matrix.of_apply]
    rw [Finset.sum_eq_single (π.symm i)]
    · rw [Equiv.apply_symm_apply, Pi.single_eq_same]
    · intro c _ hc
      simp [hc]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  have hsurj : Function.Surjective M.mulVec := by
    intro z
    have hz : z ∈ (⨆ i, LinearMap.range (j i).mulVecLin) := hspan ▸ Submodule.mem_top
    have hle : (⨆ i, LinearMap.range (j i).mulVecLin) ≤ LinearMap.range M.mulVecLin := by
      refine iSup_le fun i => ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨_, (hcol i y).symm⟩
    obtain ⟨u, hu⟩ := hle hz
    exact ⟨u, hu⟩
  have hM : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.1 hsurj
  refine ⟨hM.unit, ?_, fun w => ?_⟩
  · rw [IsUnit.unit_spec]
    ext r c
    have := congrFun (congrFun ((hj (π c)).1) r) 0
    rw [nil_one, Matrix.mul_zero] at this
    simp only [Matrix.mul_apply, Matrix.zero_apply] at this ⊢
    simpa [M] using this
  · rw [IsUnit.unit_spec]
    ext r c
    have := congrFun (congrFun ((hj (π c)).2 w) r) 0
    rw [Pi.zero_apply, nrm_zero, one_smul] at this
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Fin.sum_univ_one] at this ⊢
    simpa [M] using this

theorem conj_of_sum {x : LF} {n : ℕ} {V1 V2 : WD x n} {U1 U2 : Fin n → WD x 1} (hU1 : ∀ j, (U1 j).Unr)
    (hU2 : ∀ j, (U2 j).Unr) (h1 : WD.IsSum U1 0 V1) (h2 : WD.IsSum U2 0 V2) {Φ : x.W} (hΦ : LF.deg Φ = -1)
    (hp : ∏ j, (X - C ((U1 j).ρ Φ 0 0)) = ∏ j, (X - C ((U2 j).ρ Φ 0 0))) :
    V1.N = 0 ∧ ∃ Y : GL (Fin n) ℂ, ∀ w, V2.ρ w * Y.val = Y.val * V1.ρ w := by
  obtain ⟨π, hπ⟩ := perm_of_prod _ _ hp
  have hc : ∀ c w, (U1 (π c)).ρ w 0 0 = (U2 c).ρ w 0 0 := fun c w => chi_eq (hU1 _) (hU2 _) hΦ (hπ c) w
  obtain ⟨J1, hN1, hJ1⟩ := sum_mat h1 π
  obtain ⟨J2, -, hJ2⟩ := sum_mat h2 (Equiv.refl _)
  have e1 : ∀ w, V1.ρ w = J1.val * diagonal (fun c => (U2 c).ρ w 0 0) * (J1⁻¹ : GL (Fin n) ℂ).val := by
    intro w
    have := hJ1 w
    simp only [hc] at this
    rw [← this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have e2 : ∀ w, V2.ρ w = J2.val * diagonal (fun c => (U2 c).ρ w 0 0) * (J2⁻¹ : GL (Fin n) ℂ).val := by
    intro w
    have := hJ2 w
    simp only [Equiv.refl_apply] at this
    rw [← this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  refine ⟨?_, J2 * J1⁻¹, fun w => ?_⟩
  · have : V1.N = V1.N * J1.val * (J1⁻¹ : GL (Fin n) ℂ).val := by
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [this, hN1, Matrix.zero_mul]
  · rw [e1, e2, Units.val_mul]
    simp only [Matrix.mul_assoc]
    rw [Units.inv_mul_cancel_left, Units.inv_mul_cancel_left]
