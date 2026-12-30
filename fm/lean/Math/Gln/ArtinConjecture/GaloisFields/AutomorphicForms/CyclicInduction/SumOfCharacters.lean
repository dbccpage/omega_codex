import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
set_option autoImplicit false
open Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InductionLocalCompatibility
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem deg_mul' (a b : x.W) : deg (a * b) = deg a + deg b := by
  simp [deg]

theorem nrm_zero' (w : x.W) : nrm 0 w = 1 := by
  simp [nrm]

theorem rho_one {U : WD x 1} (hU : U.Unr) {a : x.W} (ha : deg a = 0) : U.ρ a = 1 := by
  have h := hU.2
  have hmem : ∀ c : Fin 1 → ℂ, c ∈ U.inv := fun c => by rw [h]; trivial
  have hk : ∀ c : Fin 1 → ℂ, (U.ρ a - 1) *ᵥ c = 0 := fun c => by
    have := hmem c
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    exact this a ha
  have : U.ρ a - 1 = 0 := by
    ext i k
    have := congrFun (hk (Pi.single k 1)) i
    simpa [Matrix.mulVec_single] using this
  exact sub_eq_zero.1 this

theorem sum_mat {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) :
    ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ, V.N * P.val = P.val * diagonal (fun i => (U i).N 0 0) ∧
      ∀ w, V.ρ w * P.val = P.val * diagonal (fun i => (U i).ρ w 0 0) := by
  obtain ⟨-, j, hsp, hj⟩ := h
  let Pm : Matrix (Fin n) (Fin n) ℂ := fun a i => j i a 0
  have hcol : ∀ i (c : Fin 1 → ℂ), j i *ᵥ c = Pm *ᵥ Pi.single i (c 0) := fun i c => by
    ext a
    simp only [Matrix.mulVec, dotProduct, Pm, Fin.sum_univ_one]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hsurj : Function.Surjective Pm.mulVec := by
    intro y
    have hy : y ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := trivial
    rw [← hsp] at hy
    have hle : (⨆ i, LinearMap.range (j i).mulVecLin) ≤ LinearMap.range Pm.mulVecLin := by
      refine iSup_le fun i => ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨Pi.single i (c 0), by simp only [Matrix.mulVecLin_apply]; exact (hcol i c).symm⟩
    obtain ⟨z, hz⟩ := hle hy
    exact ⟨z, by simpa using hz⟩
  have hu : IsUnit Pm := Matrix.mulVec_surjective_iff_isUnit.1 hsurj
  refine ⟨hu.unit, ?_, fun w => ?_⟩
  · ext a i
    rw [IsUnit.unit_spec, Matrix.mul_diagonal, Matrix.mul_apply]
    have := congrFun (congrFun (hj i).1 a) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one] at this
    exact this
  · ext a i
    rw [IsUnit.unit_spec, Matrix.mul_diagonal, Matrix.mul_apply]
    have := congrFun (congrFun ((hj i).2 w) a) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Pi.zero_apply, nrm_zero', one_smul] at this
    exact this

theorem unr_of_sum {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (hU : ∀ i, (U i).Unr) : V.Unr := by
  obtain ⟨P, hN, hρ⟩ := sum_mat h
  have hN0 : V.N = 0 := by
    have : V.N * P.val = 0 := by rw [hN]; simp [(hU _).1]
    simpa using congrArg (· * P⁻¹.val) this
  refine ⟨hN0, ?_⟩
  rw [eq_top_iff]
  intro c _
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  intro a ha
  have h1 : V.ρ a * P.val = P.val := by
    rw [hρ a]; simp [rho_one (hU _) ha]
  have h2 : V.ρ a = 1 := by
    have := congrArg (· * P⁻¹.val) h1
    simpa [mul_assoc] using this
  simp [h2]

theorem charpoly_sum {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (w : x.W) :
    (V.ρ w).charpoly = ∏ i, (X - C ((U i).ρ w 0 0)) := by
  obtain ⟨P, -, hρ⟩ := sum_mat h
  have e : V.ρ w = P.val * diagonal (fun i => (U i).ρ w 0 0) * P⁻¹.val := by
    rw [← hρ w, mul_assoc]; simp
  rw [e, show P⁻¹.val = P.val⁻¹ from (Matrix.coe_units_inv P), Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]

theorem val_indep {U : WD x 1} (hU : U.Unr) {Φ Φ' : x.W} (h : deg Φ = deg Φ') : U.ρ Φ = U.ρ Φ' := by
  have hd : deg (Φ⁻¹ * Φ') = 0 := by
    have h2 : deg Φ⁻¹ + deg Φ = 0 := by rw [← deg_mul']; simp [deg]
    rw [deg_mul', ← h]; exact h2
  have := rho_one hU hd
  rw [map_mul] at this
  calc U.ρ Φ = U.ρ Φ * (U.ρ Φ⁻¹ * U.ρ Φ') := by rw [this, mul_one]
    _ = U.ρ Φ' := by rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

end ArtinGaloisProofs.InductionLocalCompatibility
