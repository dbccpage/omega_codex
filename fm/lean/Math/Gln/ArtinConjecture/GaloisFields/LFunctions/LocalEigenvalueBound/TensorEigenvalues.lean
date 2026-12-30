import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.BaseChangeRank
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.WeightsTensorDual
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocA
open ArtinGalois.Par Matrix
open LocalCorrespondence (lf WD)

section
variable {x : LocalCorrespondence.LF}

theorem isSum_iso {ι : Type} [Fintype ι] {d : ι → ℕ} {P : ∀ i, WD x (d i)} {s : ι → ℂ} {n : ℕ}
    {V U : WD x n} (hV : WD.IsSum P s V) (hI : V.Iso U) : WD.IsSum P s U := by
  obtain ⟨hn, j, hsp, hj⟩ := hV
  obtain ⟨X, hN, hρ⟩ := hI
  refine ⟨hn, fun i => X.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · have hr : ∀ i, LinearMap.range (X.val * j i).mulVecLin =
        (LinearMap.range (j i).mulVecLin).map X.val.mulVecLin := fun i => by
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    simp_rw [hr, ← Submodule.map_iSup, hsp, Submodule.map_top]
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(X⁻¹).val *ᵥ y, ?_⟩
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  · rw [← Matrix.mul_assoc, hN, Matrix.mul_assoc, (hj i).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hρ w, Matrix.mul_assoc, (hj i).2 w, Matrix.mul_smul, Matrix.mul_assoc]

theorem isSum_cast {ι : Type} [Fintype ι] {d : ι → ℕ} {P : ∀ i, WD x (d i)} {s : ι → ℂ} {n m : ℕ}
    (h : n = m) {V : WD x n} {U : WD x m} (hV : WD.IsSum P s V) (hI : (h ▸ V : WD x m).Iso U) :
    WD.IsSum P s U := by
  subst h
  exact isSum_iso hV hI

theorem eigenvalueBound_cast {Φ : x.W} {θ : ℝ} {n m : ℕ} (h : n = m) {V : WD x n} (hV : ArtinGaloisProofs.a12_ht.Gd Φ θ V) :
    ArtinGaloisProofs.a12_ht.Gd Φ θ (h ▸ V : WD x m) := by
  subst h
  exact hV

theorem norm_eigenvalue_tensor_invariants_le {n m l : ℕ} {V : WD x n} {V' : WD x m} {U : WD x l} (hU : V.IsTensorProductWD V' U) {Φ : x.W} {θ θ' : ℝ}
    (hV : ArtinGaloisProofs.a12_ht.Gd Φ θ V) (hV' : ArtinGaloisProofs.a12_ht.Gd Φ θ' V') {μ : ℂ} {y : Fin l → ℂ} (hy : y ∈ U.inertiaInvariantsKerMonodromy)
    (hy0 : y ≠ 0) (he : U.ρ Φ *ᵥ y = μ • y) : ‖μ‖ ≤ (x.q : ℝ) ^ (θ + θ') := by
  have hN : U.N *ᵥ y = 0 := by
    have := (Submodule.mem_inf.1 hy).2
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using this
  exact ArtinGaloisProofs.a12_ht.norm_frobenius_eigenvalue_ker_monodromy_le (ArtinGaloisProofs.a12_ht.gd_add_of_isTen hU hV hV') hy0 hN he

end
end ArtinGaloisProofs.entLocA
