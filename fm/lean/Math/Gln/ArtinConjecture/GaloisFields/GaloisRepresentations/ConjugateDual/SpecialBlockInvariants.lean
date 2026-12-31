import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.SpecialBlockLayers
set_option autoImplicit false
open Module Polynomial Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

section sp
variable {x : LocalCorrespondence.LF} {m n k : ℕ} {W : WD x m} {U : WD x n} {j : Matrix (Fin n) (Fin m) ℂ}

theorem cf_eq_one_of_deg_eq_zero {w : x.W} (hw : LocalCorrespondence.LF.deg w = 0) (l : ℕ) : cf x k l w = 1 := by
  simp [cf, nrm_deg0 _ hw]

theorem rho_eq_one_of {p : ℕ} {V : WD x p} {w : x.W} (h : ∀ y, V.ρ w *ᵥ y = y) : V.ρ w = 1 := by
  apply Matrix.toLin'.injective
  exact LinearMap.ext fun y => by simpa using h y

theorem rho_mulVec_comb (hρ : ∀ w, U.ρ w * j = LocalCorrespondence.LF.nrm (-k / 2) w • (j * W.ρ w)) {w : x.W} (hw : LocalCorrespondence.LF.deg w = 0)
    (a : Fin (k + 1) → Fin m → ℂ) :
    U.ρ w *ᵥ ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k a = ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k (fun l => W.ρ w *ᵥ a l) := by
  rw [rho_comb hρ]
  congr 1
  funext l
  rw [cf_eq_one_of_deg_eq_zero hw, one_smul]

theorem vecMul_Npow (htop : U.N ^ (k + 1) * j = 0) {y : Fin n → ℂ} (hy : (U.N)ᵀ *ᵥ y = 0) {p : ℕ} (hp : 1 ≤ p) :
    y ᵥ* (U.N ^ p) = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [← Matrix.mulVec_transpose, Matrix.transpose_pow, pow_succ, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]

theorem bottomFunctional_transpose_mulVec_of_ker_monodromy (hb : Function.Bijective (ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k)) (htop : U.N ^ (k + 1) * j = 0)
    {y : Fin n → ℂ} (hy : (U.N)ᵀ *ᵥ y = 0) : (bottomFunctional hb)ᵀ *ᵥ (jᵀ *ᵥ y) = y := by
  refine sub_eq_zero.1 (dotProduct_eq_zero _ fun z => ?_)
  obtain ⟨a, rfl⟩ := hb.2 z
  rw [sub_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, bottomFunctional_mulVec_comb, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb_apply, dotProduct_sum, Fin.sum_univ_succ]
  have h0 : ∀ l : Fin k, y ⬝ᵥ ((U.N ^ (l.succ : ℕ) * j) *ᵥ a l.succ) = 0 := fun l => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, vecMul_Npow htop hy (by simp), Matrix.zero_vecMul,
      zero_dotProduct]
  rw [Finset.sum_eq_zero fun l _ => h0 l]
  simp

end sp
end ArtinGaloisProofs.a12_b41
