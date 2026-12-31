import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.DualOfSum
set_option autoImplicit false
open Module Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

section sp
variable {x : LocalCorrespondence.LF} {m n k : ℕ} {W : WD x m} {U : WD x n} {j : Matrix (Fin n) (Fin m) ℂ}

def cf (x : LocalCorrespondence.LF) (k l : ℕ) (w : x.W) : ℂ := LocalCorrespondence.LF.nrm 1 w ^ l * LocalCorrespondence.LF.nrm (-k / 2) w

theorem rho_comb (hρ : ∀ w, U.ρ w * j = LocalCorrespondence.LF.nrm (-k / 2) w • (j * W.ρ w)) (w : x.W) (a : Fin (k + 1) → Fin m → ℂ) :
    U.ρ w *ᵥ ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k a = ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k (fun l => cf x k l w • (W.ρ w *ᵥ a l)) := by
  rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb_apply, ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb_apply, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_mulVec, WeilDeligneDictionary.WeilDeligneSpecial.B_rel w (hρ w) l, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
  rfl

def shiftL (a : Fin (k + 1) → Fin m → ℂ) : Fin (k + 1) → Fin m → ℂ := Fin.cons 0 fun l : Fin k => a l.castSucc

theorem N_comb (htop : U.N ^ (k + 1) * j = 0) (a : Fin (k + 1) → Fin m → ℂ) :
    U.N *ᵥ ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k a = ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k (shiftL a) := by
  rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb_apply, ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb_apply, Matrix.mulVec_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [shiftL, Fin.cons_zero, Matrix.mulVec_zero, zero_add, Fin.cons_succ, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, ← pow_succ', Fin.val_last, htop, Matrix.zero_mulVec, add_zero, Fin.coe_castSucc, Fin.val_succ]

theorem exists_top_layer_of_monodromy_mulVec_eq_zero (hb : Function.Bijective (ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k)) (htop : U.N ^ (k + 1) * j = 0) {y : Fin n → ℂ}
    (hy : U.N *ᵥ y = 0) : ∃ b, y = (U.N ^ k * j) *ᵥ b := by
  obtain ⟨c, rfl⟩ := hb.2 y
  rw [N_comb htop] at hy
  have hc0 : ∀ l : Fin k, c l.castSucc = 0 := fun l => by
    have := congr_fun (hb.1 (hy.trans (map_zero _).symm)) l.succ
    simpa [shiftL] using this
  refine ⟨c (Fin.last k), ?_⟩
  rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun l _ => by rw [hc0 l, Matrix.mulVec_zero]),
    zero_add, Fin.val_last]

def bottomFunctional (hb : Function.Bijective (ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k)) : Matrix (Fin m) (Fin n) ℂ :=
  LinearMap.toMatrix' ((LinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + 1) => Fin m → ℂ) 0) ∘ₗ
    (LinearEquiv.ofBijective _ hb).symm.toLinearMap)

theorem bottomFunctional_mulVec_comb (hb : Function.Bijective (ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k)) (a : Fin (k + 1) → Fin m → ℂ) :
    bottomFunctional hb *ᵥ ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k a = a 0 := by
  simp only [bottomFunctional, LinearMap.toMatrix'_mulVec, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [show ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k a = LinearEquiv.ofBijective _ hb a from rfl, LinearEquiv.symm_apply_apply]
  rfl

theorem bottomFunctional_mul_eq_one (hb : Function.Bijective (ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k)) : bottomFunctional hb * j = 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun b => ?_
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  have e : j *ᵥ b = ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k (Pi.single 0 b) := by
    rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb_apply, Finset.sum_eq_single 0 (fun l _ hl => by simp [hl]) (by simp)]
    simp
  rw [e, bottomFunctional_mulVec_comb]
  simp

theorem bottomFunctional_mul_monodromy (hb : Function.Bijective (ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k)) (htop : U.N ^ (k + 1) * j = 0) :
    bottomFunctional hb * U.N = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun y => ?_
  obtain ⟨c, rfl⟩ := hb.2 y
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, N_comb htop, bottomFunctional_mulVec_comb, map_zero, LinearMap.zero_apply]
  simp [shiftL]

end sp
end ArtinGaloisProofs.a12_b41
