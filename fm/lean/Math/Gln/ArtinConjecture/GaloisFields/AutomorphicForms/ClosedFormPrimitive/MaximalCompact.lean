import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormPrimitive.Coordinates
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem conjugateEmbedding_conjugateEmbedding {B : Base} (D : Datum B) (ι : D.K →+* ℂ) : cj D (cj D ι) = ι :=
  RingHom.ext fun x => by simp [cj]

theorem th_unit {N : ℕ} (U : GL (Fin N) ℂ) (hU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * U = 1) :
    inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) U) = U := by
  have hi : ((U⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    calc ((U⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
        = ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * U) * ((U⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by rw [hU, Matrix.one_mul]
      _ = (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U * ((U⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) := Matrix.mul_assoc _ _ _
      _ = (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  apply Units.ext
  show (((Matrix.GeneralLinearGroup.map (starRingEnd ℂ) U)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᵀ = U
  rw [← map_inv]
  ext a b
  simp [Matrix.GeneralLinearGroup.map, hi, Matrix.conjTranspose_apply]

end ArtinGaloisProofs.ClosedFormPrimitive₂

namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem mem_chartSymmetricPair_K_iff [LinearOrder (xPT D j)] {k : xPT D j → GL (Fin D.N) ℂ} :
    k ∈ (chartSymmetricPair D j).K ↔ ∀ a, ((k a : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)ᴴ * (k a : Matrix (Fin D.N) (Fin D.N) ℂ) = 1 := by
  rw [UnitaryBaseChange.Sym.pi_mem_K]; exact forall_congr' fun a => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact

theorem xPT.phi (a : xPT D j) : Phi D j a.e := @Subtype.property _ _ a
def xPT.mk (ι : D.K →+* ℂ) (h : Phi D j ι) : xPT D j := (⟨ι, h⟩ : EmbeddingsInPhi D j)
theorem xPT.mk_e (ι : D.K →+* ℂ) (h : Phi D j ι) : (xPT.mk D j ι h).e = ι := rfl

def kap (k : xPT D j → GL (Fin D.N) ℂ) : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι =>
  if h : Phi D j ι then k (xPT.mk D j ι h)
  else if h' : Phi D j (cj D ι) then k (xPT.mk D j (cj D ι) h') else 1

theorem kap_e (k : xPT D j → GL (Fin D.N) ℂ) (a : xPT D j) : kap D j k a.e = k a := by
  unfold kap; rw [dif_pos (xPT.phi D j a)]; rfl

theorem kap_inv (k : xPT D j → GL (Fin D.N) ℂ) : kap D j k⁻¹ = (kap D j k)⁻¹ := by
  funext ι; simp only [Pi.inv_apply, kap]; split_ifs <;> simp

theorem kappa_conjugateEmbedding (hC : ChartP) (k : xPT D j → GL (Fin D.N) ℂ) (ι : D.K →+* ℂ) : kap D j k (cj D ι) = kap D j k ι := by
  by_cases h : Phi D j ι
  · have h1 : ¬ Phi D j (cj D ι) := ((hC D j).1 ι).1 h
    have h2 : Phi D j (cj D (cj D ι)) := by rw [conjugateEmbedding_conjugateEmbedding]; exact h
    unfold kap; rw [dif_neg h1, dif_pos h2, dif_pos h]
    exact congrArg k (show (⟨cj D (cj D ι), h2⟩ : EmbeddingsInPhi D j) = (⟨ι, h⟩ : EmbeddingsInPhi D j) from Subtype.ext (conjugateEmbedding_conjugateEmbedding D ι))
  · have h1 : Phi D j (cj D ι) := by
      have := ((hC D j).1 (cj D ι)).2; rw [conjugateEmbedding_conjugateEmbedding] at this; exact this h
    unfold kap; rw [dif_pos h1, dif_neg h, dif_pos h1]

theorem kap_unit [LinearOrder (xPT D j)] {k : xPT D j → GL (Fin D.N) ℂ} (hk : k ∈ (chartSymmetricPair D j).K) (ι : D.K →+* ℂ) :
    ((kap D j k ι : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)ᴴ * (kap D j k ι : Matrix (Fin D.N) (Fin D.N) ℂ) = 1 := by
  unfold kap; split_ifs
  · exact (mem_chartSymmetricPair_K_iff D j).1 hk _
  · exact (mem_chartSymmetricPair_K_iff D j).1 hk _
  · simp

theorem kap_inUnitaryCompactSubgroup [LinearOrder (xPT D j)] (hC : ChartP) {k : xPT D j → GL (Fin D.N) ℂ} (hk : k ∈ (chartSymmetricPair D j).K) :
    InUnitaryCompactSubgroup D (kap D j k) := fun ι => ⟨kappa_conjugateEmbedding D j hC k ι, by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]; exact kap_unit D j hk ι⟩

theorem kap_IsInfK [LinearOrder (xPT D j)] (hC : ChartP) {k : xPT D j → GL (Fin D.N) ℂ} (hk : k ∈ (chartSymmetricPair D j).K) :
    IsInfK D j (kap D j k) (sec D j hC 1 k) := by
  refine ⟨(finP_eq_one_iff D).1 (sec_fin D j hC 1 k), fun ι => ?_⟩
  by_cases h : Phi D j ι
  · have := congrFun (sec_inf D j hC 1 k) (xPT.mk D j ι h)
    rw [inf_apply, xPT.mk_e] at this
    rw [this, ← kap_e D j k (xPT.mk D j ι h), xPT.mk_e]
  · have h1 : Phi D j (cj D ι) := by
      have := ((hC D j).1 (cj D ι)).2; rw [conjugateEmbedding_conjugateEmbedding] at this; exact this h
    have e2 := (hC D j).2.1 (sec D j hC 1 k) (cj D ι) h1
    rw [conjugateEmbedding_conjugateEmbedding] at e2
    rw [e2, ← kappa_conjugateEmbedding D j hC k ι]
    have := congrFun (sec_inf D j hC 1 k) (xPT.mk D j (cj D ι) h1)
    rw [inf_apply, xPT.mk_e] at this
    rw [this, ← kap_e D j k (xPT.mk D j (cj D ι) h1), xPT.mk_e]
    exact th_unit _ (kap_unit D j hk (cj D ι))
end ArtinGaloisProofs.ClosedFormPrimitive₂
