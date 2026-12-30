import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.AdmissiblePointExistence

theorem isSum_iso {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, LocalCorrespondence.WD x (d i)} {s : ι → ℂ}
    {U U' : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum V s U) (hi : LocalCorrespondence.WD.Iso U' U) : LocalCorrespondence.WD.IsSum V s U' := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  obtain ⟨X, hN, hρ⟩ := hi
  have hN' : U'.N * (X⁻¹ : GL (Fin n) ℂ).val = (X⁻¹ : GL (Fin n) ℂ).val * U.N := by
    have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) hN
    simp only [← Matrix.mul_assoc] at this
    simpa [Matrix.mul_assoc] using this.symm
  have hρ' : ∀ w, U'.ρ w * (X⁻¹ : GL (Fin n) ℂ).val = (X⁻¹ : GL (Fin n) ℂ).val * U.ρ w := by
    intro w
    have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) (hρ w)
    simp only [← Matrix.mul_assoc] at this
    simpa [Matrix.mul_assoc] using this.symm
  refine ⟨hn, fun i => (X⁻¹ : GL (Fin n) ℂ).val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [eq_top_iff]
    intro y _
    have hy : (X : GL (Fin n) ℂ).val *ᵥ y ∈ ⨆ i, LinearMap.range (j i).mulVecLin := hsp ▸ Submodule.mem_top
    have hm := Submodule.mem_map_of_mem (f := (X⁻¹ : GL (Fin n) ℂ).val.mulVecLin) hy
    rw [Submodule.map_iSup] at hm
    have e : (X⁻¹ : GL (Fin n) ℂ).val.mulVecLin ((X : GL (Fin n) ℂ).val *ᵥ y) = y := by
      simp [Matrix.mulVec_mulVec]
    rw [e] at hm
    have hle : (⨆ i, Submodule.map (X⁻¹ : GL (Fin n) ℂ).val.mulVecLin (LinearMap.range (j i).mulVecLin)) ≤
        ⨆ i, LinearMap.range ((X⁻¹ : GL (Fin n) ℂ).val * j i).mulVecLin :=
      iSup_mono fun i => le_of_eq (by rw [Matrix.mulVecLin_mul, LinearMap.range_comp])
    exact hle hm
  · rw [← Matrix.mul_assoc, hN', Matrix.mul_assoc, (hj i).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hρ', Matrix.mul_assoc, ((hj i).2 w), Matrix.mul_smul, Matrix.mul_assoc]

theorem iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : LocalCorrespondence.WD.Iso V V := ⟨1, by simp, fun w => by simp⟩

theorem par_ex {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {F : Type} [Field F] [NumberField F]
    (S : RamanujanSelberg.RealIsobaricSum F) (hS : ArtinGalois.Pair.IsSum S) (w : RamanujanSelberg.Pl F) (r : ℕ) (hr : S.rank = r) :
    ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, ArtinGalois.Aut.IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ) := by
  choose σi hσi using fun i => ArtinGaloisProofs.LocalComponentExistence₂.loc_ex (S.f i) (hS.2 i) w
  obtain ⟨V0, hV0⟩ := ArtinGaloisProofs.LocalParameterResInd.sum_ex (n := r) (fun i => rr (LocalCorrespondence.lf w) _ (σi i)) hr.symm
  obtain ⟨σ, hσ⟩ := hL.2.2.surj (LocalCorrespondence.lf w) r V0
  refine ⟨σ, fun i => rr (LocalCorrespondence.lf w) _ (σi i), fun i => ⟨σi i, hσi i, iso_refl _⟩, ?_⟩
  have hs : (fun i => ((S.x i : ℝ) : ℂ)) = 0 := funext fun i => by simp [hS.1 i]
  rw [hs]
  exact isSum_iso hV0 hσ

end ArtinGaloisProofs.AdmissiblePointExistence
