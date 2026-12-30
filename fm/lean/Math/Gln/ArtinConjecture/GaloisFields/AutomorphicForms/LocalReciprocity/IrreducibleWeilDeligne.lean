import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Statements.LocalGlobalCompatibility.LocalReciprocity
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.SatakeLocalReciprocity
open LocalCorrespondence (lf)

section wd
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  have : x.q ≠ 0 := by
    unfold LocalCorrespondence.LF.q
    simpa [Ideal.absNorm_eq_zero_iff] using x.v.ne_bot
  exact_mod_cast this

theorem nrm_ne (s : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm s w ≠ 0 := by
  unfold LocalCorrespondence.LF.nrm
  rw [Complex.cpow_def_of_ne_zero (q_ne x)]
  exact Complex.exp_ne_zero _

theorem irr_N {V : LocalCorrespondence.WD x m} (h : V.Irr) : V.N = 0 := by
  have hS : ∀ w, ∀ a ∈ LinearMap.ker V.N.mulVecLin, V.ρ w *ᵥ a ∈ LinearMap.ker V.N.mulVecLin := by
    intro w a ha
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
    have e : (V.ρ w * V.N) *ᵥ a = (LocalCorrespondence.LF.nrm 1 w • (V.N * V.ρ w)) *ᵥ a := by rw [V.rel w]
    rw [← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec] at e
    exact (smul_eq_zero.1 e.symm).resolve_left (nrm_ne 1 w)
  rcases h.2 _ hS with h0 | h1
  · exfalso
    have hne : Nonempty (Fin m) := ⟨⟨0, h.1⟩⟩
    obtain ⟨k, hk⟩ := V.nil
    have hd : V.N.det = 0 := by
      have : V.N.det ^ k = 0 := by have := hne; rw [← Matrix.det_pow, hk, Matrix.det_zero]
      exact pow_eq_zero_iff'.1 this |>.1
    obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    have : a ∈ LinearMap.ker V.N.mulVecLin := by simpa using ha
    rw [h0] at this
    exact ha0 this
  · ext i j
    have h2 : V.N *ᵥ Pi.single j 1 = 0 := by
      have : (Pi.single j (1 : ℂ) : Fin m → ℂ) ∈ LinearMap.ker V.N.mulVecLin := by
        rw [h1]; trivial
      simpa using this
    have := congrFun h2 i
    simpa [Matrix.mulVec_single_one] using this

theorem iso_refl (V : LocalCorrespondence.WD x m) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem iso_symm {V U : LocalCorrespondence.WD x m} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · calc V.N * (X⁻¹ : GL (Fin m) ℂ).val = (X⁻¹ : GL (Fin m) ℂ).val * (X.val * V.N) * (X⁻¹ : GL (Fin m) ℂ).val := by
          rw [← mul_assoc (X⁻¹ : GL (Fin m) ℂ).val, Units.inv_mul, one_mul]
      _ = (X⁻¹ : GL (Fin m) ℂ).val * (U.N * X.val) * (X⁻¹ : GL (Fin m) ℂ).val := by rw [hN]
      _ = (X⁻¹ : GL (Fin m) ℂ).val * U.N := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  · calc V.ρ w * (X⁻¹ : GL (Fin m) ℂ).val = (X⁻¹ : GL (Fin m) ℂ).val * (X.val * V.ρ w) * (X⁻¹ : GL (Fin m) ℂ).val := by
          rw [← mul_assoc (X⁻¹ : GL (Fin m) ℂ).val, Units.inv_mul, one_mul]
      _ = (X⁻¹ : GL (Fin m) ℂ).val * (U.ρ w * X.val) * (X⁻¹ : GL (Fin m) ℂ).val := by rw [hρ w]
      _ = (X⁻¹ : GL (Fin m) ℂ).val * U.ρ w := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]

theorem irr_of_iso {V U : LocalCorrespondence.WD x m} (h : V.Iso U) (hU : U.Irr) : V.Irr := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨hU.1, fun S hS => ?_⟩
  have hinj : Function.Injective X.val.mulVecLin := fun a b e => by
    have := congrArg (fun c => (X⁻¹ : GL (Fin m) ℂ).val *ᵥ c) e
    simpa [Matrix.mulVec_mulVec] using this
  have hS' : ∀ w, ∀ a ∈ S.map X.val.mulVecLin, U.ρ w *ᵥ a ∈ S.map X.val.mulVecLin := by
    rintro w _ ⟨b, hb, rfl⟩
    refine ⟨V.ρ w *ᵥ b, hS w b hb, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hρ w]
  rcases hU.2 _ hS' with h0 | h1
  · left
    rw [← Submodule.comap_map_eq_of_injective hinj S, h0, Submodule.comap_bot, LinearMap.ker_eq_bot.2 hinj]
  · right
    rw [← Submodule.comap_map_eq_of_injective hinj S, h1, Submodule.comap_top]

theorem unr_of_iso {V U : LocalCorrespondence.WD x m} (h : V.Iso U) (hU : U.Unr) : V.Unr := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨?_, ?_⟩
  · rw [hU.1, zero_mul] at hN
    have := congrArg (fun M => (X⁻¹ : GL (Fin m) ℂ).val * M) hN
    simpa [← mul_assoc] using this.symm
  · refine eq_top_iff.2 fun a _ => ?_
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
    intro w hw
    have hXa : X.val *ᵥ a ∈ U.inv := by rw [hU.2]; trivial
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at hXa
    have hUa : (U.ρ w - 1) *ᵥ (X.val *ᵥ a) = 0 := hXa w hw
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, Matrix.mulVec_mulVec, hρ w,
      ← Matrix.mulVec_mulVec] at hUa
    have e2 := congrArg (fun c => (X⁻¹ : GL (Fin m) ℂ).val *ᵥ c) hUa
    simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, ← mul_assoc, one_mul] at e2
    show (V.ρ w - 1) *ᵥ a = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact e2
end wd

theorem localReciprocity_of_satake (hU : ArtinGalois.TopN.LocUnique) (hS : ArtinGalois.TopN.SatRec) (hSp : ArtinGalois.AutomorphyLiftingGlobalData.SphericalVectorCuspForm) (hC : WeilDeligneDictionary.Checks) :
    ArtinGalois.AutomorphyLiftingGlobalData.RecLoc := by
  intro F _ _ n φ v hn hφ hsph
  refine ⟨fun h => ⟨hsph, fun a ε r hL σ hσ => ?_⟩, fun a ε r hL V hV => ⟨fun hVu => ?_, ?_⟩⟩
  · rcases h with ⟨-, ψ, hψ, hψ0, b, hb⟩ | ⟨σ0, h0, hsc⟩
    · obtain ⟨χ, hχc, hχ, hχv⟩ := hSp F n φ v b hn hφ hsph ⟨ψ, hψ, hψ0, hb⟩
      have hl := loc_of hsph hχc hχ hσ
      exact ((hS F n χ v b hχc (sph_of hsph hχ) hχv a ε r hL (r _ n σ) ⟨σ, hl, iso_refl _⟩).1).1
    · have hi : (r _ n σ0).Iso (r _ n σ) := (hL.2.2.inj _ n σ0 σ).1 (hU F n φ v σ0 σ h0 hσ)
      exact irr_N (irr_of_iso (iso_symm hi) ((hL.2.2.sc _ n σ0 hn).1 hsc))
  · obtain ⟨σ, hσ, hi⟩ := hV
    have hu : (r _ n σ).Unr := unr_of_iso hi hVu
    obtain ⟨a', hc, y0, hy0, hK, hH⟩ := ((hC a ε r hL).1 _ n σ).2.1 hu
    obtain ⟨-, T, hT0, hTe, hTc⟩ := hσ
    have hTy : T y0 ≠ 0 := fun e => hy0 (loc_inj hT0 hTe (e.trans (map_zero T).symm))
    exact ⟨hsph, T y0, Submodule.subset_span ⟨hsph, (hTc y0 hTy).1, (hTc y0 hTy).2⟩, hTy, a',
      sat_T hTe hc hK hH⟩
  · obtain ⟨σ, hσ, hi⟩ := hV
    constructor
    · intro hVi
      exact ⟨σ, hσ, (hL.2.2.sc _ n σ hn).2 (irr_of_iso hi hVi)⟩
    · rintro ⟨σ0, h0, hsc⟩
      have hi0 : (r _ n σ0).Iso (r _ n σ) := (hL.2.2.inj _ n σ0 σ).1 (hU F n φ v σ0 σ h0 hσ)
      exact irr_of_iso (iso_symm hi) (irr_of_iso (iso_symm hi0) ((hL.2.2.sc _ n σ0 hn).1 hsc))

end ArtinGaloisProofs.SatakeLocalReciprocity
