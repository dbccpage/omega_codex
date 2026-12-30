import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.CofinitePlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.BlockValuations
open ArtinGalois.Fam ArtinGalois.Fam.InertHeckePolyShape ArtinGaloisProofs.BlockValuations
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem n_join_holds : N_join := by
  unfold N_join
  intro h1 h2 h3 _ hIns hWt B D A c hH hO hS h10 hV
  obtain ⟨η, τ0, hη, hsh⟩ := h1 hIns hWt B D A c hH hO hS h10 hV
  have hA1 : A.Ari η := by
    have h := (hη 1).1
    have e : η ^ 1 = η := MonoidHom.ext fun x => by rw [MonoidHom.pow_apply, pow_one]
    rwa [e] at h
  obtain ⟨E, hfd, hE⟩ := h2 hIns hWt B D A c hH hO hS h10 hV η hA1
  filter_upwards [h3 hIns hWt B D A c hH hO hS h10 hV η τ0 E hA1 hsh hfd hE, cof_p (K := D.K) B.p] with w hw hwp
  intro P f hP hf hω bl i hd
  obtain ⟨v, hv, hodd, hne⟩ := hw P f hP hf hω bl i hd
  have hPm : P.IsMaximal := hP.1
  have hpP : (B.p : Zb) ∉ P := by
    intro h
    apply hwp
    rw [← hP.2]
    show algebraMap (𝓞 D.K) Zb (B.p : 𝓞 D.K) ∈ P
    simpa using h
  have hsq : ∀ k, (A.ψ ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k))).val 0 0 ∈ E ∧
      (η (A.xi ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k))) : Ql B.p) ∈ E := fun k =>
    hE.2 P f (-2) (bl.x k) hPm hpP hf (mem_sq A bl k)
  have hz := hE.2 P f (-1) bl.z hPm hpP hf (by simpa using bl.hz)
  simp only [zpow_neg, zpow_one] at hz
  refine ⟨η, E, v, fun n => ⟨(hη n).1, (hη n).2, ?_⟩, hv, fun k => ?_, hz.1, hz.2, ?_, fun k hk => ?_⟩
  · intro P' f' hP' hp' hf'
    rw [psiEta00]
    obtain ⟨a1, a2⟩ := hE.1 P' f' hP' hp' hf'
    rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    exact mul_mem a1 (pow_mem a2 n)
  · rw [psp_eq, etp_eq_character_conj_zpow]; exact hsq k
  · rw [etp_eq_character_conj_zpow]; exact hodd
  · rw [etp_eq_character_conj_zpow, etp_eq_character_conj_zpow]; exact hne k hk

end ArtinGalois.Fam.BlockValuations
