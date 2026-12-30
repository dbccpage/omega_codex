import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.Approximation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinGaloisProofs.nondeg
variable {K : Type} [Field K] [NumberField K]

theorem exists_e (x : RamanujanSelberg.Ad K) (hx : x ≠ 0) : ∃ e z : RamanujanSelberg.Ad K, z * x = e ∧ ∃ α : ℕ → K, (∀ k, α k ≠ 0) ∧
    Tendsto (fun k => (1 - e) * algebraMap K (RamanujanSelberg.Ad K) (α k)) atTop (𝓝 0) := by
  classical
  by_cases h : ∃ w, x.1 w ≠ 0
  · obtain ⟨w0, hw⟩ := h
    obtain ⟨α, h0, ht⟩ := case_inf w0
    refine ⟨mk (at0 w0 1) 0, mk (at0 w0 (x.1 w0)⁻¹) 0, ad_ext ?_ ?_, α, h0, ht⟩
    · funext w
      rw [fst_mul, mk_fst, mk_fst, inf_mul]
      by_cases hw' : w = w0
      · subst hw'; rw [singleInfinitePlace_self, singleInfinitePlace_self, inv_mul_cancel₀ hw]
      · rw [singleInfinitePlace_of_ne hw', singleInfinitePlace_of_ne hw', zero_mul]
    · rw [snd_mul, mk_snd, mk_snd, zero_mul]
  · simp only [not_exists, not_not] at h
    have hv : ∃ v, AutomorphicRepresentationsGL.ev v x.2 ≠ 0 := by
      by_contra h2
      simp only [not_exists, not_not] at h2
      exact hx (ad_ext (funext fun w => (h w).trans (inf_zero w).symm)
        (AutomorphicRepresentationsGL.ext_ev fun v => by rw [h2 v, snd_zero, map_zero]))
    obtain ⟨v, hv⟩ := hv
    obtain ⟨α, h0, ht⟩ := case_fin v
    refine ⟨mk 0 (AutomorphicRepresentationsGL.upd v 0 1), mk 0 (AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v x.2)⁻¹), ad_ext ?_ ?_, α, h0, ht⟩
    · rw [fst_mul, mk_fst, mk_fst, zero_mul]
    · rw [snd_mul, mk_snd, mk_snd]
      refine AutomorphicRepresentationsGL.ext_ev fun u => ?_
      rw [map_mul]
      by_cases hu : u = v
      · subst hu; rw [AutomorphicRepresentationsGL.ev_update_self, AutomorphicRepresentationsGL.ev_update_self, inv_mul_cancel₀ hv]
      · rw [AutomorphicRepresentationsGL.ev_update_ne hu, AutomorphicRepresentationsGL.ev_update_ne hu, map_zero, zero_mul]

end ArtinGaloisProofs.nondeg

theorem ArtinGalois.GlobalWhittakerIntegral.nonDeg_holds : ArtinGalois.GlobalWhittakerIntegral.NonDeg := by
  unfold ArtinGalois.GlobalWhittakerIntegral.NonDeg
  intro K _ _ Ψ hΨ hne x hx
  by_contra hx0
  apply hne
  obtain ⟨e, z, hz, α, h0, ht⟩ := ArtinGaloisProofs.nondeg.exists_e x hx0
  refine DFunLike.ext _ _ fun a => ?_
  rw [AddChar.one_apply]
  refine ArtinGaloisProofs.nondeg.crit Ψ hΨ.1 hΨ.2 e (fun c => ?_) α h0 ht a
  rw [← hz, show z * x * c = (z * c) * x by ring]
  exact hx _
