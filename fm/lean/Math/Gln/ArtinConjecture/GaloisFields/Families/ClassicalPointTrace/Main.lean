import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.ScalarLimit
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.F8t_cl ArtinGalois.Fam.F8_trace
set_option maxHeartbeats 800000

theorem ArtinGalois.Fam.F8t_cl.n_join2_holds : ArtinGalois.Fam.F8t_cl.ClassicalTraceOfFieldExtension := by
  unfold ArtinGalois.Fam.F8t_cl.ClassicalTraceOfFieldExtension ArtinGalois.Fam.F8t_cl.N_join
  intro hBc hH hCh hL hM
  unfold ArtinGalois.Fam.F8_trace.PCl
  intro inst hUp hO hSa hFk h80 B D c 𝔊 φ0 𝓕 Λ hΛ hLA m hβ U hU χ x X hCl hExt
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  have hkey := fun Fs z hAp hz =>
    ArtinGaloisProofs.F8t_cl.key hUp hO hSa hH hCh hL hM hBc C h0 𝓕 Λ hLA m hβ U hU χ x X hCl hExt Fs z hAp hz
  refine ⟨?_, hkey⟩
  classical
  have hF21 := ((hFk B D c H C 𝓕.can h0).2 φ0 𝓕).1
  obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hF21
  obtain ⟨Fs, hApx⟩ := (hc χ (x.comp (algebraMap 𝓕.A 𝓕.TT)) ⟨hCl.1, hCl.2.1, hCl.2.2⟩).1
  have hAp : 𝓕.Appr χ x Fs := ⟨hCl, hApx.1, hApx.2.mono fun n hn => hn.2⟩
  obtain ⟨f, hfe, -⟩ := hApx.1
  have hfin := (hCh hO hSa B D c χ).2.2.2 hCl.2.1
  have hz : ∀ᶠ n in NatHyperfilter₂, ∃ zz, ActsBy C.loci m n (U n) χ (Fs n) zz := by
    filter_upwards [hU, hfe, hfin] with n h1 h2 h3
    exact h1.2 χ (Fs n) h2.1 h3.1 h3.2
  let z : ℕ → ℂ_[B.p] := fun n => if h : ∃ zz, ActsBy C.loci m n (U n) χ (Fs n) zz then h.choose else 0
  have hz' : ∀ᶠ n in NatHyperfilter₂, ActsBy C.loci m n (U n) χ (Fs n) (z n) := by
    filter_upwards [hz] with n hn
    have e1 : z n = hn.choose := dif_pos hn
    rw [e1]
    exact hn.choose_spec
  obtain ⟨w, -, hw⟩ := hkey Fs z hAp hz'
  exact ⟨w, hw⟩
