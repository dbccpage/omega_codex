import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.CoefficientCases
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.F8_trace ArtinGalois.Fam.F8t_gen ArtinGaloisProofs.F8t_gen
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

theorem ArtinGalois.Fam.F8t_gen.n_join3_holds : ArtinGalois.Fam.F8t_gen.GenericTraceOfCharZeroExtension := by
  unfold ArtinGalois.Fam.F8t_gen.GenericTraceOfCharZeroExtension
  intro hBc hTr hLift hDesc
  unfold ArtinGalois.Fam.F8_trace.GenericTraceRational
  intro _ hUp _hO hS hF h80 B D c 𝔊 φ0 𝓕 Λ hΛ _hΛat m hβ U hU _hcl
  obtain ⟨H, C, rfl, hC0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, -, -, hdense, -, hnull, -⟩ := (hF B D c H C 𝓕.can hC0).2 φ0 𝓕
  obtain ⟨hdom, -, -, -, hext, -⟩ := h80 B D c C.loci φ0 𝓕
  obtain ⟨lS, -, hlS⟩ := (hS B D c).2.1
  have hlS' : ∀ s, IsLimS D c s (lS s) := fun s => (hlS s (lS s)).2 rfl
  have h62 := hUp.f62
  have hinj := toW_injective₂ 𝓕 hdense hext
  haveI : CharZero (PadicComplexUltrapower B.p) := (RingHom.charZero_iff (cstQ B.p).injective).1 inferInstance
  have hUnobx : ∀ χ x, 𝓕.Cl χ x → C.IsUnobstructed₂ (m + 1) ((cstQ B.p).comp (x.comp 𝓕.πT)) := by
    intro χ x hc
    have hg : C.Good (x.comp 𝓕.πT) := hc.1
    have h1 := (hBc B D c H C (Ql B.p) (PadicComplexUltrapower B.p) (cstQ B.p) (x.comp 𝓕.πT) D.β).1.2 hg.2.1
    rw [hβ] at h1
    exact h1
  have hτ0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → (𝓕.toW.comp 𝓕.πT) t = 0 := fun t ht => by
    rw [RingHom.comp_apply, πT_null 𝓕 hnull t ht, map_zero]
  by_cases hOO : IsDefinedOverCoefficientRing C.loci m U
  · exact case_O hBc hTr hLift hDesc C hC0 h62 𝓕 Λ hΛ m hβ U hU hnull hdom hext lS hlS' hinj hUnobx hτ0 hOO
  · exact case_W hBc hTr hLift hDesc C hC0 h62 𝓕 Λ hΛ m hβ U hU hnull hdom hext lS hlS' hinj hUnobx hτ0 hOO
