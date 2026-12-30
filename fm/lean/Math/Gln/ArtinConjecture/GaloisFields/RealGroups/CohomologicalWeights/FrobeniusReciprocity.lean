import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.FiniteVectors
import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.WithoutMultiplicityOne
set_option autoImplicit false
open NumberField
open scoped Classical

theorem ArtinGalois.HarmonicFormComparison.piFrobOf3_holds : ArtinGalois.HarmonicFormComparison.PiFrobOf3 := by
  unfold ArtinGalois.HarmonicFormComparison.PiFrobOf3 ArtinGalois.HarmonicFormComparison.PiFrob
  intro hMod hPar hInf hP2 B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hLev hSph hReg hSat hGE ν hTop
  obtain ⟨e, Pi, hE, hU, hRel⟩ := hMod D f hn hSph hReg
  have hpar := hPar hP2 D j wt σ ρi hwt hext U Uw S f A hn hLev hSph hReg hSat hGE ν hTop e Pi hE hU hRel
  have hw : ∀ w : AutomorphicRepresentationsGL.CP D.K, ∃ u : Fin D.N → ℂ,
      Pi.parC w = Finset.univ.val.map (fun a => (ArtinGaloisProofs.ConjugateTorusFrobenius.tg D j ν w a, u a)) ∧ ∀ a, (u a).re = 0 := by
    intro w
    obtain ⟨kk, uu, h1, h2, h3⟩ := hpar w
    exact ArtinGaloisProofs.ConjugateTorusFrobenius.reparam _ kk _ uu h1 h3 h2
  choose u hu using hw
  obtain ⟨Y, i1, i2, E0, hE0⟩ :=
    hInf D.K D.N Pi (ArtinGaloisProofs.ConjugateTorusFrobenius.tg D j ν) u hU (fun w => (hu w).1) (fun w a => (hu w).2 a)
  have prep : ∀ M, ArtinGalois.HarmonicFormComparison.IsKFiniteLevelSubspace D j U (hn ▸ f.φ) M →
      FiniteDimensional ℂ (M.map (LinearMap.funLeft ℂ ℂ e.symm)) ∧
      (∀ G ∈ M.map (LinearMap.funLeft ℂ ℂ e.symm), G ∈ Pi.fin) ∧
      (∀ t : AutomorphicRepresentationsGL.CP D.K → GL (Fin D.N) ℂ, (∀ w, t w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin D.N)) →
        ∀ G ∈ M.map (LinearMap.funLeft ℂ ℂ e.symm), SymplecticTransfer.rt (ArtinGalois.HarmonicFormComparison.tC t) G ∈ M.map (LinearMap.funLeft ℂ ℂ e.symm)) := by
    intro M hM
    refine ⟨?_, ?_, ?_⟩
    · have := hM.2.1; infer_instance
    · rintro _ ⟨F', hF', rfl⟩
      exact ArtinGaloisProofs.ConjugateTorusFrobenius.mem_fin D j e hE U Uw S hLev _ Pi hRel M hM F' hF'
    · rintro t ht _ ⟨F', hF', rfl⟩
      exact ArtinGaloisProofs.ConjugateTorusFrobenius.stable D j e hE U _ M hM t ht F' hF'
  refine ⟨Y, i1, i2, E0 ∘ₗ LinearMap.funLeft ℂ ℂ e.symm, ?_, ?_⟩
  · intro M hM F hF k h hk hh
    obtain ⟨hfd, hfin, hst⟩ := prep M hM
    have ht : ∀ w, ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus ((e h).1.2 w) := fun w =>
      ⟨ArtinGaloisProofs.ConjugateTorusFrobenius.mem_KU_of_isU (ArtinGaloisProofs.ConjugateTorusFrobenius.tor_of D j e hE k h hk hh w).1,
        (ArtinGaloisProofs.ConjugateTorusFrobenius.tor_of D j e hE k h hk hh w).2⟩
    have key := (hE0 _ hfd hfin hst).1 (fun g => F (e.symm g)) ⟨F, hF, rfl⟩ (fun w => (e h).1.2 w) ht
    have heh := ArtinGaloisProofs.ConjugateTorusFrobenius.map_eq_tC_of_finite_part_eq_one D e hE h (fun a b => hh.1 a b)
    rw [← heh, ArtinGaloisProofs.ConjugateTorusFrobenius.rt_comp_symm_eq_mul_right, ArtinGaloisProofs.ConjugateTorusFrobenius.prod_eq D j e hE k h hk hh ν] at key
    exact key
  · intro M hM h0
    obtain ⟨hfd, hfin, hst⟩ := prep M hM
    by_contra hne
    have hne' : M.map (LinearMap.funLeft ℂ ℂ e.symm) ≠ ⊥ := by
      intro h'
      apply hne
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hm : LinearMap.funLeft ℂ ℂ e.symm x ∈ M.map (LinearMap.funLeft ℂ ℂ e.symm) := Submodule.mem_map_of_mem hx
      rw [h', Submodule.mem_bot] at hm
      funext g
      have := congrFun hm (e g)
      simpa using this
    obtain ⟨G, ⟨F', hF', rfl⟩, hG⟩ := (hE0 _ hfd hfin hst).2 hne'
    exact hG (h0 F' hF')
