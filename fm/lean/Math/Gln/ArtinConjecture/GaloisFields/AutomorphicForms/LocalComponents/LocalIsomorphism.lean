import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Distinction
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaComponentDistinction
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality.LocalConjSelfDual → ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.ThLoc3 → ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalComponents.ThetaComponentIso := by
  intro hC hTh hSC hSL hST hU hThU hIn hTr hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, hκ₁⟩ := hTh hSC hSL hST hU hThU hIn hTr hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨κ₁, fun κ hκ Tw hN S t ht i J φ a hE j hj t₀ ht₀ hi f₀ hf₀ hf hm w hw => ?_⟩
  have hth := hκ₁ κ hκ Tw hN S t ht i J φ a hE j
  have ht₀i : t₀ ∈ i.2.1 := by rw [hi]; exact ⟨ht₀, ArtinGaloisProofs.FamilyCount.sameFam_refl hTr ht₀⟩
  obtain ⟨fp, -, -, hP⟩ := S.pure i 0 (fun p hp => by simp at hp)
  obtain ⟨Φs, Φi, hprod, hcof, hloc, -⟩ := hP
  have hfin : ∀ s, g.InAdelicSymmetricSpace s → (Function.mulSupport fun v => if h : (places k).split v then
      Φs v h (cpt (g.Qs v h).w s).val else Φi v h (cpt (g.Qi v h).w s).val).Finite := by
    intro x hx
    have hK : ∀ᶠ v : (places k).V in Filter.cofinite, cpt v.1 x ∈ RamanujanSelberg.KO v.1 (2 * n + 1) :=
      (Function.Injective.tendsto_cofinite (f := (Subtype.val : (places k).V → RamanujanSelberg.Pl k))
        Subtype.val_injective).eventually (ArtinGaloisProofs.SystemCentralCharacter.eventually_component_mem_integralGL₂ x)
    exact Filter.eventually_cofinite.mp ((hcof.and hK).mono fun v hv => hv.1 x hx hv.2)
  have hne : conjOf w ≠ w := ArtinGaloisProofs.SplitPlacesMass.conjOf_ne_of_S Tw w hw
  have hsph := ArtinGaloisProofs.FamilyCount.member_sph hm
  have polarization_condition : ArtinGalois.Aut.Polarised f₀ := hm.1.2.2
  obtain ⟨n₀, p₀, φ₀, c₀⟩ := f₀
  have hn₀ : n₀ = 2 * n + 1 := hf₀.trans hN
  subst hn₀
  rcases ArtinGaloisProofs.g1true.chosen_or w with hc | hc
  · let v : (places k).V := ⟨w, hc⟩
    have h : (places k).split v := hne
    have hvS : v ∈ (W0 T Tw n gc).S := Finset.mem_subtype.2 hw
    obtain ⟨ω, E, hT, hD, hif⟩ := hloc v h
    rw [if_pos hvS] at hif
    have := E.prob
    obtain ⟨o⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure E.μ
    have hwS : (g.Qs v h).w ∈ Tw.S := by rw [(g.hs v h).1]; exact hw
    have hx := fun o => extras hTr hSL hST g hm v h hwS (E.τ₁ o) (E.τ₂ o)
      ((hif o).2.2 t₀ ht₀i φ₀ c₀ hm) (hD o)
    obtain ⟨hL1, -⟩ := hth Φs Φi hprod hfin v h hvS ω E hT hD (fun o => (hx o).1) (fun o => (hx o).2)
      (fun o => ⟨(hif o).1, (hif o).2.1⟩) o
    have hL0 := (hif o).2.2 t₀ ht₀i φ₀ c₀ hm
    exact ArtinGaloisProofs.ConjugateSelfDualLocalIso.pick (g.hs v h).1 hf₀ hf (E.τ₁ o) (E.τ₁ o) hL0 hL1 (ArtinGaloisProofs.FamilyCount.iso_refl _)
  · let v : (places k).V := ⟨conjOf w, hc⟩
    have hcc : conjOf (conjOf w) = w := ArtinGaloisProofs.g1true.conjOf_conjOf w
    have h : (places k).split v := by
      show conjOf (conjOf w) ≠ conjOf w
      rw [hcc]; exact fun e => hne e.symm
    have hvS : v ∈ (W0 T Tw n gc).S := Finset.mem_subtype.2 ((ArtinGaloisProofs.g1true.conjOf_mem_iff Tw w).2 hw)
    obtain ⟨ω, E, hT, hD, hif⟩ := hloc v h
    rw [if_pos hvS] at hif
    have := E.prob
    obtain ⟨o⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure E.μ
    have hw' : (g.Qs v h).w = conjOf w := (g.hs v h).1
    have hwS : (g.Qs v h).w ∈ Tw.S := by rw [hw']; exact (ArtinGaloisProofs.g1true.conjOf_mem_iff Tw w).2 hw
    have hx := fun o => extras hTr hSL hST g hm v h hwS (E.τ₁ o) (E.τ₂ o)
      ((hif o).2.2 t₀ ht₀i φ₀ c₀ hm) (hD o)
    obtain ⟨-, σb, hLb, htr⟩ := hth Φs Φi hprod hfin v h hvS ω E hT hD (fun o => (hx o).1)
      (fun o => (hx o).2) (fun o => ⟨(hif o).1, (hif o).2.1⟩) o
    have hL0 := (hif o).2.2 t₀ ht₀i φ₀ c₀ hm
    have e : conjOf (g.Qs v h).w = w := by rw [hw']; exact hcc
    obtain ⟨σf, hσf⟩ := ArtinGaloisProofs.FamilyCount.comp_ex hTr ⟨2 * n + 1, p₀, φ₀, c₀⟩ hsph (conjOf (g.Qs v h).w)
    have hne' : conjOf (g.Qs v h).w ≠ (g.Qs v h).w := by rw [e, hw']; exact fun e' => hne e'.symm
    have hiso := ArtinGaloisProofs.ConjugateSelfDualLocalIso.conjugateSelfDual_iso_at_conjugatePlace hC ⟨2 * n + 1, p₀, φ₀, c₀⟩ rfl (E.τ₁ o) (E.τ₂ o) σf σb polarization_condition hne' hL0 hσf
      (hD o) htr
    exact ArtinGaloisProofs.ConjugateSelfDualLocalIso.pick e hf₀ hf σf σb hσf hLb hiso

end ArtinGaloisProofs.ThetaComponentDistinction
