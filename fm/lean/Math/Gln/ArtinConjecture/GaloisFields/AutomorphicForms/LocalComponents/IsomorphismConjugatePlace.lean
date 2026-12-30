import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.LocalConjugateSelfDual
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Equivalence
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.SplitPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugateSelfDualLocalIso
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem pick {k : Type} [Field k] [NumberField k] {w w' : RamanujanSelberg.Pl k} (e : w' = w) {M N : ℕ} (hM hM' : M = N)
    {φ₁ φ₂ : RamanujanSelberg.G k M → ℂ} (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') M) (h1 : ArtinGalois.Aut.Loc w' φ₁ σ) (h2 : ArtinGalois.Aut.Loc w' φ₂ σ')
    (hi : LocalCorrespondence.Irr.Iso σ σ') :
    ∃ (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) M), ArtinGalois.Aut.Loc w φ₁ σ ∧ ArtinGalois.Aut.Loc w φ₂ σ' ∧
      LocalCorrespondence.Irr.Iso (hM ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (hM' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) := by
  subst e; subst hM; exact ⟨σ, σ', h1, h2, hi⟩

theorem conjugateSelfDual_iso_at_conjugatePlace {k : Fld} [NumberField k] [IsCMField k] (hC : ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality.LocalConjSelfDual) (f : RamanujanSelberg.Form k) {u u' : RamanujanSelberg.Pl k}
    (e : conjOf u = u') (σ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf u) f.n) (σb σb' : LocalCorrespondence.Irr (LocalCorrespondence.lf u') f.n)
    (hp : ArtinGalois.Aut.Polarised f) (hne : conjOf u ≠ u) (h1 : ArtinGalois.Aut.Loc u f.φ σ) (h2 : ArtinGalois.Aut.Loc u' f.φ σb)
    (hd : σ.IsDual τ) (ht : ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σb' τ) : LocalCorrespondence.Irr.Iso σb σb' := by
  subst e; exact hC k f u σ τ σb σb' hp hne h1 h2 hd ht

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality.ThetaComponentIsoOfConjSelfDual := by
  intro hC hTh hSC hSL hST hU hThU hIn hTr hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, hκ₁⟩ := hTh hSC hSL hST hU hThU hIn hTr hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨κ₁, fun κ hκ Tw hN S t ht i J φ a hE j hj t₀ ht₀ hi f₀ hf₀ hf hm w hw => ?_⟩
  have hth := hκ₁ κ hκ Tw hN S t ht i J φ a hE j
  have ht₀i : t₀ ∈ i.2.1 := by rw [hi]; exact ⟨ht₀, ArtinGaloisProofs.FamilyCount.sameFam_refl hTr ht₀⟩
  obtain ⟨fp, -, -, hP⟩ := S.pure i 0 (fun p hp => by simp at hp)
  obtain ⟨Φs, Φi, hprod, -, hloc, -⟩ := hP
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
    obtain ⟨hL1, -⟩ := hth Φs Φi hprod v h hvS ω E hT hD (fun o => ⟨(hif o).1, (hif o).2.1⟩) o
    have hL0 := (hif o).2.2 t₀ ht₀i φ₀ c₀ hm
    exact pick (g.hs v h).1 hf₀ hf (E.τ₁ o) (E.τ₁ o) hL0 hL1 (ArtinGaloisProofs.FamilyCount.iso_refl _)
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
    obtain ⟨-, σb, hLb, htr⟩ := hth Φs Φi hprod v h hvS ω E hT hD (fun o => ⟨(hif o).1, (hif o).2.1⟩) o
    have hL0 := (hif o).2.2 t₀ ht₀i φ₀ c₀ hm
    have hw' : (g.Qs v h).w = conjOf w := (g.hs v h).1
    have e : conjOf (g.Qs v h).w = w := by rw [hw']; exact hcc
    obtain ⟨σf, hσf⟩ := ArtinGaloisProofs.FamilyCount.comp_ex hTr ⟨2 * n + 1, p₀, φ₀, c₀⟩ hsph (conjOf (g.Qs v h).w)
    have hne' : conjOf (g.Qs v h).w ≠ (g.Qs v h).w := by rw [e, hw']; exact fun e' => hne e'.symm
    have hiso := conjugateSelfDual_iso_at_conjugatePlace hC ⟨2 * n + 1, p₀, φ₀, c₀⟩ rfl (E.τ₁ o) (E.τ₂ o) σf σb polarization_condition hne' hL0 hσf (hD o) htr
    exact pick e hf₀ hf σf σb hσf hLb hiso

end ArtinGaloisProofs.ConjugateSelfDualLocalIso
