import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTransport.IsobaricSum
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
set_option maxHeartbeats 800000

theorem ArtinGalois.ConverseCentralCharacter.back_holds : ArtinGalois.ConverseCentralCharacter.Back := by
  unfold ArtinGalois.ConverseCentralCharacter.Back
  intro L2 _ Lt _ _ _ a ε r hL k _ F _ _ σ n S φ dat hn _ _ hdat φX φ₀ hPF A D _ hD hS
  obtain ⟨T, hT⟩ := ArtinGaloisProofs.ConverseIsobaricTransport.exists_isobaric_sum_satake_eq_below σ A
  have hΦ : ∀ w : RamanujanSelberg.Pl F, ∃ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 := fun w => (Lt.fn.1.1.2.1.1 (LocalCorrespondence.lf w)).2.2
  have hU : ∀ᶠ w in cofinite, SymmetricPowerDeduction.Loc.Unr (φ₀.fin (AutomorphicRepresentationsGL.plE σ w)) :=
    (AutomorphicRepresentationsGL.plE σ).injective.tendsto_cofinite.eventually hPF.2.2.2.2.2
  have hgood : ∀ᶠ w in cofinite, SphI A (AutomorphicRepresentationsGL.plE σ w) ∧
      ∀ m, 0 < m → dat w m = ArtinGalois.Pair.ps (satI A (AutomorphicRepresentationsGL.plE σ w)) m := by
    filter_upwards [hU, hdat, S.finite_toSet.eventually_cofinite_notMem] with w hu hd hwS
    have hv : AutomorphicRepresentationsGL.plE σ w ∉ S.map (AutomorphicRepresentationsGL.plE σ).toEmbedding := by
      intro h
      obtain ⟨w', hw', e⟩ := Finset.mem_map.1 h
      exact hwS ((AutomorphicRepresentationsGL.plE σ).injective e ▸ hw')
    obtain ⟨hIsD, hsum⟩ := hD (AutomorphicRepresentationsGL.plE σ w)
    have hch : ∀ a ∈ D (AutomorphicRepresentationsGL.plE σ w), ∃ z, a = BaseChangeAndInduction.ch (nu (ptV k (AutomorphicRepresentationsGL.plE σ w)) z) := fun a ha => by
      obtain ⟨z, -, hz⟩ := hIsD.2.2.2.2.2.2.1 hu a ha
      exact ⟨z, hz⟩
    have hsph : SphI A (AutomorphicRepresentationsGL.plE σ w) := (hS _ hv).2 hch
    have hsat := ArtinGaloisProofs.ConverseIsobaricTransport.loc_sat L2.auxiliaryHypotheses₃.sch A _ (D _) (φ₀.fin _) hch hsum (hS _ hv).1 hsph
    refine ⟨hsph, fun m hm => ?_⟩
    obtain ⟨hVu, hroots⟩ := ArtinGaloisProofs.ConverseIsobaricTransport.wd_unr σ w (φ.fin w) (φ₀.fin (AutomorphicRepresentationsGL.plE σ w)) (hPF.2.1 w) hu
    obtain ⟨Φ, hΦ1⟩ := hΦ w
    have hdeg : LocalCorrespondence.LF.deg (Φ ^ m) = -(m : ℤ) := by rw [ArtinGaloisProofs.ConverseIsobaricTransport.deg_pow, hΦ1]; ring
    rw [← hd (Φ ^ m) m hdeg hm, ArtinGaloisProofs.e_comp.unr_tr hVu hΦ1 hdeg, hroots Φ hΦ1, hsat]
  refine ⟨T, fun i => ?_, ?_⟩
  · filter_upwards [hgood] with w hw
    obtain ⟨b, hb, -⟩ := hT w hw.1
    exact ⟨b i, hb i⟩
  · filter_upwards [hgood] with w hw m hm
    rw [hw.2 m hm, ArtinGaloisProofs.ConverseIsobaricTransport.sumDatum_eq_powerSum_of_satake (hT w hw.1) m]
