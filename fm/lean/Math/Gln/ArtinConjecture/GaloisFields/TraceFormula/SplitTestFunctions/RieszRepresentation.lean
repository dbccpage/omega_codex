import Gln.ArtinConjecture.GaloisFields.PadicGroups.Contragredient.IsomorphismInvariance
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitTestFunctions.ConjugateWhittaker
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitTestFunctions.StandardData
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitRieszRepresentative

theorem nonempty_of_prob {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] : Nonempty Ω := by
  rcases isEmpty_or_nonempty Ω with h | h
  · exfalso
    have h1 := MeasureTheory.measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.mpr h, MeasureTheory.measure_empty] at h1
    exact zero_ne_one h1
  · exact h

end ArtinGaloisProofs.SplitRieszRepresentative

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz in
theorem ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.rieszS2_holds : ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.RieszS2 := by
  intro hOff hIso hDual hSC hCj
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Uw.RieszS
  intro hH
  unfold ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hN S hY i τ v hv h
  have hne : conjOf (g.Qs v h).w ≠ (g.Qs v h).w := by rw [(g.hs v h).1]; exact h
  obtain ⟨e, he⟩ : ∃ e, cjE (g.Qs v h).w (conjOf (g.Qs v h).w) = some e := by
    have hc := hCj k v h
    rw [← (g.hs v h).1] at hc
    exact Option.isSome_iff_exists.mp hc
  by_cases hex : ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)),
      IsFormOfMember τ φ ∧ ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ ∧ σ₁.IsDual σ₂
  swap
  · refine ⟨fun _ _ => 0, ?_⟩
    intro φ σ₁ σ₂ hm hl hd
    exact absurd ⟨φ, σ₁, σ₂, hm, hl, hd⟩ hex
  obtain ⟨φ₀, σ₁₀, σ₂₀, hm0, hl0, hd0⟩ := hex
  have hbv : ∃ b : ℂ, (g.Qs v h).Bv ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h) σ₁₀ σ₂₀ b := by
    by_cases hvS : v ∈ (W0 T Tw n gc).S
    · obtain ⟨f, -, -, hP, -⟩ := ArtinGaloisProofs.SplitRieszRepresentative.stdD_DsW S hY i
      obtain ⟨ω, E, -, -, hdE, hE⟩ := hP.2.2.1 v h
      rw [if_pos hvS] at hE
      have := E.prob
      obtain ⟨o⟩ := ArtinGaloisProofs.SplitRieszRepresentative.nonempty_of_prob E.μ
      obtain ⟨-, hΦ, hLoc⟩ := hE o
      have hl1 : ArtinGalois.Aut.Loc (g.Qs v h).w φ₀ (E.τ₁ o) := by
        obtain ⟨hφ, hmem⟩ := hm0
        exact hLoc τ.1 τ.2.1 φ₀ hφ hmem
      have i1 : σ₁₀.Iso (E.τ₁ o) := hIso k Tw n i τ _ φ₀ φ₀ σ₁₀ (E.τ₁ o) hm0 hm0 hl0 hl1
      have i2 : σ₂₀.Iso (E.τ₂ o) := hDual _ _ σ₁₀ σ₂₀ (E.τ₂ o) hd0
        (ArtinGaloisProofs.SplitRieszRepresentative.dual_cong (ArtinGaloisProofs.SplitRieszRepresentative.iso_symm i1) (hdE o))
      obtain ⟨hsc, hcc⟩ := hSC hH k k' L K hS T gc hB g n O hn Tw hN i τ v hvS h φ₀ σ₁₀ hm0 hl0
      obtain ⟨-, b, -, hb⟩ := hH.2.2.2.2.2.2.2.1 _ _ g.G (g.Qs v h) (2 * n) (g.hs v h).2.1 (g.hs v h).2.2.1
        σ₁₀ σ₂₀ hsc hd0 hcc
      have w1 : E.W₁ o ∈ σ₁₀.Wh (g.Qs v h).D.ψ := by
        rw [ArtinGaloisProofs.SplitRieszRepresentative.whittakerModel_eq_of_iso₅ i1]; exact (E.wh o).1
      have w2 : E.W₂ o ∈ σ₂₀.Wh (g.Qs v h).D.ψ⁻¹ := by
        rw [ArtinGaloisProofs.SplitRieszRepresentative.whittakerModel_eq_of_iso₅ i2]; exact (E.wh o).2
      refine ⟨b, ?_⟩
      rw [hΦ]
      exact (hb (E.W₁ o) w1 (E.W₂ o) w2 (E.one o).1 (E.one o).2).1
    · exact hOff hH k k' L K hS T gc hB g n O hn κ Tw hN S hY i τ v hv hvS h φ₀ σ₁₀ σ₂₀ hm0 hl0 hd0
  obtain ⟨b, Wb₁, hW1, Wb₂, hW2, hid, -⟩ := hbv
  obtain ⟨F, hF1, hF2⟩ := ArtinGaloisProofs.SplitRieszRepresentative.reducedSubspace_of (N := 2 * n + 1) (g.Qs v h).w hne e he Wb₁ Wb₂
  refine ⟨F, ?_⟩
  intro φ σ₁ σ₂ hm hl hd
  have i1 : σ₁.Iso σ₁₀ := hIso k Tw n i τ _ φ φ₀ σ₁ σ₁₀ hm hm0 hl hl0
  have i2 : σ₂.Iso σ₂₀ := hDual _ _ σ₁₀ σ₂ σ₂₀ (ArtinGaloisProofs.SplitRieszRepresentative.dual_cong i1 hd) hd0
  unfold IsSplitRepresentingWhittakerPair
  rw [hF1, hF2]
  exact ArtinGaloisProofs.SplitRieszRepresentative.kirillovPairing_mul_eq_haarIntegral _ _ i1 i2 ⟨hW1, hW2, hid⟩
