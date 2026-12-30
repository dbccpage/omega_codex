import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.SplitPeriodLinearity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugatePlaceSphericalVector
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem conjOf_mem {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.S) :
    conjOf w ∈ Tw.S := by
  unfold conjOf
  split_ifs with h
  · have hc := h.choose_spec
    have hw' : w ∈ Tw.Sd ∪ Tw.Sf := hw
    show h.choose ∈ Tw.Sd ∪ Tw.Sf
    rcases Finset.mem_union.1 hw' with hd | hf
    · exact Finset.mem_union_left _ ((Tw.splitD w hd).2 _ hc)
    · exact Finset.mem_union_right _ ((Tw.splitF w hf).2 _ hc)
  · exact hw

theorem sph_of_eig {k : Fld} [NumberField k] {N : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {F : RamanujanSelberg.G k N → ℂ} {J : ℕ}
    {φ : Fin J → RamanujanSelberg.G k N → ℂ} {a : Fin J → RamanujanSelberg.Pl k → Multiset ℂ} (hE : EigDec Sg F J φ a) (j : Fin J) :
    ArtinGalois.Aut.Sph (φ j) := by
  unfold ArtinGalois.Aut.Sph
  refine Filter.eventually_cofinite.2 ((Sg.finite_toSet).subset fun w hw => ?_)
  by_contra hn
  exact hw ⟨a j w, hE.2.2.1 j w hn⟩

end ArtinGaloisProofs.ConjugatePlaceSphericalVector

open NumberField
open scoped Classical
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness in
theorem ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.thLoc2J_holds : ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.ThLoc2J := by
  intro hSep hIntw hThetaTranslatesAtPlace hKernelConjPlaceTranslation h1 h2 h3 h4 h5 h6 h7 h8 h9 k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, hk1⟩ := hThetaTranslatesAtPlace h1 h2 h3 h4 h5 h6 h7 h8 h9 k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, hk2⟩ := hKernelConjPlaceTranslation h1 h2 h3 h4 h5 h6 h7 h8 h9 k k' L K hS T gc hB g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hN S t ht i J φ a hE j Φs Φi hprod v h hv ω E htest hdual hdist hlin hfw o => ?_⟩
  obtain ⟨a₀, ha⟩ := hk1 κ (le_of_max_le_left hκ) Tw hN S t ht i Φs Φi hprod v h hv ω E htest hdual hdist hlin hfw o
  obtain ⟨σb, b₀, htr, hb⟩ := hk2 κ (le_of_max_le_right hκ) Tw hN S t ht i Φs Φi hprod v h hv ω E htest hdual hdist
    hlin hfw o
  have hw : (g.Qs v h).w ∈ Tw.S := by
    rw [(g.hs v h).1]
    exact (Finset.mem_subtype).1 hv
  have hcw := ArtinGaloisProofs.ConjugatePlaceSphericalVector.conjOf_mem Tw hw
  have hsph := ArtinGaloisProofs.ConjugatePlaceSphericalVector.sph_of_eig hE j
  refine ⟨hIntw k _ _ (E.τ₁ o) a₀ (φ j) hsph (hE.2.1 j) fun l hl x =>
      hSep k _ Tw.S _ J φ a hE _ hw l (fun x => ha l hl x) j x, σb,
    hIntw k _ _ σb b₀ (φ j) hsph (hE.2.1 j) fun l hl x =>
      hSep k _ Tw.S _ J φ a hE _ hcw l (fun x => hb l hl x) j x, htr⟩
