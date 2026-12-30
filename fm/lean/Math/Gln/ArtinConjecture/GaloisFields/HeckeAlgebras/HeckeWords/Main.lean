import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.HeckeWords.SmoothingCommutes
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeConvolutionCommute
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.HeckeWords.Commutativity
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.SquareIntegrable

theorem ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.spectralMeasuresComparison_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.SpectralMeasuresComparison := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.SpectralMeasuresComparison
  intro hS3 hSp2 hU hR hAn hCj k _ _ r Z hr Sg u α κ ν d ν' d' hUnr hu hα hκ hWc hSp hSM G hG
  obtain ⟨hL0, hA0⟩ := ArtinGalois.AutomorphicHeckeAnalysis.S3.xHk_holds hU
  have hL := fun u p y h1 h2 => hL0 _ r Z hr Sg u p y h1 h2
  have hA := fun u u' p y h1 h2 h3 => hA0 _ r Z hr Sg u u' p y h1 h2 h3
  have hC := fun u p p' y y' h1 h2 h3 => ArtinGalois.AutomorphicHeckeAnalysis.S3.xComm_holds _ r Z hr Sg u p p' y y' h1 h2 h3
  have hRa := fun w p y h1 h2 => hR _ r Z hr Sg α w p y hα h1 h2
  have hu2 : Z.L2 Sg u := ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1⟩
  have key : Z.IsMixedSpectralMeasure Sg u κ ν' d' := by
    refine ⟨hSM.1, hSM.2.1, hSM.2.2.1, ?_, ?_⟩
    · filter_upwards [hSM.2.2.2.1] with x hx
      obtain ⟨S, hS⟩ := hx
      exact ⟨hS.2.2.1, hAn k r Sg S x hS⟩
    · intro l l' hl
      have hl1 : ∀ p ∈ l, p.1 ∉ Sg := fun p hp => hl p (List.mem_append_left _ hp)
      have hl2 : ∀ p ∈ l', p.1 ∉ Sg := fun p hp => hl p (List.mem_append_right _ hp)
      have hoff : ∀ p ∈ l ++ inverseWord l', p.1 ∉ Sg := by
        intro p hp
        rcases List.mem_append.1 hp with h | h
        · exact hl1 p h
        · exact invWord_not_mem hl2 p h
      have e1 : ∫ x, evW l x * star (evW l' x) * d' x ∂ν' = ∫ x, evW (l ++ inverseWord l') x * d' x ∂ν' := by
        apply integral_congr_ae
        filter_upwards [hSM.2.2.2.1] with x hx
        obtain ⟨S, hS⟩ := hx
        rw [star_evalWord_eq_invWord Sg x (hCj k r Sg S x hS) l' hl2, evalWord_append₂]
      rw [e1]
      have e2 := (hSM.2.2.2.2 _ hoff).2
      change ∫ x, evW (l ++ inverseWord l') x * d' x ∂ν' = Z.WhittakerCoefficientAt (hkW (l ++ inverseWord l') (Z.R α u)) 1 at e2
      rw [e2, rcomm Z Sg hL α hRa _ u hoff hu2, hWc _ (heckeWord_L2 Z Sg hL _ u hoff hu2), heckeWord_append,
        heckeWord_comm Z Sg hL hC l (inverseWord l') u hl1 (invWord_not_mem hl2) hu2,
        adj Z Sg hL hC hA l' (hkW l u) κ hl2 (heckeWord_L2 Z Sg hL l u hl1 hu2) hκ]
  exact (hSp2 _ r Z hr Sg u κ hu2 hκ).2.1 ν d ν' d' hSp key G hG
