import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.WithoutMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.TopWeight
import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.CoefficientWeight
import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.LocalParameter
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open NumberField

theorem ArtinGalois.HarmonicFormComparison.piParN_holds : ArtinGalois.HarmonicFormComparison.PiParN := by
  unfold ArtinGalois.HarmonicFormComparison.PiParN
  intro hP B D j wt V _ _ σ ρi hσ hE U Uw S f A hn hLev hsph _ hsat hocc ν hν e Pm he hU hRel w
  have hW := ArtinGaloisProofs.pipar.pi_wt hP D wt σ hσ U Uw S f A hn hLev hsph hsat hocc e Pm he hRel
  have hN : 0 < D.N := hn ▸ f.pos
  obtain ⟨k, u, hpar, hre, hk, hconj⟩ := ArtinGaloisProofs.pipar.loc_par hN Pm hU wt hW w
  refine ⟨k, u, hpar, hre, ?_⟩
  rw [hk]
  have hcj : ∀ φ : D.K →+* ℂ, ComplexEmbedding.conjugate φ = ArtinGalois.HarmonicFormComparison.cj D φ := fun φ => ArtinGaloisProofs.pipar.conj_eq φ
  simp only [hcj] at hconj
  by_cases hp : ArtinGalois.HarmonicFormComparison.Phi D j (AutomorphicRepresentationsGL.coE w)
  · simp only [hp, if_true]
    rw [← ArtinGaloisProofs.pipar.map_rev (fun i : Fin D.N => -2 * wt (AutomorphicRepresentationsGL.coE w) i - ((D.N : ℤ) - 1 - 2 * (i : ℤ)))]
    congr 1
    funext a
    simp only [Pi.add_apply, ArtinGalois.HarmonicFormComparison.SumPositiveRoots, ArtinGaloisProofs.pipar.top_val D j hσ hE ν hν _ hp a, hconj a,
      ArtinGaloisProofs.pipar.rev_cast]
    ring
  · have hp' : ArtinGalois.HarmonicFormComparison.Phi D j (ArtinGalois.HarmonicFormComparison.cj D (AutomorphicRepresentationsGL.coE w)) := (ArtinGaloisProofs.TorusLaurentCharacters.phi_xor D j _).2 hp
    simp only [hp, if_false]
    congr 1
    funext a
    have h2 := hconj (Fin.rev a)
    rw [Fin.rev_rev] at h2
    simp only [Pi.add_apply, ArtinGalois.HarmonicFormComparison.SumPositiveRoots, ArtinGaloisProofs.pipar.top_val D j hσ hE ν hν _ hp' a, ArtinGaloisProofs.TorusLaurentCharacters.conjEmbedding_involutive, h2]
    ring
