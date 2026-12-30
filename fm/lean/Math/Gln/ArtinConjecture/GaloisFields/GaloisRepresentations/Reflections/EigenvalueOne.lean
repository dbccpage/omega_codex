import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.EigenvalueComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.SimpleEigenvalue
set_option autoImplicit false

theorem ArtinGalois.BNodes28.oddComplexConjEigenvalueOfDistinct_holds : ArtinGalois.BNodes28.OddComplexConjEigenvalueOfDistinct := by
  unfold ArtinGalois.BNodes28.OddComplexConjEigenvalueOfDistinct ArtinGalois.BNodes28.OddComplexConjugationEigenvalue ArtinGalois.BNodes19.ForAllAuxiliaryFieldData
  intro hR hW hB _ p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c hc Pv hPv dW a hIW tt htt c' g₀ hc' hg₀F hω hg₀ lam
    hadd hcont hinv hlamConjInv hnz
  exact ArtinGaloisProofs.ReflectionFixedIndex.eig_fixed hR hW hB d9 d10 hc hPv hIW htt hc' hg₀F hg₀ hω hadd hcont hinv hlamConjInv hnz
