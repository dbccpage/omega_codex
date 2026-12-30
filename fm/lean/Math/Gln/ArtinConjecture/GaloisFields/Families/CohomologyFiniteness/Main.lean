import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.TorsionFreeLevels
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.DistinctRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.BiproductTerms
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.BiproductRetract
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits ArtinGalois.Fam

theorem ArtinGalois.Fam.cohomology_finiteness_holds : ArtinGalois.Fam.Lem5J := by
  unfold ArtinGalois.Fam.Lem5J
  intro hDec hShap hFP hHom B
  unfold Lem5
  intro D U R M _ _ _ ρ hTF hO hC
  have : HasFiniteBiproducts (CochainComplex (ModuleCat R) ℕ) := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨r0, g0, hg0⟩ := hDec B D U hO hC
  obtain ⟨r, g, hcov, hdis⟩ := ArtinGaloisProofs.f5lem5.dedup (iK D) U g0 hg0
  obtain ⟨e0⟩ := hShap B D U r g ρ hcov hdis
  choose Fr nn hn using fun i : Fin r => hFP B D U (g i) hO hC hTF
  choose C hCZ hCX hCE using fun i : Fin r => hHom (arithmeticStabiliser D U (g i)) (Fr i) (nn i) (hn i)
    (stabRep D U ρ (g i))
  refine ⟨⨁ C, Finset.univ.sup nn, ?_, ?_, ?_⟩
  · intro k hk
    exact ArtinGaloisProofs.f5lem5.deg_zero C k fun i => hCZ i k
      (lt_of_le_of_lt (Finset.le_sup (f := nn) (Finset.mem_univ i)) hk)
  · intro k
    exact ArtinGaloisProofs.DegreewiseRetract.deg_retract2 C (fun i => (Fr i).m k) k fun i => hCX i k
  · exact ⟨e0.trans ((HomotopyEquiv.ofIso (biproduct.isoCoproduct _).symm).trans
      (ArtinGaloisProofs.f5lem5.hequivBiprod fun i => (hCE i).some))⟩
