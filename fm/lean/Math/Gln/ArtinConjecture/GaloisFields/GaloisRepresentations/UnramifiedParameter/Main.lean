import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedParameter.SumOfCharacters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedParameter.SphericalVector
set_option autoImplicit false
open LocalCorrespondence (lf)

theorem ArtinGalois.Fam.unrPar_holds : ArtinGalois.Fam.UnrPar := by
  unfold ArtinGalois.Fam.UnrPar
  intro K _ _ n φ w hc hu ar ε r hL σ hσ
  obtain ⟨Φ, hΦ⟩ := ((RegularReciprocity.LocalGlobal₂.locSan.1.2.1.1 (lf w)).2.2)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨Fin.elim0, ⟨by simp, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
    exact Subsingleton.elim _ _
  · exact ArtinGaloisProofs.UnramifiedWeilDeligneSum.sum_of_unr _ (ArtinGaloisProofs.UnramifiedWeilDeligneSum.unr_of_sph hL σ (ArtinGaloisProofs.UnramifiedWeilDeligneSum.sph_of_unr hn hc hu hσ)) Φ hΦ
