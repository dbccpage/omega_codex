import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.Families
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.BlockMap
set_option autoImplicit false
open LocalCorrespondence (lf)

theorem ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds : ArtinGalois.BrauerParameterFamilies.SumParameterComponentOfInputs := by
  unfold ArtinGalois.BrauerParameterFamilies.SumParameterComponentOfInputs ArtinGalois.BrauerParameterFamilies.SumParameterFiniteComponent
  intro hT a ε r hL F _ _ S φ hsph hof v
  obtain ⟨θ, hθ, hsum, -, -⟩ := hof
  have hc := fun i => (hT.compF a ε r hL F (S.f i) (hsph i)).2.2 (θ i) (hθ i)
  choose hn hpar using hc
  have hp := fun i => ArtinGaloisProofs.SumParameterDictionary.pick (hn i) (fun V => ArtinGalois.Aut.HasFiniteLocalParameter r v (S.f i).φ V) ((θ i).fin v) (hpar i v)
  choose U hU hUe using hp
  have hcast : (fun i => (hn i ▸ U i : LocalCorrespondence.WD (lf v) (θ i).n)) = fun i => (θ i).fin v := funext hUe
  refine ⟨⟨U, hU, ?_⟩, ?_⟩
  · rw [ArtinGaloisProofs.SumParameterDictionary.isSum_cast hn, hcast]
    exact hsum v
  · rintro m V ⟨U', hU', hV⟩
    have hm : φ.n = m :=
      (hsum v).1.trans ((Finset.sum_congr rfl fun i _ => (hn i).symm).trans hV.1.symm)
    subst hm
    refine ⟨rfl, ?_⟩
    have h1 := (ArtinGaloisProofs.SumParameterDictionary.isSum_cast hn U' V).1 hV
    have h2 := ArtinGaloisProofs.SumParameterDictionary.isSum_of_iso (hsum v) (fun i => (hpar i v (U' i)).1 (hU' i))
    exact ArtinGaloisProofs.SumParameterDictionary.sum_uniq h2 h1
