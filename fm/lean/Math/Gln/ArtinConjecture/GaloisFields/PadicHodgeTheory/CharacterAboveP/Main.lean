import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterAboveP.Crystalline
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalUnramified

theorem ArtinGalois.Fam.CharacterUnramifiedAtP.charUnr_holds : ArtinGalois.Fam.CharacterUnramifiedAtP.CharUnr := by
  unfold ArtinGalois.Fam.CharacterUnramifiedAtP.CharUnr
  intro _ _ _ _ B D A η hA _ _ _ χ hχ hB a ε r hL w' P' hp hP K1 _ h w e U _ _ hR
  have hov : ∀ P : Ideal Zb, P.IsMaximal → w'.asIdeal = P.under (𝓞 ↥(D.kF ⊔ A.M)) → ArtinGalois.Data.Over B.p P :=
    fun P hm hv => ⟨hm, by
      have t := hp
      rw [hv, Ideal.under_def, Ideal.mem_comap, map_natCast] at t
      exact t⟩
  refine ⟨fun hs hc => ArtinGaloisProofs.LocalParameterResInd.unr_res hR (ArtinGaloisProofs.CharacterUnramifiedAtP.unr_of_crys hB hL hp hP fun j P hj hv => ?_),
    fun h1 => ArtinGaloisProofs.LocalParameterResInd.unr_res hR (ArtinGaloisProofs.CharacterUnramifiedAtP.unr_of_crys hB hL hp hP fun j P hj hv => ?_)⟩
  · have hm := PadicHodge.Ind.max hj
    have hl : Lies P w' := ⟨hm, hv.symm⟩
    exact ArtinGaloisProofs.CharacterUnramifiedAtP.psiEta_crys A η hA (hov P hm hv) (fun hS => hs ⟨P, hl, hS⟩) (hc P hl) hj
  · subst h1
    rw [ArtinGaloisProofs.CharacterUnramifiedAtP.psiEta_one]
    exact A.crys P (hov P (PadicHodge.Ind.max hj) hv) j hj

theorem ArtinGalois.Fam.CharacterUnramifiedAtP.n_join_holds : ArtinGalois.Fam.CharacterUnramifiedAtP.N_join := by
  intro h1 h2 h3
  unfold CharP2
  intro _ hI hF hW B D A η hA hO hS _ χ hχ hB a ε r hL w' P' hp hP K1 _ h w e U hd hc hR
  exact ⟨(h1 hI hF hW B D A η hA hO hS _ χ hχ hB a ε r hL w' P' hp hP K1 h w e U hd hc hR).1,
    (h1 hI hF hW B D A η hA hO hS _ χ hχ hB a ε r hL w' P' hp hP K1 h w e U hd hc hR).2,
    fun hs j χa hj hμ v o1 o2 =>
      ⟨h2 hI hF hW B D A η hA hO hS _ χ hχ hB a ε r hL w' P' hp hP K1 h w e U hd hc hR hs j χa hj hμ v o1 o2,
      h3 hI hF hW B D A η hA hO hS _ χ hχ hB a ε r hL w' P' hp hP K1 h w e U hd hc hR hs j χa hj hμ v o1 o2⟩⟩
