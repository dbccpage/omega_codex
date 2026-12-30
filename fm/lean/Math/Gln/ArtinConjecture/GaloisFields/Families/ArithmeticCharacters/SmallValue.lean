import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.EmbeddingProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SmallPlaceValue
open ArtinGalois.Fam ArtinGalois.Fam.HeckeFrobeniusValues ArtinGalois.Fam.FrobeniusPowerValuation ArtinGalois.Fam.BlockValuations
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam.GaloisReciprocityTransfer (compositeField)

theorem smallVal : ArtinGalois.Fam.HeckeFrobeniusValues.SmallVal := by
  unfold ArtinGalois.Fam.HeckeFrobeniusValues.SmallVal
  intro hSJ ins B D A η τ0 _hAri hSh
  obtain ⟨⟨j, χ, hj, hμ, hm⟩, σ, P0, hσ, hs0, -, hστ⟩ := hSh
  obtain ⟨_, _, -, -, -, -, hO, hDk, -⟩ := ArtinGalois.Fam.GaloisReciprocityTransfer.compositumCMStructure_holds B D A
  have hP0 : P0.IsMaximal := (RegularReciprocity.PadicHodgeComparison.ind_max (RegularReciprocity.PadicHodgeComparison.ctx B.p) hσ).1
  refine ⟨σ, P0, hP0, hs0, fun P hP w hw hs g hg y hy hrec => ?_⟩
  have hFk : D.F ≤ compositeField A := le_trans (by unfold Datum.kF; exact le_sup_right) le_sup_left
  obtain ⟨v, hv, H⟩ := hSJ ins B D A j hj P hP hs
  let x : WeilDeligneTheory.Pt := ⟨D.F, inferInstance, v.1, P, hP, hv⟩
  let yP : WeilDeligneTheory.Pt := ⟨compositeField A, inferInstance, w, P, hP, hw⟩
  have l : x.IsLocalExtension yP := ⟨hFk, rfl⟩
  have hgF : g ∈ WeilDeligneTheory.WW D.F P := by
    have e := (WeilDeligneTheory.weil.sub x yP l).1
    have h1 : g ∈ yP.W := hg
    rw [e] at h1
    exact h1.1
  have hval : Valued.v ((WeilDeligneTheory.weilReciprocityMap yP ⟨g, hg⟩ : (w.adicCompletion (compositeField A))ˣ) : w.adicCompletion (compositeField A)) = 1 := by
    rw [hrec]; exact hy
  let b := ArtinGaloisProofs.LocalUnitMap.intU (WeilDeligneTheory.weilReciprocityMap yP ⟨g, hg⟩) hval
  let xu := ArtinGaloisProofs.LocalUnitMap.nu hFk v.1 w b
  have hok := (ArtinGaloisProofs.LocalUnitMap.carriesReciprocity_nu hFk v.1 w (ArtinGaloisProofs.LocalUnitMap.mem_over hFk hv hw)).2 P hP hv hw g hgF hg b rfl
  have hxi := H hP hv g hgF xu hok
  have hη : (η (A.xi g) : Ql B.p) = (χ.χ v xu : Ql B.p) *
      ∏ᶠ s : Emb (D := D) v.1, s.1 ((xu : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) ^ (-(χ.m s.res : ℤ)) := by
    rw [← hxi, ← MonoidHom.comp_apply, ← hμ]
    exact χ.eq v xu
  have hfz : IsOfFinOrder ((χ.χ v xu : (Ql B.p)ˣ) : Ql B.p) := by
    obtain ⟨n, hn, hpow⟩ := (χ.fχ v).exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
    have := congrArg (fun f => ((f xu : (Ql B.p)ˣ) : Ql B.p)) hpow
    simpa using this
  refine ⟨_, hfz, ?_⟩
  rw [hη]
  congr 1
  rcases finprod_embeddings_indicator v.1 τ0 χ.m hm ((xu : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) with
    ⟨s, hsres, hprod⟩ | ⟨hnone, hprod⟩
  · rw [hprod]
    obtain ⟨j', hj'⟩ := exists_ind v.1 P hP hv (p_mem_of hv (hO P hP hs))
    have hF := under_eq_of_emb v.1 hP hv hj' hσ s.1 s.2 (hsres.trans hστ.symm)
    have hk := same_k A hP hP0 hs hs0 hF
    have hw0 : w.asIdeal = P0.under (𝓞 ↥(compositeField A)) := hw.symm.trans hk
    rw [if_pos hw0]
    have hv0 : P0.under (𝓞 D.F) = v.1.asIdeal := hF.symm.trans hv
    let x0 : WeilDeligneTheory.Pt := ⟨D.F, inferInstance, v.1, P0, hP0, hv0⟩
    let y0 : WeilDeligneTheory.Pt := ⟨compositeField A, inferInstance, w, P0, hP0, hw0.symm⟩
    have l0 : x0.IsLocalExtension y0 := ⟨hFk, rfl⟩
    have hD0 : y0.D = x0.D := by
      rw [WeilDeligneTheory.F.ab_D l0]
      exact inf_eq_left.2 fun g' hg' => hDk P0 (hO P0 hP0 hs0) hg'
    obtain ⟨e0, he0⟩ := ClassFieldsTheory.LT.exists_emb (y := x0) hσ
    obtain ⟨e0', he0'⟩ := ClassFieldsTheory.LT.exists_emb (y := y0) hσ
    have hse : ∀ z, s.1 z = e0 z := fun z => WeilDeligneTheory.F.dense_ext s.2 he0.2.1 (fun a => by
      rw [he0.2.2 a]
      exact (RingHom.congr_fun hsres a).trans (RingHom.congr_fun hστ a).symm) z
    have hnorm := ArtinGaloisProofs.LocalUnitMap.rec.norm x yP l ⟨g, hgF⟩ ⟨g, hg⟩ rfl
    have key := norm_eq_of_local_degree_one l0 hD0 he0 he0' ((WeilDeligneTheory.weilReciprocityMap yP ⟨g, hg⟩ : (w.adicCompletion (compositeField A))ˣ) : w.adicCompletion (compositeField A))
    have hX : ((xu : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) =
        ((WeilDeligneTheory.weilReciprocityMap x ⟨g, hgF⟩ : (v.1.adicCompletion D.F)ˣ) : v.1.adicCompletion D.F) := hok
    congr 1
    rw [hse, hX, hnorm]
    change e0 (x0.nm y0 _) = _
    rw [key, hrec]
    exact he0'.2.2 (y : compositeField A)
  · rw [hprod, if_neg]
    intro hw0
    have hPP0 : LieOverSamePlace (compositeField A) P P0 := hw.trans hw0
    have hv0 : P0.under (𝓞 D.F) = v.1.asIdeal := (ArtinGaloisProofs.ConjugateHodgeTateWeights.same_mono hFk hPP0).symm.trans hv
    let x0 : WeilDeligneTheory.Pt := ⟨D.F, inferInstance, v.1, P0, hP0, hv0⟩
    obtain ⟨e0, he0⟩ := ClassFieldsTheory.LT.exists_emb (y := x0) hσ
    exact hnone ⟨e0, he0.2.1⟩ (RingHom.ext fun a => (he0.2.2 a).trans (RingHom.congr_fun hστ a))

end ArtinGaloisProofs.SmallPlaceValue
