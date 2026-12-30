import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.PlaceTransport
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open LocalCorrespondence (lf)

theorem ArtinGalois.Fam.EmbeddingPlaces.embPlace_holds : ArtinGalois.Fam.EmbeddingPlaces.EmbPlace := by
  unfold ArtinGalois.Fam.EmbeddingPlaces.EmbPlace
  intro K L _ _ h v j hj
  let _ : Algebra K L := ArtinGalois.alg h
  let M : Fld := IntermediateField.normalClosure ℚ L Qb
  have : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ L Qb
  have : NumberField M := @NumberField.mk _ _ inferInstance inferInstance
  have : Normal ℚ M := normalClosure.normal ℚ L Qb
  have hLM : L ≤ M := IntermediateField.le_normalClosure L
  obtain ⟨u, e, he, hb⟩ := ArtinGaloisProofs.PlaceOfEmbedding.core K M (h.trans hLM) v j hj
  let _ : Algebra L M := ArtinGalois.alg hLM
  let _ : Algebra K M := ArtinGalois.alg (h.trans hLM)
  have hu : u.under (𝓞 K) = v := WeilDeligneDictionary.WeilDeligneExtensionRestriction.under_eq (F := K) (K := M) e he
  have hw : (u.under (𝓞 L)).under (𝓞 K) = v := by
    rw [← hu]
    ext x
    simp only [HeightOneSpectrum.under_asIdeal, Ideal.mem_comap]
    exact Iff.rfl
  obtain ⟨e1, he1⟩ := WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext (F := L) u
  obtain ⟨e2, he2⟩ := WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext (F := K) (u.under (𝓞 L))
  refine ⟨u.under (𝓞 L), hw, ?_⟩
  subst hw
  have key : ∀ x, e.f x = e1.f (e2.f x) := WeilDeligneTheory.F.dense_ext e.cont (e1.cont.comp e2.cont) (fun a => by
    show e.f _ = e1.f (e2.f _)
    rw [he a, he2 a, he1]
    rfl)
  refine ⟨⟨e2.f, e2.cont, e.b.trans e1.b.symm, fun a => ?_⟩, he2, fun a => ?_⟩
  · show e1.b.symm (e.b _) = _
    rw [RingEquiv.symm_apply_eq, e.comm, e1.comm, key]
  · show e1.b.symm (e.b (j (a : Qb))) = _
    rw [RingEquiv.symm_apply_eq, e1.comm, he1 a]
    exact hb (algebraMap L M a)
