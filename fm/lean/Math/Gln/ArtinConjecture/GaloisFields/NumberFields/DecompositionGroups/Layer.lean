import Gln.ArtinConjecture.GaloisFields.NumberFields.DecompositionGroups.FixedFieldLayer
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField DworkFamily.St IsDedekindDomain
open LocalCorrespondence (lf)

theorem ArtinGalois.CharacterRestrictionTraces.decLayer_holds : ArtinGalois.CharacterRestrictionTraces.DecLayer := by
  unfold ArtinGalois.CharacterRestrictionTraces.DecLayer
  intro F L _ _ h hfin hgal u hu i hi M₀ _ hM₀ hG
  have hlay : ArtinGalois.FieldTowers.ALayer F L M₀ := ArtinGaloisProofs.decLayer.layer h hfin hgal u hu i hi hM₀ hG
  refine ⟨hlay, ?_⟩
  haveI hPm := ArtinGaloisProofs.decLayer.PZ_isMaximal hi
  have hPu : (ArtinGaloisProofs.decLayer.AlgebraicClosurePlaceIdeal u i).under (𝓞 F) = u.asIdeal := ArtinGaloisProofs.decLayer.PZ_under_eq_asIdeal hi
  have hne : (ArtinGaloisProofs.decLayer.AlgebraicClosurePlaceIdeal u i).under (𝓞 F) ≠ ⊥ := hPu ▸ u.ne_bot
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.decLayer.frob_ex (ArtinGaloisProofs.decLayer.AlgebraicClosurePlaceIdeal u i) hne
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.decLayer.img_frob hi φ hφ
  have hφM : φ ∈ Gal M₀ := hG ▸ Subgroup.mem_sup_left (Subgroup.subset_closure ⟨hφ.1, w, hw⟩)
  letI := ArtinGalois.alg hM₀
  have hwu : ((ArtinGaloisProofs.decLayer.AlgebraicClosurePlaceIdeal u i).under (𝓞 M₀)).under (𝓞 F) = u.asIdeal := by
    rw [← hPu]; ext a; exact Iff.rfl
  haveI : ((ArtinGaloisProofs.decLayer.AlgebraicClosurePlaceIdeal u i).under (𝓞 M₀)).LiesOver u.asIdeal := ⟨hwu.symm⟩
  let w₀ : RamanujanSelberg.Pl M₀ := ⟨(ArtinGaloisProofs.decLayer.AlgebraicClosurePlaceIdeal u i).under (𝓞 M₀), Ideal.comap_isPrime _ _,
    Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot _⟩
  let z : WeilDeligneTheory.Pt := ⟨M₀, inferInstance, w₀, ArtinGaloisProofs.decLayer.AlgebraicClosurePlaceIdeal u i, hPm, rfl⟩
  let pt : WeilDeligneTheory.Pt := ⟨F, inferInstance, u, ArtinGaloisProofs.decLayer.AlgebraicClosurePlaceIdeal u i, hPm, hPu⟩
  have hpre : LocalCorrespondence.Pre (lf u) pt (RingEquiv.refl _) i :=
    ⟨LocalCorrespondence.model_aux_statement_holds (lf u) (lf u) (RingEquiv.refl _) continuous_id, fun a => hi a, fun _ => Iff.rfl⟩
  obtain ⟨e, he⟩ := LocalCorrespondence.Fin0.up (lf u) pt (RingEquiv.refl _) i z hpre ⟨hM₀, rfl⟩
  have hover : e.Over := by
    intro a
    apply (algebraMap (lf w₀).K (lf w₀).Kb).injective
    rw [← e.comm, ← hi a]
    exact he.alg (algebraMap F M₀ a)
  have hd := ArtinGaloisProofs.decLayer.deg1 w₀ u (HeightOneSpectrum.ext hwu)
    (ArtinGaloisProofs.decLayer.ram_one' hM₀ hlay.2.1 h u hu _ hPu)
    (ArtinGaloisProofs.decLayer.inertia_one' hM₀ _ hne φ hφ hφM) e hover
  exact ⟨w₀, e.up i, e, fun a => he.alg a, ⟨hwu, hover⟩, hd.1, hd.2, fun _ => rfl⟩
