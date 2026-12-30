import Gln.Functoriality.Statements.ArchimedeanParameters.SumsTensorsSymmetricPowers
open NumberField Complex Representation
open scoped Classical Quaternion
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.ArchRestrictionDictionary
open AutomorphicRepresentationsGL (incl restrictRealParameterToComplex)
open AdmissibleField.In (atEm ResInf)
open ComplexEmbedding (conjugate)
open ArchTensorSymmetricDictionary
section
variable {k k' : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField k']
theorem atEm_conj (h5 : W5) (φ : TotallyRealAndCMFunctoriality.Fam k) (u : k →+* ℂ) : atEm φ (conjugate u) = cjC (atEm φ u) := by
  by_cases h : (InfinitePlace.mk u).IsReal
  · have e : conjugate u = u := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 h)
    rw [e, atEm, dif_pos h]
    exact (h5.2.2.2.2.2.2.2.2.2.2.2.2.1 _).symm
  · have hw := InfinitePlace.not_isReal_iff_isComplex.1 h
    have hm : InfinitePlace.mk (conjugate u) = InfinitePlace.mk u := InfinitePlace.mk_conjugate_eq u
    have hne : conjugate u ≠ u := fun e => h (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e))
    by_cases e : u = (InfinitePlace.mk u).embedding
    · rw [atEm_emb φ hw rfl e, atEmbedding_eq_conjParameter φ hw hm fun e' => hne (e'.trans e.symm)]
    · have e' : conjugate u = (InfinitePlace.mk u).embedding :=
        (InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk u)).symm).resolve_left e
      rw [atEm_emb φ hw hm e', atEmbedding_eq_conjParameter φ hw rfl e, conjParameter_involutive_apply]
theorem atEm_res (h5 : W5) (h : k ≤ k') {φ : TotallyRealAndCMFunctoriality.Fam k} {ψ : TotallyRealAndCMFunctoriality.Fam k'} (hr : ResInf h φ ψ) {t : k' →+* ℂ}
    (hn : ¬ (InfinitePlace.mk t).IsReal) : atEm ψ t = atEm φ (t.comp (incl h)) := by
  have hw := InfinitePlace.not_isReal_iff_isComplex.1 hn
  by_cases e : t = (InfinitePlace.mk t).embedding
  · rw [atEm_emb ψ hw rfl e, hr.2 ⟨_, hw⟩]
    show atEm φ ((InfinitePlace.mk t).embedding.comp (incl h)) = _
    rw [← e]
  · have e' : conjugate t = (InfinitePlace.mk t).embedding :=
      (InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk t)).symm).resolve_left e
    rw [atEmbedding_eq_conjParameter ψ hw rfl e, hr.2 ⟨_, hw⟩]
    show cjC (atEm φ ((InfinitePlace.mk t).embedding.comp (incl h))) = _
    rw [← e', show (conjugate t).comp (incl h) = conjugate (t.comp (incl h)) from rfl, atEm_conj h5, conjParameter_involutive_apply]
theorem cl_res (h5 : W5) (h : k ≤ k') {φ : TotallyRealAndCMFunctoriality.Fam k} {ψ : TotallyRealAndCMFunctoriality.Fam k'} (hr : ResInf h φ ψ) (t : k' →+* ℂ) (x : ℍˣ)
    (hx : InC x ∨ (InfinitePlace.mk t).IsReal) : cl t ψ x = cl (t.comp (incl h)) φ x := by
  by_cases hn : (InfinitePlace.mk t).IsReal
  · have e : (InfinitePlace.mk t).comap (incl h) = InfinitePlace.mk (t.comp (incl h)) := InfinitePlace.comap_mk _ _
    have hn' : (InfinitePlace.mk (t.comp (incl h))).IsReal := e ▸ hn.comap _
    rw [cl, dif_pos hn, cl, dif_pos hn', hr.1 ⟨_, hn'⟩ ⟨_, hn⟩ e]
  · have hc := hx.resolve_right hn
    rw [classFunction_eq_complexTrace _ _ hc, classFunction_eq_complexTrace _ _ hc, atEm_res h5 h hr hn]
end
end ArchimedeanWeilGroup.ArchRestrictionDictionary
namespace ArchimedeanWeilGroup
open ArchTensorSymmetricDictionary ArchRestrictionDictionary in
theorem iRes (h : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) : AutomorphicRepComparison.ArchimedeanRestrictionCompat := by
  intro f k _ _ F K _ _ _ _ _ hl s σ hc n φ ψ φ' ψ' h1 h2 h3 τ
  have e : (τ.comp σ.toRingHom).comp (AutomorphicRepresentationsGL.incl hl) = (τ.comp (algebraMap F K)).comp s.toRingHom := by
    ext a
    simp [hc]
  have ca := (inf_iff _ _).1 (h1.2 (τ.comp (algebraMap F K)))
  have cb := (inf_iff _ _).1 (h2.2 τ)
  rw [← e] at ca
  have cc := (h.w4a F (τ.comp (algebraMap F K)) _ _ _ ca).2.2.2.1 K τ (ArchimedeanLanglandsParameter.W_le rfl)
  have cd := (h.w4a K τ _ _ _ cc).1 (cl (τ.comp σ.toRingHom) ψ') fun x hx => (cl_res h.w5 hl h3 _ x (by
    by_cases hr : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal
    · exact .inr hr
    · exact .inl (WeilGroupStructure.inC_of_not_isRealEmbedding (fun r => hr ((re_iff τ σ).2 r)) ⟨x, hx⟩))).symm
  exact h.w2 K τ _ _ _ _ _ cb cd
end ArchimedeanWeilGroup
end
