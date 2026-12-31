import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.ArchimedeanComponents
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicAdmissibilityWeights
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.Aut ArtinGaloisProofs.ParameterInductionRestriction ArchimedeanWeilGroup
open LocalCorrespondence (lf)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def HasConjugateParameters₂ (ψ : AutomorphicRepresentation.Fam F n) : Prop :=
  ∀ τ P, HasComplexParameter₂ (ψ.inf τ) P → HasComplexParameter₂ (ψ.inf ((starRingEnd ℂ).comp τ)) (P.map fun c => (-c.1, c.2))

theorem atEmbedding_conj {k : CharactersWithLocalConditions.Fld} [NumberField k] (φ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) (ht : ¬ (InfinitePlace.mk t).IsReal) :
    AdmissibleField.In.atEm φ ((starRingEnd ℂ).comp t) = AdmissibleField.In.cjC (AdmissibleField.In.atEm φ t) := by
  have hne : (starRingEnd ℂ).comp t ≠ t := fun q => ht (InfinitePlace.isReal_mk_iff.2 q)
  have hm : InfinitePlace.mk ((starRingEnd ℂ).comp t) = InfinitePlace.mk t := InfinitePlace.mk_conjugate_eq t
  have key : ∀ (w : InfinitePlace k) (hw : w = InfinitePlace.mk t) (h : ¬ w.IsReal),
      φ.co ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ = φ.co ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 ht⟩ := by
    intro w hw h; subst hw; rfl
  unfold AdmissibleField.In.atEm
  have ht2 : ¬ (InfinitePlace.mk ((starRingEnd ℂ).comp t)).IsReal := by rw [hm]; exact ht
  rw [dif_neg ht2, dif_neg ht, key _ hm ht2, congrArg InfinitePlace.embedding hm]
  rcases InfinitePlace.embedding_mk_eq t with q | q
  · rw [if_pos q.symm, if_neg]
    rw [q]; exact hne
  · have hq : (InfinitePlace.mk t).embedding = (starRingEnd ℂ).comp t := q
    rw [if_pos hq.symm, if_neg (fun h => hne (hq.symm.trans h.symm))]
    simp [AdmissibleField.In.cjC, Multiset.map_map]

theorem cc_real {ψ : AutomorphicRepresentation.Fam F n} {τ : F →+* ℂ} (hr : ComplexEmbedding.IsReal τ) (hR : ∃ Q, HasRealParameter₂ (ψ.inf τ) Q)
    {P : Multiset (ℤ × ℂ)} (hP : HasComplexParameter₂ (ψ.inf τ) P) : HasComplexParameter₂ (ψ.inf ((starRingEnd ℂ).comp τ)) (P.map fun c => (-c.1, c.2)) := by
  have e : (starRingEnd ℂ).comp τ = τ := hr
  obtain ⟨Q, b', l', u', e', j, hj, -⟩ := hR
  obtain ⟨b, l, u, hW, rfl⟩ := hP
  have hs := ArtinGaloisProofs.ParameterInductionRestriction.weights_conj_stable_real_place hW j (Units.ext hj)
  rw [e, ArtinGaloisProofs.ParameterInductionRestriction.sum_single]
  exact ⟨b, l, u, hW, hs.trans (ArtinGaloisProofs.ParameterInductionRestriction.sum_single _ _).symm⟩

theorem wt_p {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {P : Multiset (ℤ × ℂ)} (hP : HasComplexParameter₂ a P) :
    ∃ b l u, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u ∧ P = Finset.univ.val.map fun i => (l i, u i) := by
  obtain ⟨b, l, u, hW, rfl⟩ := hP
  exact ⟨b, l, u, hW, ArtinGaloisProofs.ParameterInductionRestriction.sum_single _ _⟩

theorem hasConjugateParameters_of_cuspidal (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (π : AutomorphicRepresentation.Rep F n) (hπ : π.Cuspidal) (ψ : AutomorphicRepresentation.Fam F n) (hR : π.Rec r ψ) : HasConjugateParameters₂ ψ := by
  intro τ P hP
  by_cases hr : ComplexEmbedding.IsReal τ
  · exact cc_real hr (exists_realParameter_of_recAt (hR.2 τ) hr) hP
  obtain ⟨k, _, ⟨s⟩⟩ := L2.models.1 F
  obtain ⟨π', hLk⟩ := (L2.liftC a ε r hL k F s n).1 π hπ
  have hFP := (hLk.rc ψ).1 hR
  have hiff : ∀ t : F →+* ℂ, ComplexEmbedding.IsReal (t.comp s.toRingHom) ↔ ComplexEmbedding.IsReal t := by
    intro t
    refine ⟨fun h => ?_, fun h => h.comp _⟩
    have := h.comp s.symm.toRingHom
    rwa [RingHom.comp_assoc, show s.toRingHom.comp s.symm.toRingHom = RingHom.id F from by ext; simp,
      RingHom.comp_id] at this
  have hat : ∀ (t : F →+* ℂ) (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) l u, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (ψ.inf t) b l u →
      AdmissibleField.In.atEm (AutomorphicRepComparison.famC π') (t.comp s.toRingHom) = Finset.univ.val.map fun i => (l i, u i) := fun t b l u hW =>
    ((L2.auxiliaryHypotheses₃.di.ex k F t (t.comp s.toRingHom) n (AutomorphicRepComparison.famC π') (by rw [InfinitePlace.isReal_mk_iff, hiff])).2
      (ψ.inf t) (hFP.2 t)).2.2 b l u hW
  obtain ⟨b, l, u, hW, rfl⟩ := wt_p hP
  obtain ⟨b', l', u', hW'⟩ := wt_of_recAt (hR.2 ((starRingEnd ℂ).comp τ))
  have e1 := hat _ b' l' u' hW'
  rw [RingHom.comp_assoc, atEmbedding_conj _ _ (by rw [InfinitePlace.isReal_mk_iff, hiff]; exact hr), hat τ b l u hW] at e1
  have := exC hW'
  rw [← e1] at this
  exact this

variable {r : ℕ} {m : Fin r → ℕ}

theorem cc_sum (ψ : AutomorphicRepresentation.Fam F n) (P : AutomorphicRepresentation.Rep F n) (hR : ∀ τ, P.RecAt τ (ψ.inf τ)) (φ : ∀ i, AutomorphicRepresentation.Fam F (m i))
    (π : ∀ i, AutomorphicRepresentation.Rep F (m i)) (hi : ∀ i τ, (π i).RecAt τ ((φ i).inf τ))
    (he : ∀ τ, Nonempty ((ψ.inf τ).Equiv (Representation.directSum fun i => (φ i).inf τ)))
    (hc : ∀ i, HasConjugateParameters₂ (φ i)) : HasConjugateParameters₂ ψ := by
  intro τ Q hQ
  by_cases hr : ComplexEmbedding.IsReal τ
  · exact cc_real hr (exists_realParameter_of_recAt (hR τ) hr) hQ
  have hr' : ¬ ComplexEmbedding.IsReal ((starRingEnd ℂ).comp τ) := fun h => hr (ComplexEmbedding.isReal_conjugate_iff.1 h)
  choose b l u hW using fun i => wt_of_recAt (hi i τ)
  let Qi : Fin r → Multiset (ℤ × ℂ) := fun i => Finset.univ.val.map fun j => (l i j, u i j)
  have h1 : ∀ i, HasComplexParameter₂ ((φ i).inf τ) (Qi i) := fun i => exC (hW i)
  obtain ⟨e⟩ := he τ
  obtain ⟨e'⟩ := he ((starRingEnd ℂ).comp τ)
  have hs : Cls (Representation.directSum fun i => (φ i).inf τ) (trC (∑ i, Qi i)) := by
    rw [traceComplex_sum]; exact ArchimedeanWeilGroup.WeilRepClassProperties.cls_sum _ _ fun i => class_traceComplex_of_isC hr (h1 i)
  have hs' : Cls (Representation.directSum fun i => (φ i).inf ((starRingEnd ℂ).comp τ))
      (trC (∑ i, (Qi i).map fun c => (-c.1, c.2))) := by
    rw [traceComplex_sum]; exact ArchimedeanWeilGroup.WeilRepClassProperties.cls_sum _ _ fun i => class_traceComplex_of_isC hr' (hc i τ _ (h1 i))
  have eQ : Q = ∑ i, Qi i := (equiv_iff_C (class_traceComplex_of_isC hr hQ) hs).1 ⟨e⟩
  obtain ⟨b', l', u', hW'⟩ := wt_of_recAt (hR ((starRingEnd ℂ).comp τ))
  have eQ' := (equiv_iff_C (class_traceComplex_of_isC hr' (exC hW')) hs').1 ⟨e'⟩
  have := exC hW'
  rw [eQ'] at this
  rw [eQ]
  convert this using 1
  exact ArtinGaloisProofs.ParameterInductionRestriction.cjC_sum₂ _

theorem inf_sum (ψ : AutomorphicRepresentation.Fam F n) (φ : ∀ i, AutomorphicRepresentation.Fam F (m i)) (θ : Fam F) (θi : Fin r → Fam F) (h : n = θ.n)
    (hh : ∀ i, m i = (θi i).n) (hX : IsSameParameterFamily θ (h ▸ ψ)) (hXi : ∀ i, IsSameParameterFamily (θi i) (hh i ▸ φ i))
    (he : ∀ τ, Nonempty ((ψ.inf τ).Equiv (Representation.directSum fun i => (φ i).inf τ))) :
    (∀ w hw, θ.re w hw = ∑ i, (θi i).re w hw) ∧ ∀ w hw, θ.co w hw = ∑ i, (θi i).co w hw := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨e⟩ := he w.embedding
    refine (equiv_iff_R (re_of (InfinitePlace.mk_embedding w) hw) ((family_archimedean_classes h hX).1 w hw) ?_).1 ⟨e⟩
    rw [traceReal_sum]
    exact ArchimedeanWeilGroup.WeilRepClassProperties.cls_sum _ _ fun i => (family_archimedean_classes (hh i) (hXi i)).1 w hw
  · obtain ⟨e⟩ := he w.embedding
    refine (equiv_iff_C ((family_archimedean_classes h hX).2 w hw) ?_).1 ⟨e⟩
    rw [traceComplex_sum]
    exact ArchimedeanWeilGroup.WeilRepClassProperties.cls_sum _ _ fun i => (family_archimedean_classes (hh i) (hXi i)).2 w hw

end ArtinGaloisProofs.CyclicAdmissibilityWeights
