import Gln.Functoriality.Statements.ArchimedeanParameters.LocalStatements
open NumberField Complex Representation
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.IndInfty
open AdmissibleField.In (atEm IndInf)
open AutomorphicRepresentationsGL (RP CP restrictRealParameterToComplex weilInductionComplexReal incl)
open InfinitePlace (mk)
open ComplexEmbedding (conjugate)
section basic
theorem real_comp {F K : Type} [Field F] [Field K] (σ : F ≃+* K) (τ : K →+* ℂ) :
    (mk (τ.comp σ.toRingHom)).IsReal ↔ ComplexEmbedding.IsReal τ := by
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro e
    ext x
    obtain ⟨y, rfl⟩ := σ.surjective x
    exact congrArg (fun g : F →+* ℂ => g y) e
  · intro e
    ext x
    exact congrArg (fun g : K →+* ℂ => g (σ x)) e
theorem not_real_of_comp {F K : Type} [Field F] [Field K] (g : F →+* K) (u : K →+* ℂ)
    (h : ¬ (mk (u.comp g)).IsReal) : ¬ (mk u).IsReal := by
  rw [InfinitePlace.isReal_mk_iff] at h ⊢
  exact fun hu => h (hu.comp g)
theorem conjParameter_conjParameter₂ (φ : ComplexParameter₄) : AdmissibleField.In.cjC (AdmissibleField.In.cjC φ) = φ := by
  simp [AdmissibleField.In.cjC, Multiset.map_map]
theorem conjParameter_finset_sum {ι : Type} (S : Finset ι) (a : ι → ComplexParameter₄) :
    AdmissibleField.In.cjC (∑ i ∈ S, a i) = ∑ i ∈ S, AdmissibleField.In.cjC (a i) := by
  induction S using Finset.induction_on with
  | empty => simp [AdmissibleField.In.cjC]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp [AdmissibleField.In.cjC, Multiset.map_add]
theorem realTrace_finset_sum (h5 : W5) {ι : Type} (S : Finset ι) (a : ι → RealParameter₃) :
    trR (∑ i ∈ S, a i) = ∑ i ∈ S, trR (a i) := by
  induction S using Finset.induction_on with
  | empty => simpa using h5.2.2.2.2.2.2.1
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h5.2.2.2.2.1, ih]
theorem complexTrace_finset_sum (h5 : W5) {ι : Type} (S : Finset ι) (a : ι → ComplexParameter₄) :
    trC (∑ i ∈ S, a i) = ∑ i ∈ S, trC (a i) := by
  induction S using Finset.induction_on with
  | empty => simpa using h5.2.2.2.2.2.2.2.1
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h5.2.2.2.2.2.1, ih]
end basic
section fam
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem atEm_pos (φ : TotallyRealAndCMFunctoriality.Fam k) (u : k →+* ℂ) (hu : ¬ (mk u).IsReal) (e : u = (mk u).embedding) :
    atEm φ u = φ.co ⟨mk u, InfinitePlace.not_isReal_iff_isComplex.1 hu⟩ := by
  unfold atEm
  rw [dif_neg hu, if_pos e]
theorem atEm_neg (φ : TotallyRealAndCMFunctoriality.Fam k) (u : k →+* ℂ) (hu : ¬ (mk u).IsReal) (e : ¬ u = (mk u).embedding) :
    atEm φ u = AdmissibleField.In.cjC (φ.co ⟨mk u, InfinitePlace.not_isReal_iff_isComplex.1 hu⟩) := by
  unfold atEm
  rw [dif_neg hu, if_neg e]
theorem atEm_conj (φ : TotallyRealAndCMFunctoriality.Fam k) (u : k →+* ℂ) (hu : ¬ (mk u).IsReal) :
    atEm φ (conjugate u) = AdmissibleField.In.cjC (atEm φ u) := by
  have hu' : ¬ (mk (conjugate u)).IsReal := by rwa [InfinitePlace.mk_conjugate_eq]
  have hne : conjugate u ≠ u := fun e =>
    hu (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e))
  have hs : (⟨mk (conjugate u), InfinitePlace.not_isReal_iff_isComplex.1 hu'⟩ : CP k) =
      ⟨mk u, InfinitePlace.not_isReal_iff_isComplex.1 hu⟩ := Subtype.ext (InfinitePlace.mk_conjugate_eq u)
  by_cases e : u = (mk u).embedding
  · have e2 : ¬ conjugate u = (mk (conjugate u)).embedding := by
      rw [InfinitePlace.mk_conjugate_eq, ← e]
      exact hne
    rw [atEm_neg φ _ hu' e2, atEm_pos φ _ hu e, hs]
  · have e2 : conjugate u = (mk (conjugate u)).embedding := by
      rw [InfinitePlace.mk_conjugate_eq]
      rcases InfinitePlace.embedding_mk_eq u with h | h
      · exact absurd h.symm e
      · exact h.symm
    rw [atEm_pos φ _ hu' e2, atEm_neg φ _ hu e, hs, conjParameter_conjParameter₂]
def plR (φ : TotallyRealAndCMFunctoriality.Fam k) (w : InfinitePlace k) : RealParameter₃ :=
  if hw : w.IsReal then φ.re ⟨w, hw⟩ else weilInductionComplexReal (φ.co ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 hw⟩)
theorem weilInduction_atEmbedding (h5 : W5) (φ : TotallyRealAndCMFunctoriality.Fam k) (u : k →+* ℂ) (hu : ¬ (mk u).IsReal) :
    weilInductionComplexReal (atEm φ u) = plR φ (mk u) := by
  have hj : ∀ a, weilInductionComplexReal (AdmissibleField.In.cjC a) = weilInductionComplexReal a := h5.2.2.2.2.2.2.2.2.2.2.2.1
  unfold plR
  rw [dif_neg hu]
  by_cases e : u = (mk u).embedding
  · rw [atEm_pos φ u hu e]
  · rw [atEm_neg φ u hu e, hj]
variable {f : CharactersWithLocalConditions.Fld} [NumberField f]
theorem sum_real_add_sum_weilInduction_eq (h : f ≤ k) (φ : TotallyRealAndCMFunctoriality.Fam k) (v : InfinitePlace f) :
    (∑ w : RP k with w.1.comap (incl h) = v, φ.re w) + (∑ w : CP k with w.1.comap (incl h) = v, weilInductionComplexReal (φ.co w)) =
      ∑ w : InfinitePlace k with w.comap (incl h) = v, plR φ w := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun w : InfinitePlace k => w.comap (incl h) = v)
    (fun w => w.IsReal)]
  congr 1
  · refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ ?_
    · intro w hw
      simpa [w.2] using hw
    · intro a _ b _ e
      exact Subtype.ext e
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨w, hw.2⟩, by simpa using hw.1, rfl⟩
    · intro w _
      simp [plR, w.2]
  · refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hw, InfinitePlace.not_isReal_iff_isComplex.2 w.2⟩
    · intro a _ b _ e
      exact Subtype.ext e
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨w, InfinitePlace.not_isReal_iff_isComplex.1 hw.2⟩, by simpa using hw.1, rfl⟩
    · intro w _
      have := InfinitePlace.not_isReal_iff_isComplex.2 w.2
      simp [plR, this]
theorem atEm_ind (h : f ≤ k) (φ : TotallyRealAndCMFunctoriality.Fam k) (ψ : TotallyRealAndCMFunctoriality.Fam f) (hI : IndInf h φ ψ) (e : f →+* ℂ)
    (he : ¬ (mk e).IsReal) : atEm ψ e = ∑ u : k →+* ℂ with u.comp (incl h) = e, atEm φ u := by
  have hc := InfinitePlace.not_isReal_iff_isComplex.1 he
  have h2 := hI.2 ⟨mk e, hc⟩
  dsimp only at h2
  by_cases e0 : e = (mk e).embedding
  · rw [atEm_pos ψ e he e0, h2, ← e0]
  · have e1 : conjugate (mk e).embedding = e := by
      rcases InfinitePlace.embedding_mk_eq e with q | q
      · exact absurd q.symm e0
      · rw [q]
        exact star_star e
    have e3 : (mk e).embedding = conjugate e := (star_star _).symm.trans (congrArg conjugate e1)
    rw [atEm_neg ψ e he e0, h2, conjParameter_finset_sum]
    refine Finset.sum_bij' (fun u _ => conjugate u) (fun u _ => conjugate u) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [← e1, ← hu]
      rfl
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [e3, ← hu]
      rfl
    · intro u _
      exact star_star u
    · intro u _
      exact star_star u
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu' : ¬ (mk u).IsReal := not_real_of_comp (incl h) u (by
        rw [hu, InfinitePlace.mk_embedding]
        rw [← InfinitePlace.mk_embedding (mk e)] at he; simpa using he)
      rw [atEm_conj φ u hu']
end fam
end ArchimedeanWeilGroup.IndInfty
end
