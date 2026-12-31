import Gln.Functoriality.Statements.ArchimedeanParameters.InductionLemmas
open NumberField Complex Representation
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.IndFinal
open AdmissibleField.In (atEm IndInf)
open AutomorphicRepresentationsGL (RP CP restrictRealParameterToComplex weilInductionComplexReal incl)
open InfinitePlace (mk)
open ComplexEmbedding (conjugate)
open ArchimedeanWeilGroup.IndInfty
section reindex
variable {f k : CharactersWithLocalConditions.Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F]
  [Field K] [NumberField K] [Algebra F K] (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
  (hc : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) (τ : F →+* ℂ)
  (t : {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ} → K →+* ℂ)
  (ht : ∀ w, (t w).comp (algebraMap F K) = τ) (hm : ∀ w, mk (t w) = w.1)
include hc ht in
theorem comp_eq (w) : ((t w).comp σ.toRingHom).comp (incl h) = τ.comp s.toRingHom := by
  ext a
  change t w (σ (incl h a)) = τ (s a)
  rw [hc]
  exact congrArg (fun g : F →+* ℂ => g (s a)) (ht w)
include hm in
theorem mk_inj (a b) (e : mk ((t a).comp σ.toRingHom) = mk ((t b).comp σ.toRingHom)) : a = b := by
  refine Subtype.ext ?_
  rw [← hm a, ← hm b]
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨y, rfl⟩ := σ.surjective x
  exact DFunLike.congr_fun e y
include hc ht hm in
theorem sum_real (φ : TotallyRealAndCMFunctoriality.Fam k) [Fintype {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ}] :
    ∑ w, plR φ (mk ((t w).comp σ.toRingHom)) =
      ∑ w : InfinitePlace k with w.comap (incl h) = mk (τ.comp s.toRingHom), plR φ w := by
  refine Finset.sum_bij (fun w _ => mk ((t w).comp σ.toRingHom)) ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [InfinitePlace.comap_mk, comp_eq h s σ hc τ t ht]
  · intro a _ b _ e
    exact mk_inj σ τ t hm a b e
  · intro w' hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have h0 : (w'.comap σ.symm.toRingHom).comap (algebraMap F K) = mk τ := by
      refine DFunLike.ext _ _ fun x => ?_
      obtain ⟨a, rfl⟩ := s.surjective x
      have e1 : σ.symm (algebraMap F K (s a)) = incl h a := by rw [← hc, σ.symm_apply_apply]
      have e2 := DFunLike.congr_fun hw a
      change w' (σ.symm (algebraMap F K (s a))) = ‖τ (s a)‖
      rw [e1]
      exact e2
    refine ⟨⟨_, h0⟩, Finset.mem_univ _, ?_⟩
    refine DFunLike.ext _ _ fun x => ?_
    have e3 := DFunLike.congr_fun (hm ⟨_, h0⟩) (σ x)
    change ‖t ⟨_, h0⟩ (σ x)‖ = w' x
    refine e3.trans ?_
    change w' (σ.symm (σ x)) = w' x
    rw [σ.symm_apply_apply]
  · intro w _
    rfl
include hc ht hm in
theorem sum_atEmbedding_complex_fiber (φ : TotallyRealAndCMFunctoriality.Fam k) (hτ : ¬ ComplexEmbedding.IsReal τ)
    [Fintype {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ}] :
    ∑ w, atEm φ ((t w).comp σ.toRingHom) =
      ∑ u : k →+* ℂ with u.comp (incl h) = τ.comp s.toRingHom, atEm φ u := by
  refine Finset.sum_bij (fun w _ => (t w).comp σ.toRingHom) ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact comp_eq h s σ hc τ t ht w
  · intro a _ b _ e
    exact mk_inj σ τ t hm a b (congrArg InfinitePlace.mk e)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hT : (u.comp σ.symm.toRingHom).comp (algebraMap F K) = τ := by
      ext x
      obtain ⟨a, rfl⟩ := s.surjective x
      have e1 : σ.symm (algebraMap F K (s a)) = incl h a := by rw [← hc, σ.symm_apply_apply]
      change u (σ.symm (algebraMap F K (s a))) = τ (s a)
      rw [e1]
      exact DFunLike.congr_fun hu a
    have h0 : (mk (u.comp σ.symm.toRingHom)).comap (algebraMap F K) = mk τ := by
      rw [InfinitePlace.comap_mk, hT]
    have e2 : t ⟨_, h0⟩ = u.comp σ.symm.toRingHom := by
      rcases InfinitePlace.mk_eq_iff.1 (hm ⟨_, h0⟩) with q | q
      · exact q
      · exfalso
        apply hτ
        rw [ComplexEmbedding.isReal_iff]
        have e4 := ht ⟨_, h0⟩
        have hT' := hT
        rw [← q] at hT'
        ext x
        have e5 := DFunLike.congr_fun hT' x
        have e6 := DFunLike.congr_fun e4 x
        change (starRingEnd ℂ) (t ⟨_, h0⟩ (algebraMap F K x)) = τ x at e5
        change t ⟨_, h0⟩ (algebraMap F K x) = τ x at e6
        rw [e6] at e5
        exact e5
    refine ⟨⟨_, h0⟩, Finset.mem_univ _, ?_⟩
    change (t ⟨_, h0⟩).comp σ.toRingHom = u
    rw [e2]
    ext x
    change u (σ.symm (σ x)) = u x
    rw [σ.symm_apply_apply]
  · intro w _
    rfl
end reindex
end ArchimedeanWeilGroup.IndFinal
namespace ArchimedeanWeilGroup
open ArchimedeanWeilGroup.IndInfty ArchimedeanWeilGroup.IndFinal
open InfinitePlace (mk)
theorem iInd (h : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) : AutomorphicRepComparison.ArchimedeanInductionCompat := by
  intro f k _ _ F K _ _ _ _ _ hfk s σ hc n l φ ψ φ' ψ' hφ hψ hI τ t ht hm
  letI : Fintype {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ} := Fintype.ofFinite _
  have h5 := h.w5
  by_cases hτ : ComplexEmbedding.IsReal τ
  · have hr : (mk (τ.comp s.toRingHom)).IsReal := (real_comp s τ).2 hτ
    have hcψ := (hψ.2 τ).1 hr
    have hw : ∀ w, Cls (Representation.coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (ht w))) (φ.inf (t w)))
        (trR (plR φ' (mk ((t w).comp σ.toRingHom)))) := by
      intro w
      by_cases hw : ComplexEmbedding.IsReal (t w)
      · have hr' := (real_comp σ (t w)).2 hw
        have := (hφ.2 (t w)).1 hr'
        have e : plR φ' (mk ((t w).comp σ.toRingHom)) = φ'.re ⟨_, hr'⟩ := dif_pos hr'
        rw [e]
        exact ((h.w4b F τ K (t w) _ n (φ.inf (t w))).1 _ this (Or.inl hw))
      · have hr' : ¬ (mk ((t w).comp σ.toRingHom)).IsReal := fun q => hw ((real_comp σ (t w)).1 q)
        have := (hφ.2 (t w)).2 hr'
        rw [← weilInduction_atEmbedding h5 φ' _ hr']
        exact (h.w4b F τ K (t w) _ n (φ.inf (t w))).2 _ hτ hw this
    have hsum := h.w4s F τ _ _ _ _ hw
    have e : ∑ w, trR (plR φ' (mk ((t w).comp σ.toRingHom))) = trR (ψ'.re ⟨_, hr⟩) := by
      rw [hI.1 ⟨_, hr⟩, sum_real_add_sum_weilInduction_eq, ← sum_real hfk s σ hc τ t ht hm, realTrace_finset_sum h5]
    rw [e] at hsum
    exact h.w2 F τ _ (ψ.inf τ) _ _ _ hcψ hsum
  · have hr : ¬ (mk (τ.comp s.toRingHom)).IsReal := fun q => hτ ((real_comp s τ).1 q)
    have hcψ := (hψ.2 τ).2 hr
    have hw : ∀ w, Cls (Representation.coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (ht w))) (φ.inf (t w)))
        (trC (AdmissibleField.In.atEm φ' ((t w).comp σ.toRingHom))) := by
      intro w
      have hr' : ¬ (mk ((t w).comp σ.toRingHom)).IsReal := by
        intro q
        apply hτ
        have hq := (real_comp σ (t w)).1 q
        rw [← ht w]
        exact hq.comp _
      exact (h.w4b F τ K (t w) _ n (φ.inf (t w))).1 _ ((hφ.2 (t w)).2 hr') (Or.inr hτ)
    have hsum := h.w4s F τ _ _ _ _ hw
    have e : ∑ w, trC (AdmissibleField.In.atEm φ' ((t w).comp σ.toRingHom)) = trC (AdmissibleField.In.atEm ψ' (τ.comp s.toRingHom)) := by
      rw [atEm_ind hfk φ' ψ' hI _ hr, ← sum_atEmbedding_complex_fiber hfk s σ hc τ t ht hm φ' hτ, complexTrace_finset_sum h5]
    rw [e] at hsum
    exact h.w2 F τ _ (ψ.inf τ) _ _ _ hcψ hsum
end ArchimedeanWeilGroup
end
