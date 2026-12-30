import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InertiaSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical

theorem ex_core {k Ω ι κ : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (g : RingAut k)
    (v : ι → Ω) (v' : κ → Ω) (e : ι ≃ κ) (hv : IsTranscendenceBasis k v) (hv' : IsTranscendenceBasis k v') :
    ∃ γ : RingAut Ω, (∀ i, γ (v i) = v' (e i)) ∧ ∀ c, γ (algebraMap k Ω c) = algebraMap k Ω (g c) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v' hv'
  let f : MvPolynomial ι k ≃+* MvPolynomial κ k :=
    (MvPolynomial.mapEquiv ι g).trans (MvPolynomial.renameEquiv k e).toRingEquiv
  let E : Algebra.adjoin k (Set.range v) ≃+* Algebra.adjoin k (Set.range v') :=
    (hv.1.aevalEquiv.symm.toRingEquiv.trans f).trans hv'.1.aevalEquiv.toRingEquiv
  have key : ∀ P : MvPolynomial ι k,
      IsAlgClosure.equivOfEquiv Ω Ω E (MvPolynomial.aeval v P) = MvPolynomial.aeval v' (f P) := by
    intro P
    rw [← hv.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap,
      ← hv'.1.algebraMap_aevalEquiv]
    simp [E]
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω E, fun i => ?_, fun c => ?_⟩
  · simpa [f] using key (MvPolynomial.X i)
  · simpa [f] using key (MvPolynomial.C c)

theorem ex_basis {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (w : Ω) (hw : Transcendental k w) :
    ∃ t : Set Ω, w ∈ t ∧ IsTranscendenceBasis k ((↑) : t → Ω) := by
  have h : AlgebraicIndepOn k id ({w} : Set Ω) :=
    algebraicIndependent_unique_type_iff.2 (by simpa using hw)
  obtain ⟨t, h1, h2⟩ := exists_isTranscendenceBasis_superset h
  exact ⟨t, h1 rfl, h2⟩

theorem ex_holds : SubfieldMapExtension := by
  intro k Ω _ _ _ _ g
  refine ⟨?_, fun w w' hw hw' => ?_⟩
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k Ω
    obtain ⟨γ, -, h⟩ := ex_core g _ _ (Equiv.refl s) hs hs
    exact ⟨γ, h⟩
  · obtain ⟨s, hws, hs⟩ := ex_basis w hw
    obtain ⟨t, hwt, ht⟩ := ex_basis w' hw'
    obtain ⟨e⟩ := Cardinal.eq.1 (hs.cardinalMk_eq_trdeg.trans ht.cardinalMk_eq_trdeg.symm)
    obtain ⟨γ, h1, h⟩ := ex_core g _ _ (e.trans (Equiv.swap (e ⟨w, hws⟩) ⟨w', hwt⟩)) hs ht
    exact ⟨γ, by simpa using h1 ⟨w, hws⟩, h⟩

theorem ex_inst : ∃ γ : RingAut (AlgebraicClosure (RatFunc ℂ)),
    γ (algebraMap (RatFunc ℂ) _ RatFunc.X) = algebraMap (RatFunc ℂ) _ RatFunc.X ^ 2 ∧
      ∀ c : ℂ, γ (algebraMap ℂ _ c) = algebraMap ℂ _ (starRingAut c) := by
  have h : Transcendental ℂ (algebraMap (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ)) RatFunc.X) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc ℂ) _).injective).2 RatFunc.transcendental_X
  exact (ex_holds ℂ _ starRingAut).2 _ _ h (h.pow two_pos)

end ProPGrothendieck.AbsoluteGenusZero
