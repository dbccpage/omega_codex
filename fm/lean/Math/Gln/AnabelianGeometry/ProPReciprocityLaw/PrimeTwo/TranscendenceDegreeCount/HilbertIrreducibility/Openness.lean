import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Lifts
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.HilbertIrreducibility.ContinuityOfRoots
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.HilbertIrreducibility.Specialisations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
open Filter Topology MvPolynomial ProP.Index Index.Specialise

theorem eventually_exists_near {K J : Type} [NormedField K] [IsAlgClosed K] [CharZero K] [Finite J] (ι : ℂ ≃+* K)
    {n : ℕ} {t : Fin n → ℂ} (ht : AlgebraicIndependent ℚ t) {φ : ℂ → ℂ} (hφ : IsSpecialisation (Set.range t) φ)
    {x : J → ℂ} (hx : ∀ j, x j ∈ hull (Set.range t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 fun i => ι (φ (t i)), ∃ ψ, IsSpecialisation (Set.range t) ψ ∧ (∀ i, ι (ψ (t i)) = s i) ∧
      ∀ j, ‖ι (ψ (x j) - φ (x j))‖ ≤ ε := by
  refine mem_iff_ultrafilter.2 fun U hU => ?_
  choose ψ hψ above using fun s : Fin n → K => exists_isSpecialisation (x := t) (y := fun i => ι.symm (s i))
    fun P h => by rw [ht.algebraicClosure.eq_zero_of_aeval_eq_zero P h, map_zero]
  simp only [RingEquiv.eq_symm_apply] at above
  let f (s) := ι.toRingHom.comp (toRingHom (hψ s))
  have hf (s c) : f s c = ι (ψ s c) := rfl
  have base (s) : (f s).comp (toIntegralClosure₃ t) = (eval s).comp (MvPolynomial.map (Rat.castHom K)) :=
    ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [hf, coe_toIntegralClosure_X, above]
  have (c : hull (Set.range t)) : ∃ b, Tendsto (f · c) U (𝓝 b) := by
    obtain ⟨P, hP, e⟩ := isIntegral_toIntegralClosure t c
    refine exists_tendsto_of_monic (f := fun s => (f s).comp (toIntegralClosure₃ t))
      (g := (f fun i => ι (φ (t i))).comp (toIntegralClosure₃ t)) (fun r => ?_) hP
      fun s => by rw [← Polynomial.hom_eval₂, e, map_zero]
    simp only [base]
    exact ((MvPolynomial.continuous_eval _).tendsto _).mono_left hU
  choose χ hχ using this
  obtain ⟨χ, rfl⟩ : ∃ χ' : hull (Set.range t) →+* K, ⇑χ' = χ :=
    ⟨.mk' (monoidHomOfTendsto χ f (tendsto_pi_nhds.2 hχ)) (addMonoidHomOfTendsto χ f (tendsto_pi_nhds.2 hχ)).map_add, rfl⟩
  obtain ⟨σ, fix, H⟩ := (isNormal_range ht).exists_conj (Set.finite_range t) (ι.symm.toRingHom.comp χ) (toRingHom hφ) <| by
    rintro ⟨_, k⟩ ⟨i, rfl⟩
    exact ι.symm_apply_eq.2 <| tendsto_nhds_unique (hχ _) <|
      (((continuous_apply i).tendsto _).mono_left hU).congr fun s => (above s i).symm
  choose mem H using H
  have lim (c) (hc : c ∈ hull (Set.range t)) : Tendsto (fun s => ι (ψ s (σ c))) U (𝓝 (ι (φ c))) :=
    (hχ ⟨_, mem ⟨c, hc⟩⟩).trans_eq (congrArg 𝓝 (ι.symm_apply_eq.1 (H ⟨c, hc⟩)))
  refine (eventually_all.2 fun j => Metric.tendsto_nhds.1 (lim _ (hx j)) ε hε).mono fun s hs =>
    ⟨fun c => ψ s (σ c), ⟨fun c hc => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_⟩, fun i => ?_, fun j => ?_⟩
  · have e (s) : ψ s (σ c) = σ c := (hψ s).1 _ (hc.algHom σ.toRingHom.toRatAlgHom)
    simpa [e, hφ.1 c hc] using lim c (mem_hull_of_isAlgebraic hc)
  · rw [map_add, (hψ s).2 _ (mem ⟨a, ha⟩) _ (mem ⟨b, hb⟩)]
  · rw [map_mul, (hψ s).3 _ (mem ⟨a, ha⟩) _ (mem ⟨b, hb⟩)]
  · simp only [fix _ ⟨i, rfl⟩, above]
  · simpa [dist_eq_norm] using (hs j).le

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
