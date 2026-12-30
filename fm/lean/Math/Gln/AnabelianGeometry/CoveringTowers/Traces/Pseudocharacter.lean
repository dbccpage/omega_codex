import Gln.AnabelianGeometry.CoveringTowers.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {C R : Type} [Group C] [CommRing R] {n : ℕ} {τ : C → R}

theorem IsPseudocharacter.of_injective [IsDomain R] {S : Type} [CommRing S] (i : R →+* S)
    (hi : Function.Injective i) (r : C →* Matrix (Fin n) (Fin n) S) (hr : ∀ c, (r c).trace = i (τ c)) :
    IsPseudocharacter n τ := by
  obtain ⟨q, hq, hqi⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hi ⊥
    (by simp [IsDomain.minimalPrimes_eq_singleton_bot])
  refine ⟨q.ResidueField, inferInstance, (algebraMap S _).comp i,
    (algebraMap S q.ResidueField).mapMatrix.toMonoidHom.comp r, ?_, fun c => ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, ← RingHom.comap_ker, Ideal.ker_algebraMap_residueField, hqi]
  · simp [← hr, Matrix.trace]

theorem IsPseudocharacter.of_forall [IsDomain R] {ι : Type} {K : ι → Type} [∀ i, CommRing (K i)]
    (φ : ∀ i, R →+* K i) (hφ : ∀ a, (∀ i, φ i a = 0) → a = 0)
    (h : ∀ i, ∃ r : C →* Matrix (Fin n) (Fin n) (K i), ∀ c, (r c).trace = φ i (τ c)) :
    IsPseudocharacter n τ := by
  choose r hr using h
  refine .of_injective (RingHom.pi φ) ((injective_iff_map_eq_zero _).2 fun a ha => hφ a (congrFun ha))
    (Matrix.piRingEquiv.symm.toMonoidHom.comp (MonoidHom.pi r)) fun c => funext fun i => ?_
  rw [Matrix.trace, Finset.sum_apply]
  exact hr i c

end MainClauses.AnabelianReciprocity.Tower
