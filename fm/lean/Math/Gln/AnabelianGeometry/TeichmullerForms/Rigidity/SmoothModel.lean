import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open MulAction

variable (k : Type*) [Field k] [PerfectField k]

theorem exists_smooth_away (A : Type*) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ f : A, f ≠ 0 ∧ ∀ d, f ∣ d → Algebra.Smooth k (Localization.Away d) := by
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have : IsLocalization (⊥ : Ideal A).primeCompl (FractionRing A) := by
    rw [Ideal.primeCompl_bot]; infer_instance
  have : Algebra.IsSmoothAt k (⊥ : Ideal A) := .of_equiv <|
    (IsLocalization.algEquiv (⊥ : Ideal A).primeCompl (FractionRing A) _).restrictScalars k
  obtain ⟨f, hf, h⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal A)
  refine ⟨f, hf, ?_⟩
  rintro _ ⟨c, rfl⟩
  rw [← Algebra.basicOpen_subset_smoothLocus_iff_smooth] at h ⊢
  exact subset_trans (PrimeSpectrum.basicOpen_mul_le_left f c) h

theorem exists_smooth_stable_subalgebra {E G : Type*} [Field E] [Algebra k E] [Group G]
    [MulSemiringAction G E] [SMulCommClass G k E] (hG : ∀ y : E, (orbit G y).Finite)
    (L : IntermediateField k E) (hL : ∀ γ : G, ∀ y ∈ L, γ • y ∈ L) {s : Set E} (hs : s.Finite)
    (hsL : s ⊆ L) : ∃ B : Subalgebra k E, s ⊆ B ∧ B ≤ L.toSubalgebra ∧
      (∀ γ : G, ∀ y ∈ B, γ • y ∈ B) ∧ Algebra.Smooth k B := by
  obtain ⟨A, hsA, hAL, hA, _⟩ : ∃ A : Subalgebra k E, s ⊆ A ∧ A ≤ L.toSubalgebra ∧
      (∀ γ : G, A ≤ A.comap (MulSemiringAction.toAlgHom k E γ)) ∧ Algebra.FiniteType k A := by
    refine ⟨Algebra.adjoin k (⋃ y ∈ s, orbit G y),
      fun y hy => Algebra.subset_adjoin (Set.mem_biUnion hy (mem_orbit_self y)), ?_, fun γ => ?_,
      .adjoin_of_finite (hs.biUnion fun y _ => hG y)⟩
    all_goals refine Algebra.adjoin_le <| Set.iUnion₂_subset fun y hy => Set.range_subset_iff.2 fun δ => ?_
    · exact hL δ y (hsL hy)
    · exact Algebra.subset_adjoin (Set.mem_biUnion hy ⟨γ * δ, mul_smul γ δ y⟩)
  obtain ⟨d, hd, hdG, _⟩ : ∃ d : A, d.1 ≠ 0 ∧ (∀ γ : G, γ • d.1 = d) ∧
      Algebra.Smooth k (Localization.Away d) := by
    obtain ⟨f, hf, h⟩ := exists_smooth_away k A
    have := (hG f).fintype
    let a (z : orbit G f.1) : A := ⟨z, by obtain ⟨_, γ, rfl⟩ := z; exact hA γ f.2⟩
    refine ⟨∏ z, a z, ?_, fun γ => ?_,
      h _ (Finset.dvd_prod_of_mem a (Finset.mem_univ ⟨f, mem_orbit_self _⟩))⟩
    · simp [a, Finset.prod_eq_zero_iff, mem_orbit_iff, smul_eq_zero_iff_eq, hf]
    · rw [SubmonoidClass.coe_finsetProd, Finset.smul_prod']
      exact Fintype.prod_equiv (toPerm γ) _ _ fun _ => rfl
  let j : Localization.Away d →ₐ[k] E := IsLocalization.liftAlgHom (M := .powers d) (f := A.val) <| by
    rintro ⟨_, n, rfl⟩; exact hd.isUnit.pow n
  have hj (a : A) (m : Submonoid.powers d) : j (IsLocalization.mk' _ a m) = a / m.1.1 := by
    simp [j, IsLocalization.lift_mk', div_eq_mul_inv, IsUnit.coe_liftRight]
  refine ⟨j.range, fun y hy => ⟨_, (hj ⟨y, hsA hy⟩ 1).trans (div_one y)⟩, ?_, ?_,
    .of_equiv (AlgEquiv.ofInjective j ?_)⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨a, m, rfl⟩ := IsLocalization.exists_mk'_eq (.powers d) b
    simpa [hj] using L.div_mem (hAL a.2) (hAL m.1.2)
  · rintro γ _ ⟨b, rfl⟩
    obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (.powers d) b
    exact ⟨_, (hj ⟨_, hA γ a.2⟩ ⟨_, n, rfl⟩).trans (by simp [hj, div_eq_mul_inv, hdG])⟩
  · exact IsLocalization.injective_of_map_algebraMap_zero (M := .powers d) _ j.toRingHom <| by
      intro a ha
      simp [show a = 0 by simpa [j] using ha]

end MainClauses.AnabelianReciprocity.Forms.Rigidity
