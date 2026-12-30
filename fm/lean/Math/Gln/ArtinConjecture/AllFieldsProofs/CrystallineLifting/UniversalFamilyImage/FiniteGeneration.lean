import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Padic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalPQuotientGenerators
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem exists_hom {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) {K : Subgroup P} (hK : K ≠ ⊤) :
    ∃ q : P →* Multiplicative (ZMod p), (∀ x ∈ K, q x = 1) ∧ ∃ x, q x ≠ 1 := by
  have hp : p.Prime := Fact.out
  have := hP.isNilpotent
  have nc : NormalizerCondition P := Group.normalizerCondition_of_isNilpotent
  obtain ⟨M, hM, hKM⟩ := (eq_top_or_exists_le_coatom K).resolve_left hK
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M nc hM
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ M := by
    by_contra h
    push Not at h
    exact hM.1 (eq_top_iff.2 fun x _ => h x)
  have : Nontrivial (P ⧸ M) := ⟨⟨(x₀ : P ⧸ M), 1, fun e => hx₀ ((QuotientGroup.eq_one_iff _).1 e)⟩⟩
  have hQ : IsPGroup p (P ⧸ M) := hP.to_quotient M
  obtain ⟨j, hj, hcard⟩ := hQ.nontrivial_iff_card.1 ‹_›
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p (hcard ▸ dvd_pow_self p hj.ne')
  have top : Subgroup.zpowers y = ⊤ := by
    have h1 : M ≤ (Subgroup.zpowers y).comap (QuotientGroup.mk' M) := fun x hx => by
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]; exact one_mem _
    rcases h1.eq_or_lt with h | h
    · exfalso
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective M y
      have : z ∈ M := h ▸ Subgroup.mem_comap.2 (Subgroup.mem_zpowers _)
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 this, orderOf_one] at hy
      exact hp.ne_one hy.symm
    · refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective M z
      exact (eq_top_iff.1 (hM.2 _ h)) (Subgroup.mem_top z)
  have hc : Nat.card (P ⧸ M) = p := by
    rw [← Subgroup.card_top (G := P ⧸ M), ← top, Nat.card_zpowers, hy]
  let eq : (P ⧸ M) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hc (by simp)
  refine ⟨eq.toMonoidHom.comp (QuotientGroup.mk' M), fun x hx => ?_, x₀, fun h => ?_⟩
  · simp [(QuotientGroup.eq_one_iff x).2 (hKM hx)]
  · exact hx₀ ((QuotientGroup.eq_one_iff x₀).1 (eq.injective (by simpa using h)))

theorem exists_gen (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] :
    ∃ T : Finset 𝒦.fixingSubgroup, ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q →
      ∀ φ : 𝒦.fixingSubgroup →* Q, (∀ᶠ g in 𝓝 1, φ g = 1) →
        ∀ s, φ s ∈ Submonoid.closure (φ '' ↑T) := by
  classical
  have hp : p.Prime := Fact.out
  have hH := 𝒦.fixingSubgroup_isOpen
  let τ : LocEuler.Act 𝒦.fixingSubgroup (ZMod p) := LocEuler.Act.triv _ _
  have ok : τ.Ok p := ⟨inferInstance, ⟨1, fun m => by simp⟩, Eventually.of_forall fun _ _ => rfl⟩
  have fin : Finite (LocEuler.Z τ) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [LocEuler.card_Z_padic hH ok]
    exact mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') AddSubgroup.index_ne_zero_of_finite
  have := Fintype.ofFinite (LocEuler.Z τ)
  have sel : ∀ c : LocEuler.Z τ, ∃ s, (∃ t, c.1 t ≠ 0) → c.1 s ≠ 0 := fun c => by
    by_cases h : ∃ t, c.1 t ≠ 0
    · obtain ⟨t, ht⟩ := h; exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose S hS using sel
  refine ⟨Finset.univ.image S, fun Q _ _ hQ φ hφ s => ?_⟩
  by_contra hs
  let f := φ.rangeRestrict
  let K : Subgroup φ.range := Subgroup.closure (f '' ↑(Finset.univ.image S))
  have hK : K ≠ ⊤ := fun h => hs <| by
    have h1 : f s ∈ K := h ▸ Subgroup.mem_top _
    have h2 : φ s ∈ Subgroup.closure (φ '' ↑(Finset.univ.image S)) := by
      have h3 := Subgroup.mem_map_of_mem φ.range.subtype h1
      rw [MonoidHom.map_closure, Set.image_image] at h3
      exact h3
    rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite] at h2
    exact h2
  obtain ⟨q, hq, x, hx⟩ := exists_hom (hQ.to_subgroup φ.range) hK
  let c : LocEuler.Z τ := ⟨fun g => Multiplicative.toAdd (q (f g)), fun a b => by simp [τ, LocEuler.Act.triv],
    hφ.mono fun g hg => by
      have : f g = 1 := Subtype.ext hg
      simp [this]⟩
  obtain ⟨g, rfl⟩ := φ.rangeRestrict_surjective x
  have h0 := hS c ⟨g, fun h => hx (by simpa [c, f] using h)⟩
  exact h0 (by
    have : q (f (S c)) = 1 := hq _ (Subgroup.subset_closure ⟨S c, by simp, rfl⟩)
    simp [c, this])

end ArtinAllFieldsProofs.LocalPQuotientGenerators
