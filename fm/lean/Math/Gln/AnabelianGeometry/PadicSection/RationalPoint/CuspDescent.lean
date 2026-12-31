import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Cusp
open IntermediateField

theorem finiteDimensional_of_lifts {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
    [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [CharZero K] [Algebra.IsAlgebraic K L]
    [Algebra.IsAlgebraic L Ω] [IsAlgClosed Ω] (C : Set Ω) {A : Set Ω} (hA : A.Finite)
    (hlift : ∀ σ : Ω ≃ₐ[K] Ω, ∃ τ : Ω ≃ₐ[L] Ω, ∀ c ∈ C, σ (τ c) = c)
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C, σ c = c) → (∀ a ∈ A, σ a = a) →
      ∀ y : L, σ (algebraMap L Ω y) = algebraMap L Ω y) : FiniteDimensional K L := by
  have : IsAlgClosure K Ω := ⟨inferInstance, .trans K L Ω⟩
  let L' := (IsScalarTower.toAlgHom K L Ω).fieldRange
  have := hA.to_subtype
  have : FiniteDimensional K (adjoin K A) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have := Subgroup.quotient_finite_of_isOpen _ (adjoin K A).fixingSubgroup_isOpen
  have hrep (q : (Ω ≃ₐ[K] Ω) ⧸ L'.fixingSubgroup) : ∃ σ : Ω ≃ₐ[K] Ω, ↑σ = q ∧ ∀ c ∈ C, σ c = c := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨τ, hτ⟩ := hlift σ
    refine ⟨σ * τ.restrictScalars K, QuotientGroup.mk_mul_of_mem _ ?_, hτ⟩
    rintro ⟨_, y, rfl⟩
    exact τ.commutes y
  choose σ hσ hC using hrep
  have : Finite ((Ω ≃ₐ[K] Ω) ⧸ L'.fixingSubgroup) :=
    .of_injective (fun q => (σ q : (Ω ≃ₐ[K] Ω) ⧸ (adjoin K A).fixingSubgroup)) fun q q' h => by
      refine (hσ q).symm.trans (.trans (QuotientGroup.eq.2 ?_) (hσ q'))
      rintro ⟨_, y, rfl⟩
      exact hfix ((σ q)⁻¹ * σ q')
        (fun c hc => (σ q).symm_apply_eq.2 ((hC q' c hc).trans (hC q c hc).symm))
        (fun a ha => QuotientGroup.eq.1 h ⟨a, subset_adjoin K A ha⟩) y
  have : FiniteDimensional K L' := .of_finrank_pos (by
    rw [finrank_eq_fixingSubgroup_index]
    exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  let u : L ≃ₐ[K] L' := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L Ω)
  exact u.symm.toLinearEquiv.finiteDimensional

theorem essFiniteType_of_lifts {k K L : Type} (M Ω : Type) [Field k] [CharZero k] [Field K] [Field L]
    [Field M] [Field Ω] [Algebra k K] [Algebra k L] [Algebra k Ω] [Algebra K M] [Algebra K Ω]
    [Algebra L M] [Algebra L Ω] [Algebra M Ω] [IsScalarTower k K Ω] [IsScalarTower k L Ω]
    [IsScalarTower K M Ω] [IsScalarTower L M Ω] [Normal k K] [Algebra.EssFiniteType K M]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] (htr : Algebra.trdeg k Ω < Cardinal.aleph0)
    (hlift : ∀ σ : K ≃ₐ[k] K, ∃ τ : Ω ≃ₐ[L] Ω, ∀ c, τ (algebraMap K Ω c) = algebraMap K Ω (σ c)) :
    Algebra.EssFiniteType k L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  have : Finite s := Cardinal.lt_aleph0_iff_finite.1 (hs.cardinalMk_eq_trdeg.trans_lt
    ((trdeg_le_of_injective (IsScalarTower.toAlgHom k L Ω) (algebraMap L Ω).injective).trans_lt htr))
  obtain ⟨L₀, _, _⟩ : ∃ L₀ : IntermediateField k L,
      Algebra.IsAlgebraic L₀ L ∧ Algebra.EssFiniteType k L₀ := ⟨_, hs.isAlgebraic_field,
    IntermediateField.essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_range _))⟩
  obtain ⟨A, hA⟩ := fg_top K M
  have : FiniteDimensional L₀ L := by
    refine finiteDimensional_of_lifts (Set.range (algebraMap K Ω))
      (A.finite_toSet.image (algebraMap M Ω)) (fun σ => ?_) fun σ hK hfix y => ?_
    · obtain ⟨τ, hτ⟩ := hlift ((σ.symm.restrictScalars k).restrictNormal K)
      refine ⟨τ, Set.forall_mem_range.2 fun c => ?_⟩
      rw [hτ, AlgEquiv.restrictNormal_commutes]
      exact σ.apply_symm_apply _
    · have hy : algebraMap L M y ∈ adjoin K (A : Set M) := hA ▸ mem_top
      rw [IsScalarTower.algebraMap_apply L M Ω]
      refine RingHom.eqOn_field_closure (f := (σ : Ω →+* Ω).comp (algebraMap M Ω)) ?_ hy
      rintro z (⟨c, rfl⟩ | hz)
      · exact hK _ ⟨c, IsScalarTower.algebraMap_apply K M Ω c⟩
      · exact hfix _ ⟨z, hz, rfl⟩
  exact .comp k L₀ L

theorem essFiniteType_and_trdeg (K M : Type) [Field K] [Field M] [Algebra (RatFunc K) M]
    [FiniteDimensional (RatFunc K) M] [Algebra K M] [IsScalarTower K (RatFunc K) M] :
    Algebra.EssFiniteType K M ∧ Algebra.trdeg K M = 1 := by
  have := Algebra.EssFiniteType.of_isLocalization (RatFunc K) (nonZeroDivisors (Polynomial K))
  have := Algebra.EssFiniteType.comp K (Polynomial K) (RatFunc K)
  have := IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors (Polynomial K))
  refine ⟨.comp K (RatFunc K) M, ?_⟩
  rw [← trdeg_add_eq K (RatFunc K), ← trdeg_add_eq K (Polynomial K), Polynomial.trdeg_of_isDomain,
    trdeg_eq_zero, trdeg_eq_zero, add_zero, add_zero]

end MainClauses.AnabelianReciprocity.PadicSection.Point.Cusp
