import Gln.ForMathlib.Field.Embedding
import Gln.ForMathlib.Field.Transcendence.AlgebraicIndependent

open Cardinal

theorem Algebra.EssFiniteType.countable (k L : Type) [Field k] [Field L] [Algebra k L]
    [Countable k] [Algebra.EssFiniteType k L] : Countable L := by
  obtain ⟨s, top⟩ := IntermediateField.fg_top k L
  have card_le : #(IntermediateField.adjoin k (s : Set L)) ≤ ℵ₀ :=
    (IntermediateField.cardinalMk_adjoin_le k _).trans (by simp)
  rwa [top, IntermediateField.topEquiv.cardinal_eq, mk_le_aleph0_iff] at card_le

instance Algebra.IsAlgebraic.countable_of_rat (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Countable K :=
  Algebra.IsAlgebraic.countable ℚ K

namespace Complex

instance uncountable : Uncountable ℂ := ofReal_injective.uncountable

theorem exists_ringHom_injective_of_mk_le_continuum {A : Type} [CommRing A] [IsDomain A]
    [CharZero A] (card_le : #A ≤ 𝔠) : ∃ j : A →+* ℂ, Function.Injective j := by
  have injective := IsFractionRing.injective A (FractionRing A)
  obtain ⟨j⟩ : Nonempty (FractionRing A →ₐ[ℚ] ℂ) := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (FractionRing A)
    apply nonempty_algHom_of_trdeg_le
    rw [Algebra.trdeg_eq_cardinalMk_of_uncountable ℚ ℂ, ← hs.cardinalMk_eq_trdeg]
    exact (mk_set_le s).trans (by simpa [mk_complex] using card_le)
  exact ⟨j.toRingHom.comp (algebraMap _ _), j.injective.comp injective⟩

theorem nonempty_ringHom_of_countable (K : Type) [Field K] [Countable K] [CharZero K] :
    Nonempty (K →+* ℂ) :=
  (exists_ringHom_injective_of_mk_le_continuum (mk_le_aleph0.trans aleph0_le_continuum)).nonempty

theorem exists_ringEquiv_apply_eq {K : Type*} [Field K] [Countable K] (ι ι' : K →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x :=
  IsAlgClosed.exists_ringEquiv_apply_eq_of_ker_eq rfl (Ideal.ext (by simp))

def cmNumbers : Subfield ℂ where
  carrier := {a | ∀ σ : ℂ ≃+* ℂ, σ (star a) = star (σ a)}
  mul_mem' ha hb σ := by simp only [star_mul', map_mul, ha σ, hb σ]
  one_mem' σ := by simp
  add_mem' ha hb σ := by simp only [star_add, map_add, ha σ, hb σ]
  zero_mem' σ := by simp
  neg_mem' ha σ := by simp only [star_neg, map_neg, ha σ]
  inv_mem' a ha σ := by simp only [star_inv₀, map_inv₀, ha σ]

variable {k : Type*} [Field k] [Algebra k ℂ] {z : ℂ}

theorem isAlgebraic_of_countable_conjugates {C : Set ℂ} (countable : C.Countable)
    (conjugates : ∀ σ : Gal(ℂ/k), σ z ∈ C) : IsAlgebraic k z := by
  by_contra hz
  have cover : Set.univ ⊆ C ∪ (z + ·) ⁻¹' C := fun w _ ↦ by
    by_cases hw : IsAlgebraic k w
    · obtain ⟨σ, moves : σ z = z + w⟩ := Transcendental.exists_algEquiv_apply_eq_add hz hw
      exact .inr (by simpa [moves] using conjugates σ)
    · obtain ⟨σ, moves : σ z = w⟩ := Transcendental.exists_algEquiv_apply_eq hz hw
      exact .inl (by simpa [moves] using conjugates σ)
  have translate : ((z + ·) ⁻¹' C).Countable := countable.preimage (add_right_injective z)
  exact not_countable_complex ((countable.union translate).mono cover)

theorem mem_range_algebraMap_of_forall_algEquiv (hz : ∀ σ : ℂ ≃ₐ[k] ℂ, σ z = z) :
    z ∈ Set.range (algebraMap k ℂ) := by
  have : CharZero k := (algebraMap k ℂ).charZero
  exact IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv hz

instance instIsInvariantAlgEquiv : Algebra.IsInvariant k ℂ Gal(ℂ/k) := ⟨fun _ ↦ mem_range_algebraMap_of_forall_algEquiv⟩

theorem mem_range_of_forall_ringEquiv_eq {K : Type*} [Field K] (ι : K →+* ℂ) {z : ℂ}
    (hz : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) : z ∈ ι.range :=
  let := ι.toAlgebra
  mem_range_algebraMap_of_forall_algEquiv (k := K) fun σ ↦ hz σ σ.commutes

instance instIsInvariantRatRingEquiv : Algebra.IsInvariant ℚ ℂ (ℂ ≃+* ℂ) :=
  ⟨fun _ fixed ↦ mem_range_of_forall_ringEquiv_eq (algebraMap ℚ ℂ) fun σ _ ↦ fixed σ⟩

variable (k) in
theorem index_range_toRingAut [CharZero k] :
    (MulSemiringAction.toRingAut Gal(ℂ/k) ℂ).range.index = Module.finrank ℚ k := by
  let e := (algebraMap k ℂ).toRatAlgHom
  rw [e.equivFieldRange.toLinearEquiv.finrank_eq,
    e.fieldRange.finrank_eq_index_fixingSubgroup (ℂ ≃+* ℂ)]
  refine congrArg _ (le_antisymm ?_ fun σ fixes ↦ ⟨.ofRingEquiv fun a ↦ fixes ⟨_, a, rfl⟩, rfl⟩)
  rintro _ ⟨g, rfl⟩ ⟨_, a, rfl⟩
  exact g.commutes a

instance finiteIndex_range_toRingAut [NumberField k] :
    (MulSemiringAction.toRingAut Gal(ℂ/k) ℂ).range.FiniteIndex :=
  ⟨(index_range_toRingAut k).trans_ne Module.finrank_pos.ne'⟩

theorem forall_div_mem_iff_ringEquiv_comp_eq_smul {α : Type*} (k : IntermediateField ℚ ℂ)
    (v : α → ℂ) :
    (∀ c c', v c / v c' ∈ k) ↔ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ κ : ℂ, σ ∘ v = κ • v := by
  refine ⟨fun mem σ fixes ↦ ?_, fun proportional c c' ↦ ?_⟩
  · obtain rfl | v_ne := eq_or_ne v 0
    · simp
    obtain ⟨c₀, ne_zero⟩ : ∃ c₀, v c₀ ≠ 0 := Function.ne_iff.1 v_ne
    refine ⟨σ (v c₀) / v c₀, funext fun c ↦ ?_⟩
    have ratio : σ (v c) / σ (v c₀) = v c / v c₀ := by simpa using fixes _ (mem c c₀)
    rwa [div_eq_iff ((map_ne_zero σ).2 ne_zero), div_mul_comm] at ratio
  · obtain ⟨a, ha⟩ : v c / v c' ∈ (algebraMap k ℂ).range := by
      refine mem_range_of_forall_ringEquiv_eq _ fun σ fixes ↦ ?_
      obtain ⟨κ, map_eq⟩ := proportional σ fun a ha ↦ fixes ⟨a, ha⟩
      have scales (i) : σ (v i) = κ * v i := congrFun map_eq i
      obtain rfl | ne_zero := eq_or_ne κ 0
      · simp [show v c = 0 by simpa using scales c]
      · rw [map_div₀, scales, scales, mul_div_mul_left _ _ ne_zero]
    exact ha ▸ a.2

end Complex
