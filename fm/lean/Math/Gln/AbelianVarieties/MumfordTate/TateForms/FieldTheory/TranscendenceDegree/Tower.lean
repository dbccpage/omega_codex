import Mathlib

open IntermediateField
noncomputable section
namespace MumfordTateTateForms.LG

theorem trdeg_adjoin_add_trdeg_adjoin_eq_union {E : Type} [Field E] [CharZero E] (S T : Set E) :
    Algebra.trdeg ℚ (adjoin ℚ S) + Algebra.trdeg (adjoin ℚ S) (adjoin (adjoin ℚ S) T) = Algebra.trdeg ℚ (adjoin ℚ (S ∪ T)) := by
  have : FaithfulSMul (adjoin ℚ S) (adjoin (adjoin ℚ S) T) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (adjoin ℚ S) (adjoin (adjoin ℚ S) T)).injective
  have : FaithfulSMul ℚ (adjoin ℚ S) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℚ (adjoin ℚ S)).injective
  rw [trdeg_add_eq ℚ (adjoin ℚ S) (A := adjoin (adjoin ℚ S) T)]
  let e : (adjoin (adjoin ℚ S) T) ≃+* (adjoin ℚ (S ∪ T)) :=
    (equivOfEq (adjoin_adjoin_left ℚ S T)).toRingEquiv
  exact e.toRatAlgEquiv.trdeg_eq
theorem trdeg_adjoin_le_of_isAlgebraic_image {E E' : Type} [Field E] [Field E'] [CharZero E] [CharZero E'] (f : E →+* E') (S : Set E) (S' : Set E')
    (h : ∀ y ∈ S', IsAlgebraic (adjoin ℚ (f '' S)) y) : Algebra.trdeg ℚ (adjoin ℚ S') ≤ Algebra.trdeg ℚ (adjoin ℚ S) := by
  have h1 : Algebra.trdeg ℚ (adjoin ℚ S') ≤ Algebra.trdeg ℚ (adjoin ℚ (f '' S ∪ S')) :=
    trdeg_le_of_injective (inclusion (adjoin.mono ℚ _ _ Set.subset_union_right))
      (inclusion_injective _)
  have h2 : Algebra.trdeg (adjoin ℚ (f '' S)) (adjoin (adjoin ℚ (f '' S)) S') = 0 := by
    have := isAlgebraic_adjoin (K := adjoin ℚ (f '' S)) (S := S') fun y hy => (h y hy).isIntegral
    exact trdeg_eq_zero
  have h3 : Algebra.trdeg ℚ (adjoin ℚ (f '' S)) = Algebra.trdeg ℚ (adjoin ℚ S) := by
    rw [show adjoin ℚ (f '' S) = (adjoin ℚ S).map f.toRatAlgHom from (adjoin_map ℚ S f.toRatAlgHom).symm]
    exact (equivMap (adjoin ℚ S) f.toRatAlgHom).trdeg_eq.symm
  rw [← trdeg_adjoin_add_trdeg_adjoin_eq_union, h2, add_zero, h3] at h1
  exact h1

theorem trdeg_adjoin_tower {E : Type} [Field E] [CharZero E] (S T : Set E) :
    Algebra.trdeg ℚ (adjoin ℚ S) + Algebra.trdeg (adjoin ℚ S) (adjoin (adjoin ℚ S) T) = Algebra.trdeg ℚ (adjoin ℚ (S ∪ T)) :=
  trdeg_adjoin_add_trdeg_adjoin_eq_union S T

theorem trdeg_adjoin_singleton_of_transcendental {E : Type} [Field E] [CharZero E] (x : E) (h : Transcendental ℚ x) : Algebra.trdeg ℚ (adjoin ℚ {x}) = 1 := by
  set K := adjoin ℚ ({x} : Set E)
  let y : K := ⟨x, mem_adjoin_simple_self ℚ x⟩
  have hy : Transcendental ℚ y := (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective K E)).mp h
  have hind : AlgebraicIndependent ℚ (fun _ : Unit => y) := algebraicIndependent_unique_type_iff.mpr hy
  have htop : ∀ z : K, z ∈ adjoin ℚ (Set.range fun _ : Unit => y) := by
    intro z
    have hm : (adjoin ℚ (Set.range fun _ : Unit => y)).map K.val = K := by
      rw [adjoin_map, ← Set.range_comp]
      show adjoin ℚ (Set.range fun _ : Unit => x) = _
      rw [Set.range_const]
    rw [← comap_map K.val (adjoin ℚ (Set.range fun _ : Unit => y)), hm]
    exact z.2
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range fun _ : Unit => y)) K := by
    rw [← isAlgebraic_adjoin_iff_top]
    exact ⟨fun z => isAlgebraic_algebraMap (⟨z, htop z⟩ : adjoin ℚ (Set.range fun _ : Unit => y))⟩
  have hb : IsTranscendenceBasis ℚ (fun _ : Unit => y) :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, halg⟩
  rw [← hb.cardinalMk_eq_trdeg]
  simp

end MumfordTateTateForms.LG
