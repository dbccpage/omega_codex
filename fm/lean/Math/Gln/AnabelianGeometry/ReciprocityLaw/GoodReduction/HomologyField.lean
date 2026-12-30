import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Homology
open IntermediateField

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]

theorem range_eq_setOf_isAlgebraic {Ω : Type} [Field Ω] [Algebra k Ω] (j : κ →ₐ[k] Ω) :
    Set.range j = {x | IsAlgebraic k x} := by
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  algebraize [j.toRingHom]
  refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic y).algHom j
  · exact minpoly.mem_range_of_degree_eq_one κ x (IsAlgClosed.degree_eq_one_of_irreducible κ
      (minpoly.irreducible (IsAlgebraic.isIntegral hx).tower_top))

variable (C : FieldCurve k)

section adjoin
variable [Algebra κ C.Ω] [IsScalarTower k κ C.Ω] {E : IntermediateField κ C.Ω}

theorem trdeg_eq_one (h : C.F ≤ E.restrictScalars k) : Algebra.trdeg κ E = 1 := by
  have hΩ : Algebra.trdeg k C.Ω = 1 := by
    rw [← trdeg_add_eq k C.F, C.trdeg, trdeg_eq_zero, add_zero]
  have hE : Algebra.trdeg k E = 1 := le_antisymm
    (hΩ ▸ trdeg_le_of_injective (E.val.restrictScalars k) Subtype.val_injective)
    (C.trdeg ▸ trdeg_le_of_injective (inclusion h) (inclusion_injective h))
  rwa [← trdeg_add_eq k κ, trdeg_eq_zero (A := κ), zero_add] at hE

theorem apply_mem_adjoin (s : C.Ω ≃ₐ[C.F] C.Ω) {x : C.Ω} (hx : x ∈ adjoin κ (C.F : Set C.Ω)) :
    s x ∈ adjoin κ (C.F : Set C.Ω) := by
  induction hx using adjoin_induction with
  | mem x hx => exact subset_adjoin _ _ ((s.commutes ⟨x, hx⟩ : s x = x).symm ▸ hx)
  | algebraMap c =>
    obtain ⟨d, hd⟩ := (range_eq_setOf_isAlgebraic (IsScalarTower.toAlgHom k κ C.Ω)).superset
      ((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap.algHom (s.restrictScalars k).toAlgHom)
    exact Set.mem_of_eq_of_mem hd.symm (IntermediateField.algebraMap_mem _ d)
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

omit [IsAlgClosure k κ] in
theorem exists_generators : ∃ J : Finset (adjoin κ (C.F : Set C.Ω)),
    adjoin κ (J : Set (adjoin κ (C.F : Set C.Ω))) = ⊤ ∧ ∀ z ∈ J, z.1 ∈ C.F := by
  obtain ⟨S, hS⟩ := C.fg
  have hSF : (S : Set C.Ω) ⊆ C.F := hS ▸ subset_adjoin k _
  refine ⟨S.preimage Subtype.val Subtype.val_injective.injOn, lift_injective _ ?_,
    fun z hz => hSF (Finset.mem_preimage.1 hz)⟩
  rw [lift_adjoin, lift_top, Finset.coe_preimage,
    Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, subset_adjoin _ _ (hSF hx)⟩, rfl⟩]
  refine le_antisymm (adjoin.mono _ _ _ hSF) (adjoin_le_iff.2 ?_)
  change C.F ≤ (adjoin κ (S : Set C.Ω)).restrictScalars k
  exact hS.ge.trans (adjoin_le_iff.2 (subset_adjoin κ _))

end adjoin

theorem exists_geometricField [CharZero k] (j : κ →ₐ[k] C.Ω) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (i : F →+* C.Ω) (J : Finset F),
      IsGeometricField C κ i ∧ IsForm k κ J ∧ ∀ σ : κ ≃ₐ[k] κ,
        ∃ (s : C.Ω ≃ₐ[C.F] C.Ω) (t : RingAut F),
          (∀ y, j (σ y) = s (j y)) ∧ Lifts J σ t ∧ ∀ z, i (t z) = s (i z) := by
  algebraize [j.toRingHom]
  obtain ⟨J, hJ, hJF⟩ := exists_generators (κ := κ) C
  have hlift (σ : κ ≃ₐ[k] κ) : ∃ (s : C.Ω ≃ₐ[C.F] C.Ω) (t : RingAut (adjoin κ (C.F : Set C.Ω))),
      (∀ y, j (σ y) = s (j y)) ∧ Lifts J σ t ∧ ∀ z, (t z).1 = s z.1 := by
    obtain ⟨s, hs⟩ := C.exists_lift j σ
    exact ⟨s, s.toRingEquiv.restrict _ _ fun x =>
      ⟨apply_mem_adjoin C s, fun h => by simpa using apply_mem_adjoin C s.symm h⟩, hs,
      ⟨fun c => Subtype.ext (hs c).symm, fun z hz => Subtype.ext (s.commutes ⟨z, hJF z hz⟩)⟩,
      fun _ => rfl⟩
  refine ⟨adjoin κ (C.F : Set C.Ω), inferInstance, inferInstance, algebraMap _ _, J,
    ⟨range_eq_setOf_isAlgebraic j, ?_⟩,
    ⟨⟨⟨J, hJ⟩, trdeg_eq_one C (subset_adjoin κ _)⟩, hJ, fun σ => ?_⟩, hlift⟩
  · rw [← range_eq_setOf_isAlgebraic j, Set.union_comm]
    exact Subfield.fieldRange_subtype (adjoin κ (C.F : Set C.Ω)).toSubfield
  · obtain ⟨_, t, _, ht, _⟩ := hlift σ
    exact ⟨t, ht⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Homology
