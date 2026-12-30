import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
theorem finite_of_commuting_idempotents {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W] (S : Set (Module.End F W))
    (hi : ∀ a ∈ S, IsIdempotentElem a) (hc : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) : S.Finite := by
  let _ := Algebra.adjoinCommRingOfComm F (fun a_ ha_ b_ hb_ _ => (hc) a_ ha_ b_ hb_)
  have : IsArtinianRing (Algebra.adjoin F S) := IsArtinianRing.of_finite F _
  have : Finite (TopologicalSpace.Clopens (PrimeSpectrum (Algebra.adjoin F S))) := Finite.of_injective _ SetLike.coe_injective
  have : Finite {e : Algebra.adjoin F S // IsIdempotentElem e} := Finite.of_equiv _ PrimeSpectrum.isIdempotentElemEquivClopens.symm.toEquiv
  refine Set.Finite.subset (Set.finite_range fun e : {e : Algebra.adjoin F S // IsIdempotentElem e} => (e.1 : Module.End F W)) fun a ha => ?_
  exact ⟨⟨⟨a, Algebra.subset_adjoin ha⟩, Subtype.ext (hi a ha)⟩, rfl⟩
theorem finite_range_compatible_splittings {F W I : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W] (A B : I → Submodule F W) (hc : ∀ i, IsCompl (B i) (A i))
    (hk : ∀ i j, A i ≤ (A i ⊓ A j) ⊔ (A i ⊓ B j) ∧ B i ≤ (B i ⊓ A j) ⊔ (B i ⊓ B j)) : (Set.range fun i => (A i, B i)).Finite := by
  let P : I → Module.End F W := fun i => (B i).projection (A i) (hc i)
  have p0 : ∀ i v, v ∈ A i → P i v = 0 := fun i v h => (Submodule.projection_apply_eq_zero_iff (hc i)).2 h
  have p1 : ∀ i v, v ∈ B i → P i v = v := fun i v h => Submodule.projection_apply_of_mem_left (hc i) h
  have cm : ∀ i j, P i * P j = P j * P i := fun i j => by
    have top : (A i ⊓ A j) ⊔ (A i ⊓ B j) ⊔ ((B i ⊓ A j) ⊔ (B i ⊓ B j)) = ⊤ :=
      top_le_iff.1 ((hc i).symm.sup_eq_top.ge.trans (sup_le_sup (hk i j).1 (hk i j).2))
    have le : (⊤ : Submodule F W) ≤ LinearMap.eqLocus (P i * P j) (P j * P i) := by
      rw [← top]
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_) <;> intro v hv <;> show P i (P j v) = P j (P i v)
      · rw [p0 j v hv.2, p0 i v hv.1, map_zero, map_zero]
      · rw [p1 j v hv.2, p0 i v hv.1, map_zero]
      · rw [p0 j v hv.2, map_zero, p1 i v hv.1, p0 j v hv.2]
      · rw [p1 j v hv.2, p1 i v hv.1, p1 j v hv.2]
    exact LinearMap.ext fun v => le (Submodule.mem_top (x := v))
  have fin := finite_of_commuting_idempotents (Set.range P) (by rintro _ ⟨i, rfl⟩; exact Submodule.isIdempotentElem_projection (hc i)) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact cm i j)
  refine (fin.image fun f => (LinearMap.ker f, LinearMap.range f)).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨P i, ⟨i, rfl⟩, by simp only [P, Submodule.ker_projection, Submodule.range_projection]⟩
theorem index_ne_zero_of_finite_image {E X : Type*} [Group E] (U S : Subgroup E) (hS : S ≤ U) (hU : U.index ≠ 0) (Φ : E → X) (fin : (Φ '' U).Finite)
    (h : ∀ u ∈ U, ∀ v ∈ U, Φ u = Φ v → v⁻¹ * u ∈ S) : S.index ≠ 0 := by
  have : Finite (Φ '' (U : Set E)) := fin
  have : Finite (U ⧸ S.subgroupOf U) := Finite.of_injective (fun q => (⟨Φ q.out, q.out, q.out.2, rfl⟩ : Φ '' (U : Set E))) fun q q' e => by
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    exact Subgroup.mem_subgroupOf.2 (h _ q'.out.2 _ q.out.2 (congrArg Subtype.val e).symm)
  rw [← Subgroup.relIndex_mul_index hS]
  exact mul_ne_zero Subgroup.index_ne_zero_of_finite hU
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
