import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem abelianSimpleLengthQuotient_of_comap_of_map (abelian_simple_quotient_comap : HilbertianFields.AbelianSimpleQuotientComap) (psh : HilbertianFields.GeneralizedDerivedSubgroupMap) : HilbertianFields.AbelianSimpleLengthQuotient := by
  intro G H _ _ _ φ n sj h
  have e : ∀ B : Subgroup G, generalizedDerivedSubgroup (B.map φ) = (generalizedDerivedSubgroup B).map φ := fun B => le_antisymm (psh G H φ B) (le_sInf fun U u => Subgroup.map_le_iff_le_comap.2
    ((sInf_le (s := {U | IsAbelianSimpleQuotient B U}) (a := B ⊓ U.comap φ) (abelian_simple_quotient_comap G H φ B _ U le_rfl (fun b hb u hu => mul_mem (mul_mem hb hu) (inv_mem hb)) u)).trans inf_le_right))
  have f : ∀ (n : ℕ) (B : Subgroup G), generalizedDerivedSubgroup^[n] (B.map φ) = (generalizedDerivedSubgroup^[n] B).map φ := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun B => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e, ih]
  rw [AbelianSimpleLengthLE, ← Subgroup.map_top_of_surjective φ sj, f, show generalizedDerivedSubgroup^[n] (⊤ : Subgroup G) = ⊥ from h, Subgroup.map_bot]
end HilbertianFields.HilbertianProofs
