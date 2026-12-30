import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.InverseLimit

namespace PadicSections
namespace G
namespace RootsOfUnityStabilizer

variable {E : Type} [Field E]

theorem stab_normal {r : ℕ} [NeZero r] {ζ : HE.Cl E} (hζ : IsPrimitiveRoot ζ r) :
    (MulAction.stabilizer (HE.GK E) ζ).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hn ⊢
  have h1 : (g⁻¹ ζ) ^ r = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hi, map_pow, hn, hi, ← AlgEquiv.mul_apply,
    mul_inv_cancel, AlgEquiv.one_apply]

theorem stab_open (ζ : HE.Cl E) :
    IsOpen (MulAction.stabilizer (HE.GK E) ζ : Set (HE.GK E)) := by
  let F := IntermediateField.adjoin E ({ζ} : Set (HE.Cl E))
  have : FiniteDimensional E F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := E) ζ)
  refine Subgroup.isOpen_mono (H₁ := F.fixingSubgroup) ?_ F.fixingSubgroup_isOpen
  intro σ hσ
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
  exact (IntermediateField.mem_fixingSubgroup_iff F σ).1 hσ ζ
    (IntermediateField.mem_adjoin_simple_self E ζ)

theorem stab_index {r : ℕ} (hr : r.Prime) {ζ : HE.Cl E} (hζ : IsPrimitiveRoot ζ r) :
    0 < (MulAction.stabilizer (HE.GK E) ζ).index ∧
      (MulAction.stabilizer (HE.GK E) ζ).index < r := by
  rw [MulAction.index_stabilizer]
  have hsub : MulAction.orbit (HE.GK E) ζ ⊆ ↑(primitiveRoots r (HE.Cl E)) := by
    rintro _ ⟨σ, rfl⟩
    rw [Finset.mem_coe, mem_primitiveRoots hr.pos]
    show IsPrimitiveRoot (σ • ζ) r
    rw [AlgEquiv.smul_def]
    exact hζ.map_of_injective σ.injective
  have hfin : (↑(primitiveRoots r (HE.Cl E)) : Set (HE.Cl E)).Finite := Finset.finite_toSet _
  refine ⟨(Set.ncard_pos (hfin.subset hsub)).2 ⟨ζ, MulAction.mem_orbit_self ζ⟩, ?_⟩
  have h1 := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hζ.card_primitiveRoots, Nat.totient_prime hr] at h1
  have := hr.pos
  omega

end RootsOfUnityStabilizer
end G
end PadicSections
