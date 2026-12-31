import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace StableNormalSubgroups

open HE

variable {K : Type} [Field K]

theorem stable_normal (E : IntermediateField K (Cl K)) (h : ∀ g : GK K, ∀ x ∈ E, g x ∈ E) :
    E.fixingSubgroup.Normal := by
  constructor
  intro n hn g
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
  intro x hx
  have := hn (g⁻¹ x) (h g⁻¹ x hx)
  change g (n (g.symm x)) = x
  change n (g.symm x) = g.symm x at this
  rw [this, AlgEquiv.apply_symm_apply]

theorem stable_of_normal (E : IntermediateField K (Cl K)) [Normal K E] (g : GK K) {x : Cl K}
    (hx : x ∈ E) : g x ∈ E := by
  have := (IntermediateField.normal_iff_forall_map_le' (K := E)).mp inferInstance g
  exact this ⟨x, hx, rfl⟩

def cF (q : ℕ) : IntermediateField K (Cl K) :=
  IntermediateField.adjoin K ((Polynomial.X ^ q - Polynomial.X : Polynomial K).rootSet (Cl K))

theorem mem_cF_of_pow_eq_self {q : ℕ} (hq : 2 ≤ q) {y : Cl K} (hy : y ^ q = y) : y ∈ cF (K := K) q := by
  apply IntermediateField.subset_adjoin
  rw [Polynomial.mem_rootSet]
  refine ⟨?_, ?_⟩
  · exact FiniteField.X_pow_card_sub_X_ne_zero K (by omega)
  · simp [hy]

theorem cF_galois_stable (q : ℕ) (g : GK K) {x : Cl K} (hx : x ∈ cF (K := K) q) :
    g x ∈ cF (K := K) q := by
  have h1 : g x ∈ (cF (K := K) q).map (g : Cl K →ₐ[K] Cl K) := ⟨x, hx, rfl⟩
  rw [cF, IntermediateField.adjoin_map] at h1
  refine IntermediateField.adjoin.mono _ _ _ ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  rw [Polynomial.mem_rootSet] at hy ⊢
  refine ⟨hy.1, ?_⟩
  rw [Polynomial.aeval_algHom_apply, hy.2, map_zero]

theorem finiteDimensional_cF (q : ℕ) : FiniteDimensional K (cF (K := K) q) := by
  apply IntermediateField.finiteDimensional_adjoin
  intro x hx
  rw [Polynomial.mem_rootSet] at hx
  exact (show IsAlgebraic K x from ⟨_, hx.1, hx.2⟩).isIntegral

theorem inter_open_normal (E1 E2 : IntermediateField K (Cl K)) [FiniteDimensional K E1]
    [FiniteDimensional K E2] (h1 : ∀ g : GK K, ∀ x ∈ E1, g x ∈ E1)
    (h2 : ∀ g : GK K, ∀ x ∈ E2, g x ∈ E2) :
    IsOpen ((E1.fixingSubgroup ⊓ E2.fixingSubgroup : Subgroup (GK K)) : Set (GK K)) ∧
      (E1.fixingSubgroup ⊓ E2.fixingSubgroup : Subgroup (GK K)).Normal := by
  refine ⟨?_, ?_⟩
  · rw [Subgroup.coe_inf]
    exact (IntermediateField.fixingSubgroup_isOpen E1).inter
      (IntermediateField.fixingSubgroup_isOpen E2)
  · have := stable_normal E1 h1
    have := stable_normal E2 h2
    infer_instance

end StableNormalSubgroups
end G
end PadicSections
