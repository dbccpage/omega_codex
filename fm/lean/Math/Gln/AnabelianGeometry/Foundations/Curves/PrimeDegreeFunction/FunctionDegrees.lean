import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement

namespace PadicSections
namespace G

open B Polynomial

section
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem functionDegree_algEquiv (σ : E ≃ₐ[k] E) (z : E) : FunctionFieldElementDegree k E (σ z) = FunctionFieldElementDegree k E z := by
  unfold FunctionFieldElementDegree
  have h1 : IntermediateField.adjoin k ({σ z} : Set E) =
      (IntermediateField.adjoin k ({z} : Set E)).map σ.toAlgHom := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [h1]
  symm
  refine Algebra.finrank_eq_of_equiv_equiv
    (IntermediateField.equivMap (IntermediateField.adjoin k ({z} : Set E)) σ.toAlgHom).toRingEquiv
    σ.toRingEquiv ?_
  ext a
  rfl

theorem functionDegree_eq_of_adjoin_eq {z w : E}
    (h : IntermediateField.adjoin k ({z} : Set E) = IntermediateField.adjoin k ({w} : Set E)) :
    FunctionFieldElementDegree k E z = FunctionFieldElementDegree k E w := by
  unfold FunctionFieldElementDegree; rw [h]

theorem functionDegree_sub_const (z : E) (c : k) : FunctionFieldElementDegree k E (z - algebraMap k E c) = FunctionFieldElementDegree k E z := by
  apply functionDegree_eq_of_adjoin_eq
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self k z) (IntermediateField.algebraMap_mem _ c)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := IntermediateField.mem_adjoin_simple_self k (z - algebraMap k E c)
    have h2 := add_mem h (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin k ({z - algebraMap k E c} : Set E)) c)
    simpa using h2

theorem functionDegree_inv (z : E) : FunctionFieldElementDegree k E z⁻¹ = FunctionFieldElementDegree k E z := by
  apply functionDegree_eq_of_adjoin_eq
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k z)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := inv_mem (IntermediateField.mem_adjoin_simple_self k z⁻¹)
    simpa using h

theorem transcendental_of_functionDegree_ne_zero (hE : ∃ x : E, Transcendental k x) {z : E} (hz : FunctionFieldElementDegree k E z ≠ 0) :
    Transcendental k z := by
  intro halg
  obtain ⟨x, hx⟩ := hE
  have : FiniteDimensional k (IntermediateField.adjoin k ({z} : Set E)) :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have : FiniteDimensional (IntermediateField.adjoin k ({z} : Set E)) E :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hz)
  have : Module.Finite k E := Module.Finite.trans (IntermediateField.adjoin k ({z} : Set E)) E
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

theorem finrank_dvd_functionDegree_algebraMap {F : Type} [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    (a : F) : Module.finrank F E ∣ FunctionFieldElementDegree k E (algebraMap F E a) := by
  unfold FunctionFieldElementDegree
  set R := (IsScalarTower.toAlgHom k F E).fieldRange
  have hle : IntermediateField.adjoin k ({algebraMap F E a} : Set E) ≤ R := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨a, rfl⟩
  have h := IntermediateField.relfinrank_mul_finrank_top hle
  have h2 : Module.finrank F E = Module.finrank R E := by
    refine Algebra.finrank_eq_of_equiv_equiv
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F E)).toRingEquiv (RingEquiv.refl E) ?_
    ext b
    rfl
  rw [h2, ← h]
  exact Dvd.intro_left _ rfl

theorem mem_adjoin_of_prime_degree_of_adjoin_ne_top {z w : E} {m : ℕ} (hz : FunctionFieldElementDegree k E z = m) (hw : FunctionFieldElementDegree k E w = m)
    (hm : m.Prime) (hK : IntermediateField.adjoin k ({z, w} : Set E) ≠ ⊤) :
    w ∈ IntermediateField.adjoin k ({z} : Set E) ∧ z ∈ IntermediateField.adjoin k ({w} : Set E) := by
  set K := IntermediateField.adjoin k ({z, w} : Set E)
  have hzK : IntermediateField.adjoin k ({z} : Set E) ≤ K :=
    IntermediateField.adjoin.mono _ _ _ (by simp)
  have h1 := IntermediateField.relfinrank_mul_finrank_top hzK
  unfold FunctionFieldElementDegree at hz hw
  rw [hz] at h1
  have hKE : Module.finrank K E ≠ 1 := by
    intro h
    apply hK
    have h3 := IntermediateField.relfinrank_top_right K
    rw [h] at h3
    exact top_le_iff.1 (IntermediateField.relfinrank_eq_one_iff.1 h3)
  have h4 : (IntermediateField.adjoin k ({z} : Set E)).relfinrank K = 1 := by
    rcases (Nat.prime_mul_iff.1 (h1 ▸ hm)) with ⟨_, h5⟩ | ⟨_, h5⟩
    · exact absurd h5 hKE
    · exact h5
  rw [IntermediateField.relfinrank_eq_one_iff] at h4
  have hwz : w ∈ IntermediateField.adjoin k ({z} : Set E) :=
    h4 (IntermediateField.subset_adjoin k _ (by simp))
  refine ⟨hwz, ?_⟩
  have hle : IntermediateField.adjoin k ({w} : Set E) ≤ IntermediateField.adjoin k ({z} : Set E) := by
    rw [IntermediateField.adjoin_simple_le_iff]; exact hwz
  have h6 := IntermediateField.relfinrank_mul_finrank_top hle
  rw [hz, hw] at h6
  have h7 : (IntermediateField.adjoin k ({w} : Set E)).relfinrank
      (IntermediateField.adjoin k ({z} : Set E)) = 1 := by
    have := hm.pos
    nlinarith [h6]
  rw [IntermediateField.relfinrank_eq_one_iff] at h7
  exact h7 (IntermediateField.mem_adjoin_simple_self k z)

end

end G
end PadicSections
