import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE IntermediateField

variable {K : Type} [Field K]

theorem exists_finite_normal_fixing_le_of_isOpen (H : Subgroup (GK K)) (hO : IsOpen (H : Set (GK K))) :
    ∃ E : IntermediateField K (Cl K), FiniteDimensional K E ∧ Normal K E ∧
      ∀ s : GK K, (∀ x ∈ E, s x = x) → s ∈ H := by
  have hn : (H : Set (GK K)) ∈ nhds (1 : GK K) := hO.mem_nhds H.one_mem
  obtain ⟨E, hE0, hEn, hsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (Cl K) _).1 hn
  refine ⟨E, hE0, hEn, fun s hs => hsub ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  exact hs

theorem fixes_of_fixes_inf_separableClosure₃ {p : ℕ} (hp : p.Prime) [CharP K p] (E : IntermediateField K (Cl K))
    (s : GK K) (hs : ∀ x ∈ E ⊓ separableClosure K (Cl K), s x = x) : ∀ x ∈ E, s x = x := by
  intro x hx
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  haveI : ExpChar (separableClosure K (Cl K)) p := by
    haveI : CharP (separableClosure K (Cl K)) p :=
      charP_of_injective_algebraMap (algebraMap K (separableClosure K (Cl K))).injective p
    exact ExpChar.prime hp
  obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure K (Cl K)) p x
  have hxm : x ^ p ^ m ∈ E ⊓ separableClosure K (Cl K) := by
    refine IntermediateField.mem_inf.2 ⟨pow_mem hx (p ^ m), ?_⟩
    rw [← hy]
    exact y.2
  have h1 := hs _ hxm
  rw [map_pow] at h1
  have h2 : iterateFrobenius (Cl K) p m (s x) = iterateFrobenius (Cl K) p m x := by
    rw [iterateFrobenius_def, iterateFrobenius_def]; exact h1
  exact (iterateFrobenius (Cl K) p m).injective h2

end FunctionFieldLFunctionRoots
end G
end PadicSections
