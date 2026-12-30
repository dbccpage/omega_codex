import Gln.AnabelianGeometry.Foundations.LieTheory.TraceForm.ConjugationBrackets

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Module LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem engel_exists_ne_zero_annihilated {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (I : Submodule K (Module.End K V)) (hI : ∀ a ∈ I, ∀ b ∈ I, ⁅a, b⁆ ∈ I)
    (hnil : ∀ x ∈ I, IsNilpotent x) (N : Submodule K V) (hN : ∀ x ∈ I, ∀ v ∈ N, x v ∈ N)
    (hN0 : N ≠ ⊥) : ∃ v ∈ N, v ≠ 0 ∧ ∀ x ∈ I, x v = 0 := by
  let IL : LieSubalgebra K (Module.End K V) :=
    { I with lie_mem' := fun {a b} ha hb => hI a ha b hb }
  let NL : LieSubmodule K IL V := { N with lie_mem := fun {x v} hv => hN x.1 x.2 v hv }
  have hnt : Nontrivial NL := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff N).mp hN0
    exact ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
  have hte : ∀ x : IL, LieModule.toEnd K IL V x = (x : Module.End K V) :=
    fun x => LinearMap.ext fun _ => rfl
  have hNil : LieModule.IsNilpotent IL NL := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    intro x
    obtain ⟨m, hm⟩ := hnil x.1 x.2
    refine ⟨m, LinearMap.ext fun y => Subtype.ext ?_⟩
    rw [LieSubmodule.coe_toEnd_pow, hte, hm]
    rfl
  have hmt := LieModule.nontrivial_max_triv_of_isNilpotent K IL NL
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K IL NL)
  refine ⟨(v : V), v.2, fun h => hv0 ?_, fun x hx => ?_⟩
  · apply Subtype.ext; apply Subtype.ext; exact h
  · have := (LieModule.mem_maxTrivSubmodule K IL NL v).mp hv ⟨x, hx⟩
    exact congrArg Subtype.val this

end Hzk
end G
end PadicSections
