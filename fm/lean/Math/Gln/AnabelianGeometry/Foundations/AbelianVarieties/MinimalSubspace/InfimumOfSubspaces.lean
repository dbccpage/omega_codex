import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.SubmoduleInfOfIntersection

theorem sInf_of_meet {F V : Type} [Field F] [AddCommGroup V] [Module F V] (P : Submodule F V → Prop)
    (hmeet : ∀ N N', P N → P N' → P (N ⊓ N')) (hex : ∃ N, P N ∧ Module.Finite F N) :
    P (sInf {N | P N}) ∧ Module.Finite F (sInf {N | P N} : Submodule F V) := by
  have hne : ∃ d, ∃ N, P N ∧ Module.Finite F N ∧ Module.finrank F N = d := by
    obtain ⟨N, hN, hf⟩ := hex; exact ⟨_, N, hN, hf, rfl⟩
  obtain ⟨M, hM, hMf, hMd⟩ := Nat.find_spec hne
  have hmin : ∀ N, P N → M ≤ N := by
    intro N hN
    have hP := hmeet M N hM hN
    have hle : M ⊓ N ≤ M := inf_le_left
    have hf : Module.Finite F (M ⊓ N : Submodule F V) := Submodule.finiteDimensional_of_le hle
    have hd : Module.finrank F M ≤ Module.finrank F (M ⊓ N : Submodule F V) := by
      rw [hMd]; exact Nat.find_min' hne ⟨_, hP, hf, rfl⟩
    have heq : M ⊓ N = M := Submodule.eq_of_le_of_finrank_le hle hd
    rw [← heq]; exact inf_le_right
  have hI : sInf {N | P N} = M := le_antisymm (sInf_le hM) (le_sInf fun N hN => hmin N hN)
  rw [hI]; exact ⟨hM, hMf⟩

end PadicSections.G.SubmoduleInfOfIntersection
