import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerAutomorphisms.TowerStable

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem exists_restrict_ringEquiv_proLTower (l : ℕ) (S : Set (HPlace k L)) (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (hk : ∀ c : k, ∃ c' : k, f (algebraMap L A (algebraMap k L c)) = algebraMap L A (algebraMap k L c'))
    (hks : ∀ c : k, ∃ c' : k,
      f.symm (algebraMap L A (algebraMap k L c)) = algebraMap L A (algebraMap k L c'))
    (hP : ∀ V ∈ S, ∃ V' ∈ S, ∀ y z : L, f (algebraMap L A y) = algebraMap L A z →
      (z ∈ V'.1 ↔ y ∈ V.1))
    (hPs : ∀ V ∈ S, ∃ V' ∈ S, ∀ y z : L, f.symm (algebraMap L A y) = algebraMap L A z →
      (z ∈ V'.1 ↔ y ∈ V.1)) :
    ∃ g : twT k L A l S ≃+* twT k L A l S, ∀ x : twT k L A l S, (g x : A) = f x := by
  have hfss : ∀ y : L, ∃ y' : L, f.symm.symm (algebraMap L A y) = algebraMap L A y' := by
    simpa only [RingEquiv.symm_symm] using hf
  have h1 := ringEquiv_apply_mem_tower l S f hf hfs hk hP
  have h2 := ringEquiv_apply_mem_tower l S f.symm hfs hfss hks hPs
  refine ⟨{ toFun := fun x => ⟨f x, h1 x x.2⟩
            invFun := fun x => ⟨f.symm x, h2 x x.2⟩
            left_inv := fun x => by ext; simp
            right_inv := fun x => by ext; simp
            map_mul' := fun x y => by ext; simp
            map_add' := fun x y => by ext; simp }, fun x => rfl⟩

end G
end PadicSections
