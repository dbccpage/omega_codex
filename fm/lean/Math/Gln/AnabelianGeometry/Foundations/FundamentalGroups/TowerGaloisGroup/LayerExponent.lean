import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.PowerFixesLayer

noncomputable section

namespace PadicSections
namespace G

open B

abbrev proLTowerIndex (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) : Type :=
  {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}

theorem pow_apply_eq_self_of_dvd {L T : Type} [Field L] [Field T] [Algebra L T] (g : T ≃ₐ[L] T) (y : T)
    (d n : ℕ) (hd : d ∣ n) (hy : (g ^ d) y = y) : (g ^ n) y = y := by
  obtain ⟨m, rfl⟩ := hd
  rw [pow_mul]; exact algEquiv_pow_apply_eq_of_fixed _ y hy m

theorem exists_l_pow_fixes_index_field (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (i : proLTowerIndex k L A l S) :
    ∃ b : ℕ, ∀ g : towerGaloisGroup₂ k L A l S, ∀ x : twT k L A l S, (x : A) ∈ i.1 → (g ^ (l ^ b)) x = x := by
  have hle : i.1 ≤ twT k L A l S := le_iSup (fun E : proLTowerIndex k L A l S => E.1) i
  obtain ⟨hfd, hgal, ⟨a, ha⟩, -⟩ := i.2
  let E' := IntermediateField.restrict hle
  let e := IntermediateField.restrictAlgEquiv hle
  have : FiniteDimensional L E' := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : IsGalois L E' := IsGalois.of_algEquiv e
  have hr : Module.finrank L E' = l ^ a := by rw [← e.toLinearEquiv.finrank_eq]; exact ha
  refine ⟨a, fun g x hx => ?_⟩
  have := algEquiv_pow_finrank_apply_eq_of_mem E' g x ((IntermediateField.mem_restrict hle x).2 hx)
  rwa [hr] at this

end G
end PadicSections

end
