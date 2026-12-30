import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerRelation.Reduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

theorem compatibleRootsOfUnity_holds : CompatibleRootsOfUnity := by
  intro l k _ hk hl hl0
  have := hk
  have : NeZero (l : k) := ⟨hl0⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  let w : ℕ → k := fun n =>
    Nat.rec (motive := fun _ => k) ξ
      (fun _ v => Classical.choose (IsAlgClosed.exists_pow_nat_eq v hl.pos)) n
  have hws : ∀ n, w (n + 1) ^ l = w n := fun n =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (w n) hl.pos)
  have hwp : ∀ n, IsPrimitiveRoot (w n) (l ^ (n + 1)) := by
    intro n
    induction n with
    | zero => show IsPrimitiveRoot ξ (l ^ (0 + 1)); simpa using hξ
    | succ n ih => exact isPrimitiveRoot_pow_succ_of_pow_eq₂ hl (by omega) ih (hws n)
  let zL : ℕ → k := fun a => match a with
    | 0 => 1
    | n + 1 => w n
  refine ⟨zL, fun a => ⟨?_, ?_⟩⟩
  · cases a with
    | zero => simp [zL]
    | succ n => exact hwp n
  · cases a with
    | zero => simpa [zL, w] using hξ.pow_eq_one
    | succ n => exact hws n

theorem towerIntegral_holds : TowerIntegral := by
  intro l k L A _ _ _ _ _ hA
  have := hA
  exact ⟨fun x => IntermediateField.isIntegral_iff.2
    (Algebra.IsIntegral.isIntegral (R := L) (x : A))⟩

theorem galoisFixesRootsOfUnity_holds : GaloisFixesRootsOfUnity := by
  intro l k L A _ _ _ _ _ hk hl hl0 g a ζ h
  obtain ⟨z, hz⟩ := compatibleRootsOfUnity_holds l k hk hl hl0
  have : NeZero (l ^ a) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hZ := (proLTowerConstant_compatible_primitiveRoots (L := L) (A := A) hz a).1
  obtain ⟨i, -, hi⟩ := hZ.eq_pow_of_pow_eq_one h
  rw [← hi]
  show g (algebraMap L _ (algebraMap k L (z a)) ^ i) = _
  rw [map_pow, AlgEquiv.commutes]

end G
end PadicSections

end
