import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.DeckStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace H

theorem kummerDeckAutomorphism_holds : KummerDeckAutomorphism := by
  intro F _ n a ζ hn H hζ
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  have hne : (primitiveRoots n F).Nonempty := ⟨ζ, (mem_primitiveRoots hn).mpr hζ⟩
  let e := autAdjoinRootXPowSubCEquiv hne H
  let η : rootsOfUnity n F := hζ.toRootsOfUnity
  refine ⟨e η, ?_, ?_⟩
  · rw [autAdjoinRootXPowSubCEquiv_root, Algebra.smul_def]
    simp [η, IsPrimitiveRoot.val_toRootsOfUnity_coe]
  · rw [MulEquiv.orderOf_eq]
    rw [← Subgroup.orderOf_coe, ← orderOf_units, IsPrimitiveRoot.val_toRootsOfUnity_coe]
    exact hζ.eq_orderOf.symm

end H
end PadicSections
