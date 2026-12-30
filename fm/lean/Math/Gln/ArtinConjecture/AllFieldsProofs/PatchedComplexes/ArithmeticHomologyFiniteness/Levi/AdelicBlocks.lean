import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Levi.BlockTriangularMatrices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
open Topology

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicLevi
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch Matrix

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {C : Type} [LinearOrder C] [Fintype C] (b : Fin N → C)

theorem isClosed_blockUpperTriangular : IsClosed (BU b (Af K) : Set (GA K N)) := by
  have e : (BU b (Af K) : Set (GA K N)) = ⋂ j, ⋂ l, ⋂ (_ : b l < b j),
      ({x : GA K N | x.val j l = 0} ∩ {x : GA K N | (x⁻¹).val j l = 0}) := by
    ext x; simp [BU, IsBlockUpperTriangular]; grind
  rw [e]
  refine isClosed_iInter fun j => isClosed_iInter fun l => isClosed_iInter fun _ => ?_
  exact (isClosed_eq (Units.continuous_val.matrix_elem j l) continuous_const).inter
    (isClosed_eq (Units.continuous_coe_inv.matrix_elem j l) continuous_const)

theorem continuous_diagonalBlockHom (c : C) : Continuous (DiagonalBlockHom b c (A := Af K)) :=
  Lc.continuous_of_val (f := DiagonalBlockHom b c) ((Units.continuous_val.comp continuous_subtype_val).matrix_submatrix _ _)

theorem continuous_iota : Continuous (iota b (Af K)) := by
  refine Lc.continuous_of_val (f := iota b (Af K)) ?_
  have e : (fun y : (∀ c, GL (blk b c) (Af K)) => (iota b (Af K) y).val) =
      fun y j l => if h : b l = b j then (y (b j)).val ⟨j, rfl⟩ ⟨l, h⟩ else 0 := by
    funext y j l; exact iota_val b y j l
  rw [e]
  refine continuous_pi fun j => continuous_pi fun l => ?_
  split_ifs with h
  · exact (Units.continuous_val.comp (continuous_apply (b j))).matrix_elem _ _
  · exact continuous_const

theorem isCompact_map_diagonalBlockHom (c : C) {J0 : Subgroup (GA K N)} (h : IsCompact (J0 : Set (GA K N))) :
    IsCompact (((J0.subgroupOf (BU b (Af K))).map (DiagonalBlockHom b c)) : Set (GL (blk b c) (Af K))) := by
  rw [Subgroup.coe_map]
  refine IsCompact.image ?_ (continuous_diagonalBlockHom b c)
  rw [Subtype.isCompact_iff]
  have e : ((↑) : BU b (Af K) → GA K N) '' (J0.subgroupOf (BU b (Af K)) : Set (BU b (Af K))) =
      (J0 : Set (GA K N)) ∩ (BU b (Af K) : Set (GA K N)) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [e]
  exact h.inter_right (isClosed_blockUpperTriangular b)

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicLevi
