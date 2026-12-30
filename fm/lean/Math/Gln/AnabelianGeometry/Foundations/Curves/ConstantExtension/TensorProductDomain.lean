import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FiniteTypeTensorDomain

namespace PadicSections.G.LtL_X0_Df

open TensorProduct PadicSections.G.FiniteTypeTensorDomain

section Fld
variable {κ F K : Type} [Field κ] [Field F] [Field K] [Algebra κ F] [Algebra κ K]

noncomputable def mS (S : Finset K) : F ⊗[κ] (Algebra.adjoin κ (S : Set K)) →ₐ[κ] F ⊗[κ] K :=
  Algebra.TensorProduct.map (AlgHom.id κ F) (Algebra.adjoin κ (S : Set K)).val

theorem mS_injective₂ (S : Finset K) : Function.Injective (mS (κ := κ) (F := F) S) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  let b := Module.Free.chooseBasis κ F
  apply (equivFinsuppOfBasisLeft b).injective
  ext i
  have := coord_map b (Algebra.adjoin κ (S : Set K)).val z i
  change equivFinsuppOfBasisLeft b (mS S z) i = _ at this
  rw [hz] at this
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  simpa using Subtype.val_injective (this.symm.trans rfl : ((equivFinsuppOfBasisLeft b z i : _) : K) = ((0 : Algebra.adjoin κ (S : Set K)) : K))

theorem exists_mS_preimage_of_coeff_mem_adjoin {ι : Type} [DecidableEq ι] (b : Module.Basis ι κ F) (S : Finset K) (x : F ⊗[κ] K)
    (hx : ∀ i, equivFinsuppOfBasisLeft b x i ∈ Algebra.adjoin κ (S : Set K)) :
    ∃ x', mS (κ := κ) (F := F) S x' = x := by
  classical
  let B := Algebra.adjoin κ (S : Set K)
  let f : K → B := fun c => if h : c ∈ B then ⟨c, h⟩ else 0
  have f0 : f 0 = 0 := by simp [f]; rfl
  refine ⟨(equivFinsuppOfBasisLeft b).symm ((equivFinsuppOfBasisLeft b x).mapRange f f0), ?_⟩
  apply (equivFinsuppOfBasisLeft b).injective
  ext i
  have := coord_map b B.val ((equivFinsuppOfBasisLeft b).symm ((equivFinsuppOfBasisLeft b x).mapRange f f0)) i
  change equivFinsuppOfBasisLeft b (mS S _) i = _ at this
  rw [this, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
  simp only [f]
  rw [dif_pos (hx i)]
  rfl

theorem isDomain_field [IsAlgClosed κ] : IsDomain (F ⊗[κ] K) := by
  have : Nontrivial (F ⊗[κ] K) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    κ F K (algebraMap κ F).injective (algebraMap κ K).injective
  have : NoZeroDivisors (F ⊗[κ] K) := by
    constructor
    intro x y hxy
    classical
    let b := Module.Free.chooseBasis κ F
    let S : Finset K := (equivFinsuppOfBasisLeft b x).support.image (equivFinsuppOfBasisLeft b x)
    let T : Finset K := (equivFinsuppOfBasisLeft b y).support.image (equivFinsuppOfBasisLeft b y)
    have mem : ∀ (z : F ⊗[κ] K) (U : Finset K), (equivFinsuppOfBasisLeft b z).support.image
        (equivFinsuppOfBasisLeft b z) ⊆ U → ∀ i, equivFinsuppOfBasisLeft b z i ∈ Algebra.adjoin κ (U : Set K) := by
      intro z U hU i
      by_cases hi : equivFinsuppOfBasisLeft b z i = 0
      · rw [hi]; exact Subalgebra.zero_mem _
      · apply Algebra.subset_adjoin
        exact_mod_cast hU (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hi))
    obtain ⟨x', hx'⟩ := exists_mS_preimage_of_coeff_mem_adjoin b (S ∪ T) x (mem x _ Finset.subset_union_left)
    obtain ⟨y', hy'⟩ := exists_mS_preimage_of_coeff_mem_adjoin b (S ∪ T) y (mem y _ Finset.subset_union_right)
    have : IsDomain (F ⊗[κ] (Algebra.adjoin κ ((S ∪ T : Finset K) : Set K))) := by
      have : Algebra.FiniteType κ (Algebra.adjoin κ ((S ∪ T : Finset K) : Set K)) :=
        (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
      exact isDomain_fg
    have h0 : x' * y' = 0 := by
      apply mS_injective₂ (S ∪ T)
      rw [map_mul, hx', hy', hxy, map_zero]
    rcases mul_eq_zero.mp h0 with h | h
    · left; rw [← hx', h]; exact map_zero _
    · right; rw [← hy', h]; exact map_zero _
  exact NoZeroDivisors.to_isDomain _

end Fld

end PadicSections.G.LtL_X0_Df
