import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial IntermediateField

theorem mem_of_isSeparable_of_fixingSubgroup_fixed {K : Type} [Field K] (F : IntermediateField K (HE.Cl K)) (x : HE.Cl K)
    (hs : IsSeparable F x) (hfix : ∀ g ∈ F.fixingSubgroup, g x = x) : x ∈ F := by
  classical
  by_contra hx
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hd1 : (minpoly F x).natDegree ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := (minpoly.natDegree_eq_one_iff).1 h
    exact hx (ha ▸ a.2)
  have hd0 : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hint
  have hcard : Fintype.card ((minpoly F x).rootSet (HE.Cl K)) = (minpoly F x).natDegree :=
    card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)
  have hx0 : x ∈ (minpoly F x).rootSet (HE.Cl K) :=
    (mem_rootSet).2 ⟨minpoly.ne_zero hint, minpoly.aeval F x⟩
  have h1 : 1 < Fintype.card ((minpoly F x).rootSet (HE.Cl K)) := by omega
  obtain ⟨⟨y, hy⟩, hyx⟩ := Fintype.exists_ne_of_one_lt_card (by convert h1) (⟨x, hx0⟩ :
    (minpoly F x).rootSet (HE.Cl K))
  have hy' : y ∈ (minpoly F x).aroots (HE.Cl K) := by
    rw [mem_aroots]; exact (mem_rootSet).1 hy
  let φ : F⟮x⟯ →ₐ[F] HE.Cl K := (IntermediateField.algHomAdjoinIntegralEquiv F hint).symm ⟨y, hy'⟩
  have : Normal F (HE.Cl K) := Normal.tower_top_of_normal K F (HE.Cl K)
  let ψ : HE.Cl K →ₐ[F] HE.Cl K := φ.liftNormal (HE.Cl K)
  have hψx : ψ x = y := by
    have h := φ.liftNormal_commutes (HE.Cl K) (IntermediateField.AdjoinSimple.gen F x)
    rw [IntermediateField.AdjoinSimple.algebraMap_gen] at h
    rw [h, IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen]
    rfl
  let g0 : HE.Cl K ≃ₐ[F] HE.Cl K := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  let g : HE.GK K := g0.restrictScalars K
  have hg : g ∈ F.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    show ψ z = z
    have := ψ.commutes (⟨z, hz⟩ : F)
    exact this
  have := hfix g hg
  have hgx : g x = y := hψx
  apply hyx
  apply Subtype.ext
  show y = x
  rw [← hgx]
  exact this

end FunctionFieldLFunctionRoots
end G
end PadicSections
