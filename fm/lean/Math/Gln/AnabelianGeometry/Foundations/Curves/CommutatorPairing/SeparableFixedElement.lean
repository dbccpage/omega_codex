import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem mem_range_algebraMap_of_isSeparable_of_fixed₂ {E Om : Type} [Field E] [Field Om] [Algebra E Om] [IsAlgClosed Om]
    [Algebra.IsAlgebraic E Om] (α : Om) (hs : IsSeparable E α)
    (hf : ∀ σ : Om ≃ₐ[E] Om, σ α = α) : α ∈ (algebraMap E Om).range := by
  have hi : IsIntegral E α := hs.isIntegral
  rw [← minpoly.natDegree_eq_one_iff]
  set p := minpoly E α with hp
  have hroot : ∀ β ∈ (p.map (algebraMap E Om)).roots, β = α := by
    intro β hβ
    have hy : aeval β (minpoly E α) = 0 := by
      rw [mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hi)), IsRoot, eval_map_algebraMap] at hβ
      exact hβ
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := E) (E := Om) (K := Om)
      (fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic s).isIntegral, IsAlgClosed.splits _⟩) hy
    have hb := Algebra.IsAlgebraic.algHom_bijective φ
    have := hf (AlgEquiv.ofBijective φ hb)
    rw [AlgEquiv.ofBijective_apply, hφ] at this
    exact this
  have hnd : (p.map (algebraMap E Om)).roots.Nodup := nodup_roots ((show p.Separable from hs).map)
  have hsp : (p.map (algebraMap E Om)).Splits := IsAlgClosed.splits _
  have hcard := hsp.natDegree_eq_card_roots
  rw [natDegree_map] at hcard
  have hrep : (p.map (algebraMap E Om)).roots =
      Multiset.replicate (p.map (algebraMap E Om)).roots.card α :=
    Multiset.eq_replicate.mpr ⟨rfl, hroot⟩
  have hle : (p.map (algebraMap E Om)).roots.card ≤ 1 := by
    rw [hrep] at hnd
    rw [← Multiset.coe_replicate, Multiset.coe_nodup, List.nodup_replicate] at hnd
    exact hnd
  have hpos := minpoly.natDegree_pos hi
  have h1 : p.natDegree ≤ 1 := hcard.trans_le hle
  exact le_antisymm h1 hpos

end G
end PadicSections
