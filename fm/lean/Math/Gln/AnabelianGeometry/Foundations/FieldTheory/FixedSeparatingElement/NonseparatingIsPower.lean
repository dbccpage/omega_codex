import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.FunctionFieldFinite
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.InseparableElement
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.PurelyInseparableDegree

noncomputable section
namespace PadicSections
namespace G
namespace RootSubfieldMembership

open Polynomial IntermediateField

theorem mem_adjoin_of_mem_adjoin_union {k L : Type} [Field k] [Field L] [Algebra k L] (N : IntermediateField k L) (S : Set L)
    (y : L) (hy : y ∈ IntermediateField.adjoin k ((N : Set L) ∪ S)) : y ∈ IntermediateField.adjoin N S := by
  rw [← restrictScalars_adjoin] at hy
  exact hy

theorem mem_of_mem_adjoin_of_le_of_subset {k L : Type} [Field k] [Field L] [Algebra k L] (N : IntermediateField k L) (S : Set L)
    (M : IntermediateField k L) (h1 : N ≤ M) (h2 : S ⊆ M) (y : L) (hy : y ∈ IntermediateField.adjoin N S) :
    y ∈ M := by
  have hy' : y ∈ (IntermediateField.adjoin N S).restrictScalars k := hy
  rw [restrictScalars_adjoin] at hy'
  exact (adjoin_le_iff.2 (Set.union_subset h1 h2)) hy'

theorem exists_root {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] (p : ℕ)
    [hp : Fact p.Prime] [CharP k p] [CharP L p] (hL : B.IsFunField k L) {x c : L}
    [hsx : Algebra.IsSeparable k⟮x⟯ L] (hc : Transcendental k c)
    (hns : ¬ Algebra.IsSeparable k⟮c⟯ L) : ∃ d : L, d ^ p = c := by
  set F := k⟮c⟯ with hF
  have : Algebra.IsAlgebraic F L := (HR.of_transc hL hc).1
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hxs : ¬ IsSeparable F x := by
    intro hs
    apply hns
    set E := F⟮x⟯
    have : Algebra.IsSeparable F E := (isSeparable_adjoin_simple_iff_isSeparable F L).mpr hs
    have h : k⟮x⟯ ≤ E.restrictScalars k := by
      rw [adjoin_simple_le_iff]; exact mem_adjoin_simple_self F x
    letI : Algebra k⟮x⟯ E := (IntermediateField.inclusion h).toRingHom.toAlgebra
    have : IsScalarTower k⟮x⟯ E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable k⟮x⟯ E L
    exact Algebra.IsSeparable.trans F E L
  have hnot := NotMemAdjoinPower.not_mem_adjoin_pow p hint hxs
  set N : IntermediateField k L := IntermediateField.adjoin k {x ^ p, c ^ p} with hN
  have hxpN : x ^ p ∈ N := subset_adjoin k _ (by simp)
  have hcpN : c ^ p ∈ N := subset_adjoin k _ (by simp)
  have hcF : c ∈ F := mem_adjoin_simple_self k c
  have hNF : N ≤ (F⟮x ^ p⟯).restrictScalars k := by
    rw [hN, adjoin_le_iff]
    intro y hy
    rcases hy with rfl | rfl
    · exact mem_adjoin_simple_self F (x ^ p)
    · exact IntermediateField.algebraMap_mem (F⟮x ^ p⟯) (⟨c, hcF⟩ ^ p : F)
  have hcN : c ∈ N := by
    by_contra hcn
    have hrange : ∀ z : L, z ∈ Set.range (algebraMap N L) ↔ z ∈ N := fun z =>
      ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
    have hxN : x ∉ N := fun h => hnot (hNF h)
    have h1 : Module.finrank N N⟮c⟯ = p :=
      PurelyInseparableDegree.finrank_eq p ((hrange _).2 hcpN) (fun h => hcn ((hrange _).1 h))
    have h2 : Module.finrank N N⟮x⟯ = p :=
      PurelyInseparableDegree.finrank_eq p ((hrange _).2 hxpN) (fun h => hxN ((hrange _).1 h))
    have hsep : IsSeparable k⟮x⟯ c := Algebra.IsSeparable.isSeparable _ c
    have : ExpChar k⟮x⟯ p := by
      have : CharP k⟮x⟯ p := charP_of_injective_algebraMap (algebraMap k k⟮x⟯).injective p
      exact ExpChar.prime hp.out
    have hcx0 : c ∈ k⟮x⟯⟮c ^ p⟯ := by
      rw [← adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable k⟮x⟯ L hsep p]
      exact mem_adjoin_simple_self _ c
    have hxNx : x ∈ N⟮x⟯ := mem_adjoin_simple_self N x
    have hcx : c ∈ N⟮x⟯ := by
      refine mem_of_mem_adjoin_of_le_of_subset k⟮x⟯ {c ^ p} ((N⟮x⟯).restrictScalars k) ?_ ?_ c hcx0
      · rw [adjoin_simple_le_iff]; exact hxNx
      · rw [Set.singleton_subset_iff]; exact IntermediateField.algebraMap_mem (N⟮x⟯) (⟨c ^ p, hcpN⟩ : N)
    have hle : N⟮c⟯ ≤ N⟮x⟯ := by rw [adjoin_simple_le_iff]; exact hcx
    have : FiniteDimensional N N⟮x⟯ :=
      Module.finite_of_finrank_pos (by rw [h2]; exact hp.out.pos)
    have heq : N⟮c⟯ = N⟮x⟯ := IntermediateField.eq_of_le_of_finrank_eq hle (by rw [h1, h2])
    have hxc : x ∈ N⟮c⟯ := heq ▸ hxNx
    apply hnot
    refine mem_of_mem_adjoin_of_le_of_subset N {c} ((F⟮x ^ p⟯).restrictScalars k) hNF ?_ x hxc
    rw [Set.singleton_subset_iff]
    exact IntermediateField.algebraMap_mem (F⟮x ^ p⟯) (⟨c, hcF⟩ : F)
  let R : IntermediateField k L := Subfield.toIntermediateField (frobenius L p).fieldRange (fun a => by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
    exact ⟨algebraMap k L b, by rw [frobenius_def, ← map_pow, hb]⟩)
  have hNR : N ≤ R := by
    rw [hN, adjoin_le_iff]
    intro y hy
    rcases hy with rfl | rfl
    · exact ⟨x, by rw [frobenius_def]⟩
    · exact ⟨c, by rw [frobenius_def]⟩
  obtain ⟨d, hd⟩ := hNR hcN
  exact ⟨d, by rw [← frobenius_def]; exact hd⟩

end RootSubfieldMembership
end G
end PadicSections
