import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial HE

theorem adjoin_pair_constantExtension_eq_top {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (p n : ℕ)
    (hp : p.Prime) (hn : 1 ≤ n) (k : Type) [Field k] [Algebra k K2]
    (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)]
    (hK3 : B.IsFunField k3 (constantExtensionInClosure K2 p n)) (y th : K2)
    (htop : IntermediateField.adjoin k {y, th} = ⊤)
    (hk : ∀ c : k, ∃ d : k3, algebraMap k3 (constantExtensionInClosure K2 p n) d =
      IntermediateField.inclusion (le_constantExtension K2 p n) (algebraMap k K2 c)) :
    IntermediateField.adjoin k3 {IntermediateField.inclusion (le_constantExtension K2 p n) y,
      IntermediateField.inclusion (le_constantExtension K2 p n) th} = ⊤ := by
  classical
  set ι := IntermediateField.inclusion (le_constantExtension K2 p n) with hι
  set T := IntermediateField.adjoin k3 {ι y, ι th} with hT
  have h1 : ∀ x : K2, ι x ∈ T := by
    let Tk : Subfield K2 := T.toSubfield.comap ι.toRingHom
    have hTk : ∀ c : k, algebraMap k K2 c ∈ Tk := fun c => by
      obtain ⟨d, hd⟩ := hk c
      show ι (algebraMap k K2 c) ∈ T
      rw [← hd]; exact T.algebraMap_mem d
    let Tk' : IntermediateField k K2 := Subfield.toIntermediateField Tk hTk
    have hle : IntermediateField.adjoin k {y, th} ≤ Tk' := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with rfl | rfl
      · exact IntermediateField.subset_adjoin k3 _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin k3 _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    intro x
    have : x ∈ Tk' := hle (htop ▸ IntermediateField.mem_top)
    exact this
  have h2 : ∀ z : Cl K', ∀ hz : z ∈ IntermediateField.adjoin K' {x : Cl K' | x ^ (p ^ n) = x},
      z ^ (p ^ n) = z → (⟨z, le_sup_right (a := K2) hz⟩ : constantExtensionInClosure K2 p n) ∈ T := by
    intro z hz hzz
    have hq : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
    obtain ⟨d, hd⟩ := hK3.2.2 ⟨z, le_sup_right (a := K2) hz⟩
      ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero k3 hq, by
        rw [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
        exact Subtype.ext hzz⟩
    rw [← hd]; exact T.algebraMap_mem d
  let S : IntermediateField K' (Cl K') := Subfield.toIntermediateField
    (T.toSubfield.map (constantExtensionInClosure K2 p n).val.toRingHom) (fun x => ⟨ι (algebraMap K' K2 x), h1 _, rfl⟩)
  have hle : constantExtensionInClosure K2 p n ≤ S := by
    refine sup_le (fun z hz => ⟨ι ⟨z, hz⟩, h1 _, rfl⟩) ?_
    rw [IntermediateField.adjoin_le_iff]
    intro z hzz
    exact ⟨_, h2 z (IntermediateField.subset_adjoin K' _ hzz) hzz, rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨t, ht, hteq⟩ := hle x.2
  have : t = x := Subtype.ext hteq
  rw [← this]; exact ht

end KummerReductionSourceData
end G
end PadicSections
