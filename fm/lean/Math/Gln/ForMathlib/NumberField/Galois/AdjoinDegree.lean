import Gln.ForMathlib.Elimination.DegreeHeightBounds
import Gln.ForMathlib.Field.Automorphism.Galois
import Gln.ForMathlib.Height.House
import Gln.ForMathlib.Polynomial.Norm.Growth

open NumberField Module Polynomial

section Degree

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

namespace IntermediateField

theorem finrank_adjoin_le_pow_ncard {S : Set L} (hS : S.Finite) {n : ℕ}
    (integral : ∀ α ∈ S, IsIntegral F α) (natDegree_le : ∀ α ∈ S, (minpoly F α).natDegree ≤ n) :
    finrank F (adjoin F S) ≤ n ^ S.ncard := by
  have := hS.fintype
  calc finrank F (adjoin F S) = finrank F ↥(⨆ α : S, F⟮(α : L)⟯) := by
        rw [← biSup_adjoin_simple, iSup_subtype']
    _ ≤ ∏ α : S, finrank F F⟮(α : L)⟯ := finrank_iSup_le_prod _
    _ ≤ n ^ S.ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        exact Finset.prod_le_pow_card _ _ _ fun α _ ↦
          (adjoin.finrank (integral α α.2)).trans_le (natDegree_le α α.2)

theorem normal_adjoin_of_mapsTo [Normal F L] {S : Set L}
    (stable : ∀ γ : Gal(L/F), Set.MapsTo γ S S) : Normal F (adjoin F S) := by
  refine normal_iff_forall_map_le'.mpr fun γ ↦ ?_
  rw [adjoin_map]
  exact adjoin.mono _ _ _ (stable γ).image_subset

theorem finrank_adjoin_range_le_pow_self [IsGalois F L] {ι : Type*} [Fintype ι] {b : ι → L}
    (stable : ∀ (γ : Gal(L/F)) i, γ (b i) ∈ Set.range b) :
    finrank F (adjoin F (Set.range b)) ≤ Fintype.card ι ^ Fintype.card ι := by
  classical
  choose π hπ using stable
  have mem (γ : Gal(L/F)) : γ • b ∈ Finset.univ.image (b ∘ ·) :=
    Finset.mem_image.2 ⟨π γ, Finset.mem_univ _, funext (hπ γ)⟩
  simpa using (finrank_adjoin_le_card_of_forall_smul_mem F mem).2.trans Finset.card_image_le

end IntermediateField

end Degree
