import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.ZerosAndPoles
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.AlgebraicCountable
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.Existence

noncomputable section

namespace PadicSections
namespace G
namespace CountableModelClosureOperator

open B UltralimitFunctionField

open Classical in
theorem c_of : CountableModels.MarkedPlacesAuxiliaryStatement := by
  intro K L _ _ _ hK hL T hT Y hY
  obtain ⟨x, Y', W, hxt, -, hY'c, hW, hpack⟩ := Existence₄.pack K L hK hL Y hY
  have hx0 : ∀ c : K, x - algebraMap K L c ≠ 0 := fun c h => hxt (by
    rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap c)
  have hxn : x ≠ 0 := by simpa using hx0 0
  refine ⟨fun s => {V | ¬ V.1.valuation x ≤ 1} ∪ {V | ∃ c : K,
      IsAlgebraic (Subfield.closure (Y' ∪ ⋃ V ∈ T ∪ (s : Set (HPlace K L)), W V)) c ∧
        V.1.valuation (x - algebraMap K L c) < 1}, ?_, ?_⟩
  · intro s
    refine (FiniteZerosPoles.poles_fin K L hK hL x hxn).countable.union ?_
    have hcnt := AlgebraicCountable.alg_countable (Y' ∪ ⋃ V ∈ T ∪ (s : Set (HPlace K L)), W V)
      (hY'c.union ((hT.union s.finite_toSet).countable.biUnion fun V _ => (hW V).countable))
    refine (hcnt.biUnion fun c _ => (FiniteZerosPoles.zeros_fin K L hK hL _ (hx0 c)).countable).mono ?_
    rintro V ⟨c, hc, hV⟩
    exact Set.mem_biUnion hc hV
  · intro z _ _ hcl
    obtain ⟨k1, F1, i1, i2, i3, i4, i5, i6, i7, i8, hM, hc1, hY1, hZ, hoff⟩ :=
      hpack (T ∪ Set.range z) (hT.countable.union (Set.countable_range z))
    refine ⟨k1, F1, i1, i2, i3, i4, i5, i6, i7, i8, hM, hc1, hY1, fun V => ⟨fun h => ?_, hZ V⟩⟩
    rcases hoff V h with hp | ⟨c, hc, hv⟩
    · exact hcl 0 (Or.inl hp)
    · set A : ℕ → Set K := fun N =>
        Y' ∪ ⋃ V ∈ T ∪ (((Finset.range N).image z : Finset _) : Set (HPlace K L)), W V with hA
      have hmono : Monotone A := by
        intro a b hab
        refine Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left
          (Set.union_subset_union_right _ ?_))
        exact Finset.coe_subset.2 (Finset.image_subset_image (Finset.range_subset_range.2 hab))
      have hcov : Y' ∪ ⋃ V ∈ T ∪ Set.range z, W V ⊆ ⋃ N, A N := by
        rintro c (hc | hc)
        · exact Set.mem_iUnion.2 ⟨0, Or.inl hc⟩
        · obtain ⟨V, hV, hcV⟩ := Set.mem_iUnion₂.1 hc
          rcases hV with hVT | ⟨m, rfl⟩
          · exact Set.mem_iUnion.2 ⟨0, Or.inr (Set.mem_iUnion₂.2 ⟨V, Or.inl hVT, hcV⟩)⟩
          · exact Set.mem_iUnion.2 ⟨m + 1, Or.inr (Set.mem_iUnion₂.2 ⟨z m, Or.inr
              (Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_self m),
                rfl⟩)), hcV⟩)⟩
      obtain ⟨N, hN⟩ := AlgebraicCountable.alg_of_mono A hmono _ hcov hc
      exact hcl N (Or.inr ⟨c, hN, hv⟩)

end CountableModelClosureOperator
end G
end PadicSections
