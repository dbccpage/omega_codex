import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.CriterionStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.ReducedPartStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem isReducedPair_divisorEquivOfPlaceEquiv₂ (be : HPlace k F ≃ HPlace k' F') {A B : HDiv k F} (h : IsReducedPair A B) :
    IsReducedPair (divisorEquivOfPlaceEquiv be A) (divisorEquivOfPlaceEquiv be B) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨Finsupp.le_def.2 fun V => ?_, Finsupp.le_def.2 fun V => ?_, fun V => ?_, ?_⟩
  · simpa [divisorEquivOfPlaceEquiv] using Finsupp.le_def.1 h0 (be.symm V)
  · simpa [divisorEquivOfPlaceEquiv] using Finsupp.le_def.1 h1 (be.symm V)
  · simpa [divisorEquivOfPlaceEquiv] using h2 (be.symm V)
  · intro hA
    apply h3
    have := congrArg (divisorEquivOfPlaceEquiv be).symm hA
    simpa using this

theorem isReducedPair_sub_inf_add {A B Za Zb DZ : HDiv k F} {Ph : Finset (HPlace k F)} (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hA1 : ∀ V, A V ≤ 1) (hB1 : ∀ V, B V ≤ 1) (hRP : IsReducedPair Za Zb)
    (hoff : ∀ V, (Za V ≠ 0 ∨ Zb V ≠ 0 ∨ DZ V ≠ 0) → A V = 0 ∧ B V = 0 ∧ V ∉ Ph) :
    IsReducedPair (A - A ⊓ B + Za) (B - A ⊓ B + Zb) ∧
      ∀ V, (A ⊓ B) V = 0 ∨ ((A ⊓ B) V = 1 ∧ (A - A ⊓ B + Za) V = 0 ∧ (B - A ⊓ B + Zb) V = 0) := by
  obtain ⟨hz0, hz1, hz2, hz3⟩ := hRP
  have key : ∀ V, 0 ≤ A V ∧ A V ≤ 1 ∧ 0 ≤ B V ∧ B V ≤ 1 ∧ 0 ≤ Za V ∧ 0 ≤ Zb V ∧
      Za V + Zb V ≤ 1 ∧ ((A ⊓ B) V = A V ∧ A V ≤ B V ∨ (A ⊓ B) V = B V ∧ B V ≤ A V) ∧
      (Za V = 0 ∧ Zb V = 0 ∨ A V = 0 ∧ B V = 0) := by
    intro V
    refine ⟨Finsupp.le_def.1 hA0 V, hA1 V, Finsupp.le_def.1 hB0 V, hB1 V, Finsupp.le_def.1 hz0 V,
      Finsupp.le_def.1 hz1 V, by simpa using hz2 V, ?_, ?_⟩
    · rw [Finsupp.inf_apply]
      rcases le_total (A V) (B V) with h | h
      · exact Or.inl ⟨inf_eq_left.2 h, h⟩
      · exact Or.inr ⟨inf_eq_right.2 h, h⟩
    · by_cases hz : Za V = 0 ∧ Zb V = 0
      · exact Or.inl hz
      · have := hoff V (by tauto)
        exact Or.inr ⟨this.1, this.2.1⟩
  refine ⟨⟨Finsupp.le_def.2 fun V => ?_, Finsupp.le_def.2 fun V => ?_, fun V => ?_, ?_⟩, fun V => ?_⟩
  · have := key V; simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply]; omega
  · have := key V; simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply]; omega
  · have := key V; simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]; omega
  · intro h0
    apply hz3
    ext V
    have h1 := congrArg (fun f : HDiv k F => f V) h0
    have := key V
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
    omega
  · have := key V
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]
    omega

end

theorem criterion_necessary_of_delete_common_part (h7 : ∀ p l n : ℕ, GoodPairDeleteCommonPart p l n) : CriterionNecessary := by
  intro p l n k F k' F' _ _ _ _ _ _ _ _ _ _ hp hp2 hl hl0 hn hpn hF hF' β mp hT Ga Gb A B X₁ a b
    ha hb hA hB hA0 hB0 hA1 hB1 h Ph hcc Za Zb DZ hZ hRP hZb hoff hmp hG
  obtain ⟨-, hT2, -, hT4⟩ := hT
  obtain ⟨hRP1, hC⟩ := isReducedPair_sub_inf_add hA0 hB0 hA1 hB1 hRP hoff
  have hW7 := h7 p l n k F ⟨‹IsAlgClosed k›, ‹CharP k p›, hp, hp2, hF⟩ (A - A ⊓ B + Za)
    (B - A ⊓ B + Zb) (A ⊓ B) DZ hC
  have eA : A - A ⊓ B + Za + A ⊓ B = A + Za := by abel
  have eB : B - A ⊓ B + Zb + A ⊓ B = B + Zb := by abel
  rw [eA, eB] at hW7
  have hG1 := hW7.1 hG
  have heq : ((A - A ⊓ B + Za - (B - A ⊓ B + Zb), DZ) : HDiv k F × HDiv k F) =
      (Ga + Za - Gb - Zb, DZ) + (A - Ga - (B - Gb), 0) :=
    Prod.ext (by simp only [Prod.fst_add]; abel) (by simp)
  have hmem : (A - A ⊓ B + Za - (B - A ⊓ B + Zb), DZ) ∈ WGa k F n :=
    heq ▸ (WGa k F n).add_mem hZ h
  have hmpc : mp ⟨_, hmem⟩ = mp (X₁ + ⟨_, h⟩) := by
    rw [map_add, ← hmp, ← map_add]
    congr 1
    exact Subtype.ext heq
  obtain ⟨D', hD'⟩ := QuotientAddGroup.mk_surjective (mp (X₁ + ⟨_, h⟩))
  have hG' := (hT4 _ _ DZ hmem D' hRP1 (hmpc.trans hD'.symm)).1 hG1
  have hprin := ((mem_divisorRootPairs_iff n _ D').1 (hT2 ⟨_, hmem⟩ D' (hmpc.trans hD'.symm))).2
  refine hcc D' hD' _ _ (isReducedPair_divisorEquivOfPlaceEquiv₂ β hRP1) ?_ hG'
  simpa only [map_sub] using hprin

end G
end PadicSections

end
