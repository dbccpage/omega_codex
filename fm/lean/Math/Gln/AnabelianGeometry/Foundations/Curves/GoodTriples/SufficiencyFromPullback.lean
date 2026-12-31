import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.Sufficiency

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def GoodPairPullbackAvoiding : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field k'] [IsAlgClosed k'] [CharP k' p] [Field F'] [Algebra k' F'],
    p.Prime → p ≠ 2 → l.Prime → (l : k) ≠ 0 → (∃ a : ℕ, n = l ^ a) → p < n →
    IsFunField k F → IsFunField k' F' →
    ∀ (β : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F'), TIn p l n β mp →
    ∀ (Ga Gb A B : HDiv k F) (X₁ : WGa k F n) (a b : F), a ≠ 0 → b ≠ 0 →
      IsDivOf k F a (A - Ga) → IsDivOf k F b (B - Gb) →
      0 ≤ A → 0 ≤ B → (∀ V, A V ≤ 1) → (∀ V, B V ≤ 1) →
      ∀ (h : (A - Ga - (B - Gb), (0 : HDiv k F)) ∈ WGa k F n) (Ph : Finset (HPlace k F))
        (D' Za' Zb' : HDiv k' F'),
        (QuotientAddGroup.mk D' : Pic k' F') = mp (X₁ + ⟨_, h⟩) →
        (divisorEquivOfPlaceEquiv β (DivisorSubInf A B) + Za' - (divisorEquivOfPlaceEquiv β (DivisorSubInf B A) + Zb'), D') ∈ WGa k' F' n →
        IsReducedPair Za' Zb' → Zb' ≠ 0 →
        (∀ V, (Za' V ≠ 0 ∨ Zb' V ≠ 0) → divisorEquivOfPlaceEquiv β A V = 0 ∧ divisorEquivOfPlaceEquiv β B V = 0 ∧ β.symm V ∉ Ph) →
        NoExactFormTriple p l n (divisorEquivOfPlaceEquiv β (DivisorSubInf A B) + Za') (divisorEquivOfPlaceEquiv β (DivisorSubInf B A) + Zb') D' →
        ¬ NoGoodPairCondition p l n mp Ga Gb A B X₁ Ph

theorem criterion_sufficient_of_move_pullback_avoiding (hM : ∀ p l n : ℕ, GoodPairMoving p l n) (hP : GoodPairPullbackAvoiding) : CriterionSufficient := by
  intro p l n k F k' F' _ _ _ _ _ _ _ _ _ _ hp hp2 hl hl0 hn hpn hF hF' β mp hT Ga Gb A B X₁ a b
    ha hb hA hB hA0 hB0 hA1 hB1 h Ph hC
  classical
  by_contra hc
  simp only [ClassHasNoGoodReducedPair, not_forall] at hc
  obtain ⟨D', hD', hnc⟩ := hc
  simp only [HasNoGoodReducedPair, not_forall, not_not] at hnc
  obtain ⟨Qa, Qb, hQ, hQp, hQg⟩ := hnc
  have hSet : IsOddCharFunctionField p k' F' := ⟨inferInstance, inferInstance, hp, hp2, hF'⟩
  obtain ⟨Za, Zb, hZ, hZb, hoff, hcl, hg⟩ := hM p l n k' F' hSet D' Qa Qb
    (divisorEquivOfPlaceEquiv β (DivisorSubInf A B)) (divisorEquivOfPlaceEquiv β (DivisorSubInf B A))
    ((Ph ∪ A.support ∪ B.support).map β.toEmbedding) hQ hQg
    (fun V => by
      have := hA0 (β.symm V); have := hB0 (β.symm V); have := hA (β.symm V); have := hB (β.symm V)
      simp only [Finsupp.coe_zero, Pi.zero_apply, divisorEquivOfPlaceEquiv_apply, divisorSubInf_apply] at *
      omega)
    (fun V => by
      have := hA0 (β.symm V); have := hB0 (β.symm V); have := hA (β.symm V); have := hB (β.symm V)
      simp only [Finsupp.coe_zero, Pi.zero_apply, divisorEquivOfPlaceEquiv_apply, divisorSubInf_apply] at *
      omega)
    (fun V => by
      have := hA0 (β.symm V); have := hB0 (β.symm V); have := hA (β.symm V); have := hB (β.symm V)
      have h1 := hA1 (β.symm V); have h2 := hB1 (β.symm V)
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, divisorEquivOfPlaceEquiv_apply,
        divisorSubInf_apply] at *
      omega)
  have hdeg : D'.deg = 0 := ((mem_divisorRootPairs_iff n _ _).1 (hT.2.1 (X₁ + ⟨_, h⟩) D' hD'.symm)).1
  have hGa : (divisorEquivOfPlaceEquiv β (DivisorSubInf A B) + Za - (divisorEquivOfPlaceEquiv β (DivisorSubInf B A) + Zb), D') ∈ WGa k' F' n := by
    refine (mem_divisorRootPairs_iff n _ _).2 ⟨hdeg, ?_⟩
    have := (Prin k' F').add_mem hcl hQp
    convert this using 1
    abel
  refine hP p l n k F k' F' hp hp2 hl hl0 hn hpn hF hF' β mp hT Ga Gb A B X₁ a b ha hb hA hB hA0 hB0
    hA1 hB1 h Ph D' Za Zb hD' hGa hZ hZb (fun V hV => ?_) hg hC
  obtain ⟨-, -, hV⟩ := hoff V hV
  have hV' : β.symm V ∉ Ph ∪ A.support ∪ B.support := by
    intro hm; apply hV; rw [Finset.mem_map]; exact ⟨β.symm V, hm, by simp⟩
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hV'
  exact ⟨by rw [divisorEquivOfPlaceEquiv_apply]; exact hV'.1.2, by rw [divisorEquivOfPlaceEquiv_apply]; exact hV'.2, hV'.1.1⟩

end G
end PadicSections

end
