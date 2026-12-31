import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.SufficiencyStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem divisorSubInf_apply {k F : Type} [Field k] [Field F] [Algebra k F] (A B : HDiv k F)
    (V : HPlace k F) : DivisorSubInf A B V = A V - min (A V) (B V) := by
  simp [DivisorSubInf, Finsupp.inf_apply]

theorem divisorEquivOfPlaceEquiv_apply {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k']
    [Field F'] [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') (D : HDiv k F) (V : HPlace k' F') :
    divisorEquivOfPlaceEquiv β D V = D (β.symm V) := by
  simp [divisorEquivOfPlaceEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

theorem criterion_sufficient_of_move_pullback (hM : ∀ p l n : ℕ, GoodPairMoving p l n) (hP : GoodPairPullback) : CriterionSufficient := by
  intro p l n k F k' F' _ _ _ _ _ _ _ _ _ _ hp hp2 hl hl0 hn hpn hF hF' β mp hT Ga Gb A B X₁ a b
    ha hb hA hB hA0 hB0 hA1 hB1 h Ph hC
  by_contra hc
  simp only [ClassHasNoGoodReducedPair, not_forall] at hc
  obtain ⟨D', hD', hnc⟩ := hc
  simp only [HasNoGoodReducedPair, not_forall, not_not] at hnc
  obtain ⟨Qa, Qb, hQ, hQp, hQg⟩ := hnc
  have hSet : IsOddCharFunctionField p k' F' := ⟨inferInstance, inferInstance, hp, hp2, hF'⟩
  obtain ⟨Za, Zb, hZ, hZb, hoff, hcl, hg⟩ := hM p l n k' F' hSet D' Qa Qb
    (divisorEquivOfPlaceEquiv β (DivisorSubInf A B)) (divisorEquivOfPlaceEquiv β (DivisorSubInf B A)) (Ph.map β.toEmbedding) hQ hQg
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
  exact hP p l n k F k' F' hp hp2 hl hl0 hn hpn hF hF' β mp hT Ga Gb A B X₁ a b ha hb hA hB hA0 hB0
    hA1 hB1 h Ph D' Za Zb hD' hGa hZ hZb hoff hg hC

end G
end PadicSections

end
