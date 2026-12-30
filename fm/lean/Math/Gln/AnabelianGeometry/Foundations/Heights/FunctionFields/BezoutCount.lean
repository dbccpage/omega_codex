import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.FibreProductLemmas
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.Bound

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B Sa IntermediateField Classical

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem isFunField_adjoin_transcendental₂ (hk : ∀ a : L, IsAlgebraic k a → a ∈ Set.range (algebraMap k L)) {f : L}
    (hf : Transcendental k f) : B.IsFunField k (adjoin k {f}) := by
  refine ⟨?_, ⟨_, transcendental_adjoinSimple_gen₂ hf, ?_⟩, ?_⟩
  · rw [← adjoin_adjoinSimple_gen_eq_top f]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_singleton _)
  · refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f} := by
      rw [adjoin_adjoinSimple_gen_eq_top f]; trivial
    have := isAlgebraic_algebraMap (R := IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f})
      (A := IntermediateField.adjoin k {f}) ⟨x, hx⟩
    simpa using this
  · intro a ha
    obtain ⟨c, hc⟩ := hk (a : L) (ha.algHom (IntermediateField.val _))
    exact ⟨c, Subtype.ext (by simpa using hc)⟩

theorem order_at_place_zero {F : Type} [Field F] [Algebra k F] (V : HPlace k F) : placeOrder₅ k V (0 : F) = 0 := by
  unfold placeOrder₅; simp

theorem card_le_finsum_of_one_le {α : Type} (g : α → ℤ) (hg : ∀ a, 0 ≤ g a) (hs : (Function.support g).Finite)
    (A : Finset α) (hA : ∀ a ∈ A, 1 ≤ g a) : (A.card : ℤ) ≤ ∑ᶠ a, g a := by
  rw [finsum_eq_sum_of_support_subset g (s := hs.toFinset ∪ A) (by intro a ha; simp [ha])]
  calc (A.card : ℤ) = ∑ a ∈ A, (1 : ℤ) := by simp
    _ ≤ ∑ a ∈ A, g a := Finset.sum_le_sum hA
    _ ≤ ∑ a ∈ hs.toFinset ∪ A, g a := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun a _ _ => hg a)

theorem order_at_place_nonneg_of_mem {F : Type} [Field F] [Algebra k F] (H2 : ∀ V : HPlace k F, (∃ t, IsUnif V t ∧ placeOrder₅ k V t = 1) ∧ (∀ c : k, placeOrder₅ k V (algebraMap k F c) = 0) ∧ ∀ x y : F, x ≠ 0 → y ≠ 0 →
  placeOrder₅ k V (x * y) = placeOrder₅ k V x + placeOrder₅ k V y ∧ placeOrder₅ k V x⁻¹ = -placeOrder₅ k V x ∧ (placeOrder₅ k V x ≤ placeOrder₅ k V y ↔ V.1.valuation y ≤ V.1.valuation x) ∧ (0 ≤ placeOrder₅ k V x ↔ x ∈ V.1) ∧
  (x + y ≠ 0 → min (placeOrder₅ k V x) (placeOrder₅ k V y) ≤ placeOrder₅ k V (x + y)) ∧ (placeOrder₅ k V x < placeOrder₅ k V y → placeOrder₅ k V (x + y) = placeOrder₅ k V x))
    (V : HPlace k F) {x : F} (hx : x ∈ V.1) : 0 ≤ placeOrder₅ k V x := by
  by_cases h0 : x = 0
  · rw [h0, order_at_place_zero]
  · exact ((H2 V).2.2 x x h0 h0).2.2.2.1.2 hx

end

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem card_le_height_add_height {p : ℕ} [CharP k p] (hp : p.Prime) (hp2 : p ≠ 2) [IsAlgClosed k] (hH : PrincipalDivisorDegreeZero₇)
    (F : IntermediateField k L) (hF : IsFunField k F) {u v : L} (hu : u ∈ F) (hv : v ∈ F) (huv : u ≠ v)
    (Ξ : Finset L) (W : L → ValuationSubring L) (hc : ∀ ξ ∈ Ξ, ∀ c : k, algebraMap k L c ∈ W ξ)
    (hne : ∀ ξ ∈ Ξ, ∃ f ∈ F, f ∉ W ξ)
    (huw : ∀ ξ ∈ Ξ, u ∈ W ξ ∧ v ∈ W ξ ∧ (W ξ).valuation (u - v) < 1)
    (hsep : ∀ ξ ∈ Ξ, ∀ ξ' ∈ Ξ, ξ ≠ ξ' → ∃ f ∈ F, f ∉ W ξ ∧ f ∈ W ξ') :
    (Ξ.card : ℤ) ≤ ht k (⟨u, hu⟩ : F) + ht k (⟨v, hv⟩ : F) := by
  obtain ⟨-, -, -, h4⟩ := hH p k F hp hp2 ‹_› hF
  have huv' : (⟨u, hu⟩ : F) ≠ ⟨v, hv⟩ := fun h => huv (congrArg Subtype.val h)
  obtain ⟨hnn, hfin, hsum⟩ := h4 _ _ huv'
  have H2 := ht2Of_holds hH p k F hp hp2 ‹_› hF
  let V : Ξ → HPlace k F := fun ξ => ⟨(W ξ.1).comap (algebraMap F L), fun c => by
      rw [ValuationSubring.mem_comap]; simpa using hc ξ.1 ξ.2 c, by
      obtain ⟨f, hf, hfW⟩ := hne ξ.1 ξ.2
      intro htop
      have : (⟨f, hf⟩ : F) ∈ (W ξ.1).comap (algebraMap F L) := by rw [htop]; trivial
      rw [ValuationSubring.mem_comap] at this
      exact hfW this⟩
  have hVinj : Function.Injective V := by
    rintro ⟨ξ, hξ⟩ ⟨ξ', hξ'⟩ h
    by_contra hne'
    have hne2 : ξ ≠ ξ' := fun e => hne' (Subtype.ext e)
    obtain ⟨f, hf, h1, h2⟩ := hsep ξ hξ ξ' hξ' hne2
    have e := congrArg (fun X : HPlace k F => (⟨f, hf⟩ : F) ∈ X.1) h
    simp only [V, ValuationSubring.mem_comap] at e
    exact h1 (e.mpr h2)
  have hone : ∀ ξ : Ξ, 1 ≤ localIntersectionOrder k (V ξ) ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro ξ
    obtain ⟨hu1, hv1, hlt⟩ := huw ξ.1 ξ.2
    have hmu : (⟨u, hu⟩ : F) ∈ (V ξ).1 := by simp only [V, ValuationSubring.mem_comap]; exact hu1
    have hmv : (⟨v, hv⟩ : F) ∈ (V ξ).1 := by simp only [V, ValuationSubring.mem_comap]; exact hv1
    set d : F := ⟨u, hu⟩ - ⟨v, hv⟩ with hd
    have hd0 : d ≠ 0 := sub_ne_zero.2 huv'
    have hdL : (d : L) = u - v := rfl
    have hdi : d⁻¹ ∉ (V ξ).1 := by
      simp only [V, ValuationSubring.mem_comap]
      intro hm
      have hm' : (W ξ.1).valuation ((u - v)⁻¹) ≤ 1 := by
        rw [← hdL]; exact ((W ξ.1).valuation_le_one_iff _).2 (by simpa using hm)
      rw [map_inv₀] at hm'
      have h0 : (W ξ.1).valuation (u - v) ≠ 0 := by
        rw [Ne, Valuation.zero_iff]; exact sub_ne_zero.2 huv
      have := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, hlt⟩
      exact absurd hm' (not_le.2 this)
    have hdi0 : d⁻¹ ≠ 0 := inv_ne_zero hd0
    have e1 := ((H2 (V ξ)).2.2 d⁻¹ d⁻¹ hdi0 hdi0).2.2.2.1
    have e2 := ((H2 (V ξ)).2.2 d d hd0 hd0).2.1
    have hpos : 0 < placeOrder₅ k (V ξ) d := by
      have : ¬ 0 ≤ placeOrder₅ k (V ξ) d⁻¹ := fun h => hdi (e1.1 h)
      omega
    have a1 := order_at_place_nonneg_of_mem H2 (V ξ) hmu
    have a2 := order_at_place_nonneg_of_mem H2 (V ξ) hmv
    unfold localIntersectionOrder
    rw [← hd, min_eq_right a1, min_eq_right a2]
    omega
  have hc2 := card_le_finsum_of_one_le (fun X => localIntersectionOrder k X ⟨u, hu⟩ ⟨v, hv⟩) hnn (by simpa [Function.support] using hfin)
    (Finset.univ.image V) (by
      intro X hX
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hX
      exact hone ξ)
  rw [Finset.card_image_of_injective _ hVinj, Finset.card_univ, Fintype.card_coe] at hc2
  rw [← hsum]; exact hc2

end

end MarkedLineValuations
end G
end PadicSections
