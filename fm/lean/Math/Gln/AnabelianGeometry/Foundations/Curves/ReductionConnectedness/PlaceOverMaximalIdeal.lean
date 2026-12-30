import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.IntegralityStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem exists_valuationSubring_lt_one_of_transcendental {ka F : Type} [Field ka] [Field F] [Algebra ka F] (t : F)
    (ht : Transcendental ka t) :
    ∃ V : ValuationSubring F, (∀ c, algebraMap ka F c ∈ V) ∧ t ∈ V ∧ V.valuation t < 1 := by
  let A : Subring F := (Algebra.adjoin ka {t}).toSubring
  have htA : t ∈ A := Algebra.subset_adjoin rfl
  let I : Ideal A := Ideal.span {⟨t, htA⟩}
  have hI : I ≠ ⊤ := by
    intro h
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton'] at h
    obtain ⟨a, ha⟩ := h
    have hmem : (a : F) ∈ Algebra.adjoin ka {t} := a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨g, hg⟩ := hmem
    apply ht
    refine ⟨Polynomial.X * g - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.coeff · 0) h0
      simp at this
    · have e := congrArg Subtype.val ha
      simp only [Subring.coe_mul, OneMemClass.coe_one] at e
      have hg' : Polynomial.aeval t g = (a : F) := hg
      simp only [map_sub, map_mul, Polynomial.aeval_X, map_one, hg']
      rw [mul_comm, e, sub_self]
  obtain ⟨V, hAV, hV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨V, fun c => hAV (Subalgebra.algebraMap_mem _ c), hAV htA, ?_⟩
  have : t ∈ A.subtype '' I := ⟨⟨t, htA⟩, Ideal.subset_span rfl, rfl⟩
  exact (V.mem_nonunits_iff).1 (hV this)

theorem exists_place_over_maximal_ideal {S ka Fb : Type} [CommRing S] [Field ka] [Field Fb] [Algebra ka Fb]
    (φ : S →+* Fb) (t : S) (htr : Transcendental ka (φ t))
    (hint : ∀ s, ∀ V : ValuationSubring Fb, (∀ c, algebraMap ka Fb c ∈ V) → φ t ∈ V → φ s ∈ V)
    (hk : ∀ c : ka, ∃ s, φ s = algebraMap ka Fb c)
    (n : Ideal S) (hn : n.IsMaximal) (hker : ∀ s, φ s = 0 → s ∈ n) :
    ∃ x : HPlace ka Fb, ∀ s, φ s ∈ x.1 ∧ (s ∈ n ↔ x.1.valuation (φ s) < 1) := by
  let ψ := φ.rangeRestrict
  have hψs : Function.Surjective ψ := φ.rangeRestrict_surjective
  let I : Ideal φ.range := n.map ψ
  have hI : I ≠ ⊤ := by
    intro h
    have e := Ideal.comap_map_of_surjective ψ hψs n
    have hI' : Ideal.map ψ n = ⊤ := h
    rw [hI', Ideal.comap_top] at e
    apply hn.ne_top
    rw [eq_top_iff, e]
    refine sup_le le_rfl ?_
    intro s hs
    apply hker
    have : ψ s = 0 := by simpa using hs
    exact congrArg Subtype.val this
  obtain ⟨V, hAV, hV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hmem : ∀ s, φ s ∈ V := fun s => hAV ⟨s, rfl⟩
  have hlt : ∀ s ∈ n, V.valuation (φ s) < 1 := fun s hs =>
    (V.mem_nonunits_iff).1 (hV ⟨ψ s, Ideal.mem_map_of_mem _ hs, rfl⟩)
  have hrev : ∀ s, V.valuation (φ s) < 1 → s ∈ n := by
    intro s hs
    by_contra hns
    obtain ⟨y, i, hi, hyi⟩ := hn.exists_inv hns
    have e := congrArg φ hyi
    rw [map_add, map_mul, map_one] at e
    have h1 : V.valuation (φ y * φ s + φ i) < 1 := by
      refine lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt ?_ (hlt i hi))
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hmem y))).trans_lt hs
    rw [e, map_one] at h1
    exact lt_irrefl _ h1
  have hVtop : V ≠ ⊤ := by
    intro hVt
    have hz : ∀ s ∈ n, φ s = 0 := by
      intro s hs
      by_contra h0
      have h1 := hlt s hs
      have hin : (φ s)⁻¹ ∈ V := by rw [hVt]; trivial
      have h2 : V.valuation (φ s)⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 hin
      have h3 : V.valuation (φ s * (φ s)⁻¹) < 1 := by
        rw [map_mul]; exact (mul_le_of_le_one_right' h2).trans_lt h1
      rw [mul_inv_cancel₀ h0, map_one] at h3
      exact lt_irrefl _ h3
    have ht0 : φ t ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
    have htn : t ∉ n := fun h => ht0 (hz t h)
    obtain ⟨y, i, hi, hyi⟩ := hn.exists_inv htn
    have e : φ y * φ t = 1 := by
      have := congrArg φ hyi
      rwa [map_add, map_mul, hz i hi, add_zero, map_one] at this
    obtain ⟨V₀, hk0, ht0V, htlt⟩ := exists_valuationSubring_lt_one_of_transcendental (φ t) htr
    have hy0 := hint y V₀ hk0 ht0V
    have h4 : V₀.valuation (φ y * φ t) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((V₀.valuation_le_one_iff _).2 hy0)).trans_lt htlt
    rw [e, map_one] at h4
    exact lt_irrefl _ h4
  refine ⟨⟨V, fun c => ?_, hVtop⟩, fun s => ⟨hmem s, hlt s, hrev s⟩⟩
  obtain ⟨s, hs⟩ := hk c
  rw [← hs]
  exact hmem s

end G
end PadicSections
