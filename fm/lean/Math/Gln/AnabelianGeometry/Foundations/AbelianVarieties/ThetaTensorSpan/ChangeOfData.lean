import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorSpan.NonRationalPlace
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Constants
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientLinearity

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SpanTransferProof

theorem pole {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {f : C.F}
    (hf : f ∉ Set.range (algebraMap Ω C.F)) : ∃ V : C.CurvePlace₂, 1 < V.1.valuation f := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hinf : Infinite C.CurvePlace₂ := hbase.2.2.2.2.1
  by_contra hno
  simp only [not_exists, not_lt] at hno
  obtain ⟨V₀⟩ : Nonempty C.CurvePlace₂ := inferInstance
  have hf0 : f ∈ V₀.1 := (V₀.1.valuation_le_one_iff _).1 (hno V₀)
  have hne : f - algebraMap Ω C.F (C.vl V₀ f) ≠ 0 := fun h0 => hf ⟨_, (sub_eq_zero.1 h0).symm⟩
  obtain ⟨E, hE⟩ := hbase.2.2.1 _ hne
  have hdeg : E.deg = 0 :=
    PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed Ω C.F hF E ⟨_, hne, hE⟩
  have hnn : ∀ V, 0 ≤ E V := by
    intro V
    obtain ⟨t, ht⟩ := hbase.2.1 V
    have hc1 : V.1.valuation (algebraMap Ω C.F (C.vl V₀ f)) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (V.2.1 _)
    have h1 : V.1.valuation (f - algebraMap Ω C.F (C.vl V₀ f)) ≤ 1 :=
      (Valuation.map_sub _ _ _).trans (max_le (hno V) hc1)
    rw [hE V t ht] at h1
    exact (PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht (m := E V) (n := 0)).1 (by rwa [zpow_zero])
  have hz := divisor_eq_zero_of_nonneg_of_deg_eq_zero₄ hF hnn hdeg
  obtain ⟨t₀, ht₀⟩ := hbase.2.1 V₀
  have hlt := Cv.valuation_sub_placeValue_lt_one₅ hc ht₀ hf0
  rw [hE V₀ t₀ ht₀, hz, Finsupp.coe_zero, Pi.zero_apply, zpow_zero] at hlt
  exact lt_irrefl _ hlt

end SpanTransferProof

namespace SpanTransferProof

theorem nk : SpanTransferConstruction.ExistsNonRationalPlace := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC
  have : IsAlgClosed Ω := hU.2.2.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hC.1
  have hinf : Infinite C.CurvePlace₂ := hbase.2.2.2.2.1
  obtain ⟨V₁⟩ : Nonempty C.CurvePlace₂ := inferInstance
  have hx : ∃ x ∈ C.F₀, x ∉ Set.range (algebraMap Ω C.F) := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have hsub : C.FunctionSubfieldOver ⊤ ≤ (algebraMap Ω C.F).fieldRange := by
      refine Subfield.closure_le.2 ?_
      rintro z (hz | ⟨c, -, rfl⟩)
      · obtain ⟨c, hc⟩ := hno z hz; exact ⟨c, hc⟩
      · exact ⟨c, rfl⟩
    obtain ⟨t, ht⟩ := hbase.2.1 V₁
    have htm : t ∈ (algebraMap Ω C.F).fieldRange := hsub (by rw [hC.2.2.2.2.1]; trivial)
    obtain ⟨c, rfl⟩ := htm
    have h0 := Cv.eq_zero_of_curve_valuation_algebraMap_lt_one C V₁ c ht.1
    have hpos := PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_pos_of_isUnif₈ ht
    rw [h0, map_zero, map_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx0, hxc⟩ := hx
  have hω : ∃ ω : Ω, ω ∉ k0 K k Ω := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have halg : Algebra.IsAlgebraic k Ω := ⟨fun ω => by
      obtain ⟨y, hy⟩ := (hall ω)
      rw [← hy]
      exact isAlgebraic_algebraMap (R := k) y⟩
    have h0 := trdeg_eq_zero (R := k) (A := Ω)
    have h1 := hU.2.2.2
    rw [h0] at h1
    exact absurd h1 (not_le.2 Cardinal.aleph0_pos)
  obtain ⟨ω, hω⟩ := hω
  have hne : x - algebraMap Ω C.F ω ≠ 0 := fun h => hxc ⟨ω, (sub_eq_zero.1 h).symm⟩
  have hnc : (x - algebraMap Ω C.F ω)⁻¹ ∉ Set.range (algebraMap Ω C.F) := by
    rintro ⟨c, hc⟩
    apply hxc
    refine ⟨c⁻¹ + ω, ?_⟩
    rw [map_add, map_inv₀, hc, inv_inv, sub_add_cancel]
  obtain ⟨V, hV⟩ := pole hp hU hC hnc
  have hV' : V.1.valuation (x - algebraMap Ω C.F ω) < 1 := by
    by_contra hge
    rw [not_lt] at hge
    rw [map_inv₀] at hV
    exact absurd (inv_le_one_of_one_le₀ hge) (not_le.2 hV)
  refine ⟨V, fun hPt => ?_⟩
  have hxk : x ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hx0)
  have hω1 : V.1.valuation (algebraMap Ω C.F ω) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have hxV : x ∈ V.1 := by
    refine (V.1.valuation_le_one_iff _).1 ?_
    have := Valuation.map_add V.1.valuation (x - algebraMap Ω C.F ω) (algebraMap Ω C.F ω)
    rw [sub_add_cancel] at this
    exact this.trans (max_le hV'.le hω1)
  obtain ⟨c, hc, hlt⟩ := hPt.2 x hxk hxV
  have hωc : V.1.valuation (algebraMap Ω C.F (ω - c)) < 1 := by
    have he : algebraMap Ω C.F (ω - c) = (x - algebraMap Ω C.F c) - (x - algebraMap Ω C.F ω) := by
      rw [map_sub]; ring
    rw [he]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt hV')
  have := Cv.eq_zero_of_curve_valuation_algebraMap_lt_one C V (ω - c) hωc
  rw [sub_eq_zero] at this
  exact hω (this ▸ hc)

theorem move_holds (hZ : ThetaZeroPlacesFinite) : SpanReferenceTransfer.Move := SpanTransferConstruction.move_of hZ nk

end SpanTransferProof

end PadicSections.G.Mv
