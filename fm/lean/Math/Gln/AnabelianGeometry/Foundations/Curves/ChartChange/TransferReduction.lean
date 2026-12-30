import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.CoordinateRegularityStatement
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.PointDescent
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

namespace GoodPlaceMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem chart_eq_coordinate_or_inv (M : GaussModel b F) (w : M.SpecialFibrePlace) : M.ch w = M.t ∨ M.ch w = M.t⁻¹ := by
  unfold GaussModel.ch; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mem_of_val {L : Type} [Field L] [Algebra κ L] {P : HPlace κ L} {x : L} {c : κ} (h : Val P x c) :
    x ∈ P.1 := by
  have h1 : x - algebraMap κ L c ∈ P.1 := (P.1.valuation_le_one_iff _).1 (le_of_lt h)
  have h2 := add_mem h1 (P.2.1 c)
  rwa [sub_add_cancel] at h2

theorem mem_place_of_val₆ {P : HPlace Ω F} {x : F} {c : Ω} (h : Val P x c) : x ∈ P.1 := by
  have h1 : x - algebraMap Ω F c ∈ P.1 := (P.1.valuation_le_one_iff _).1 (le_of_lt h)
  have h2 := add_mem h1 (P.2.1 c)
  rwa [sub_add_cancel] at h2

theorem Ov_chart_change (hM1 : M1) (hM2 : M2) (hR : ChartChangeCoordinateRegularity) (M : GaussModel b F) (t' : F)
    (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U)
    (w : M.SpecialFibrePlace) (Q : HPlace Ω F) (hQ : M.PlaceReducesTo₂ Q w) : GaussModel.PlaceReducesTo₂ {M with t := t', ff := h} Q w := by
  intro a ha
  have h1 := (((hM1 l Ω κ F b {M with t := t', ff := h} _ (chart_eq_coordinate_or_inv {M with t := t', ff := h} w)).1 a).1 ha)
  obtain ⟨heq, _, hw⟩ := hM2 l Ω κ F b M
  obtain ⟨_, _, hmax⟩ := hw w
  obtain ⟨c, hc1, hc2⟩ := hmax a (fun Q' hQ' => h1.2 Q' (hR l Ω κ F b M t' h w Q' hQ')) (fun w' _ => h1.1 w'.1)
  obtain ⟨c', hv, hr⟩ := hc2 Q hQ
  refine ⟨c', hv, ?_⟩
  rw [hr]
  exact hc1 w (heq.refl w)

end GoodPlaceMembership

namespace GoodPlaceMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem liesOver_iff_of_chart_change (hM1 : M1) (hM2 : M2) (hR : ChartChangeCoordinateRegularity) (M : GaussModel b F) (t' : F)
    (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U)
    (w : M.SpecialFibrePlace) (Q : HPlace Ω F) : GaussModel.PlaceReducesTo₂ {M with t := t', ff := h} Q w ↔ M.PlaceReducesTo₂ Q w :=
  ⟨fun hQ => Ov_chart_change hM1 hM2 hR {M with t := t', ff := h} M.t M.ff w Q hQ, Ov_chart_change hM1 hM2 hR M t' h w Q⟩

theorem placeEquiv_iff_of_chart_change (hM1 : M1) (hM2 : M2) (hR : ChartChangeCoordinateRegularity) (M : GaussModel b F) (t' : F)
    (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U)
    (w w' : M.SpecialFibrePlace) : GaussModel.SameChartValues {M with t := t', ff := h} w w' ↔ M.SameChartValues w w' := by
  obtain ⟨_, _, hw⟩ := hM2 l Ω κ F b M
  obtain ⟨_, _, hw'⟩ := hM2 l Ω κ F b {M with t := t', ff := h}
  obtain ⟨⟨Q, hQ⟩, hs, _⟩ := hw w
  obtain ⟨_, hs', _⟩ := hw' w
  have hQ' := (liesOver_iff_of_chart_change hM1 hM2 hR M t' h w Q).2 hQ
  rw [← hs' Q w' hQ', ← hs Q w' hQ]
  exact liesOver_iff_of_chart_change hM1 hM2 hR M t' h w' Q

theorem unif_mul {L : Type} [Field L] [Algebra κ L] {P : HPlace κ L} {s x : L} (hs : Val P s 1)
    (hx : IsUnif P x) : IsUnif P (s * x) := by
  have hv : P.1.valuation s = 1 := by
    have e : s = 1 + (s - 1) := by ring
    have h1 : P.1.valuation (s - 1) < P.1.valuation 1 := by
      rw [map_one]; simpa [PadicSections.G.ArtinSchreierPicard.Val, PadicSections.V.IsValueAtPlace] using hs
    rw [e, Valuation.map_add_eq_of_lt_left _ h1, map_one]
  refine ⟨?_, fun a ha => ?_⟩
  · rw [map_mul, hv, one_mul]; exact hx.1
  · rw [map_mul, hv, one_mul]; exact hx.2 a ha

theorem Gd_chart_change (hM1 : M1) (hM2 : M2) (hR : ChartChangeCoordinateRegularity) (hL : RegularFunctionIsChartQuotient) (M : GaussModel b F) (t' : F)
    (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U)
    (w : M.SpecialFibrePlace) (hG : M.Gd w) : GaussModel.Gd {M with t := t', ff := h} w := by
  refine ⟨fun w' hs => hG.1 w' ((placeEquiv_iff_of_chart_change hM1 hM2 hR M t' h w w').1 hs), ?_⟩
  obtain ⟨a, ha, hu⟩ := hG.2
  have h1 := ((hM1 l Ω κ F b M _ (chart_eq_coordinate_or_inv M w)).1 a).1 ha
  obtain ⟨s, hsI, hsa, hs1⟩ := hL l Ω κ F b {M with t := t', ff := h} w a
    (fun Q hQ => by
      obtain ⟨c, hc, _⟩ := (liesOver_iff_of_chart_change hM1 hM2 hR M t' h w Q).1 hQ a ha
      exact mem_place_of_val₆ hc)
    (fun w' _ => h1.1 w'.1)
  have h2 := ((hM1 l Ω κ F b {M with t := t', ff := h} _ (chart_eq_coordinate_or_inv {M with t := t', ff := h} w)).1 s).1 hsI
  refine ⟨s * a, hsa, ?_⟩
  have e := (mul_mem_and_red_mul₂ M (h2.1 w.1) (h1.1 w.1)).2
  show IsUnif w.2 (M.red w.1 (s * a))
  rw [e]
  exact unif_mul hs1 hu

theorem good_iff_of_chart_change (hM1 : M1) (hM2 : M2) (hR : ChartChangeCoordinateRegularity) (hL : RegularFunctionIsChartQuotient) (M : GaussModel b F) (t' : F)
    (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U)
    (w : M.SpecialFibrePlace) : GaussModel.Gd {M with t := t', ff := h} w ↔ M.Gd w :=
  ⟨fun hG => Gd_chart_change hM1 hM2 hR hL {M with t := t', ff := h} M.t M.ff w hG, Gd_chart_change hM1 hM2 hR hL M t' h w⟩

end GoodPlaceMembership

theorem chartChangeTransfer_of_regularity_of_localization (hM1 : M1) (hM2 : M2) (hR : ChartChangeCoordinateRegularity) (hL : RegularFunctionIsChartQuotient) : ChartChangeTransfer := by
  intro l _ Ω κ F _ _ _ _ b M t' h w
  exact ⟨fun Q => GoodPlaceMembership.liesOver_iff_of_chart_change hM1 hM2 hR M t' h w Q, fun w' => GoodPlaceMembership.placeEquiv_iff_of_chart_change hM1 hM2 hR M t' h w w',
    GoodPlaceMembership.good_iff_of_chart_change hM1 hM2 hR hL M t' h w⟩

end PadicSections.G.LocalCurveModels
