import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.ResidueOfIntegral
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.TermwiseTraces
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldLifts.PolynomialNormalization
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ComponentReductionValues
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem gaussValuation_eq_one_of_red_ne_zero (M : GaussModel b F) (i : Fin M.n) {a : F} (ha : a ∈ M.V i) (h0 : M.red i a ≠ 0) :
    (M.V i).valuation a = 1 := by
  refine le_antisymm (((M.V i).valuation_le_one_iff a).2 ha) (not_lt.1 fun hlt => h0 ?_)
  have hm : (⟨a, ha⟩ : M.V i) ∈ IsLocalRing.maximalIdeal (M.V i) := ((M.V i).valuation_lt_one_iff ⟨a, ha⟩).2 hlt
  have hnu : ¬ IsUnit (M.R i ⟨a, ha⟩) := fun hu => hm (@isUnit_of_map_unit _ _ _ _ _ _ (M.R i) (M.rd i).2.1 _ hu)
  have hr : M.red i a = M.R i ⟨a, ha⟩ := by simp [GaussModel.red, ha]
  rw [hr]
  by_contra hne
  exact hnu (Ne.isUnit hne)

theorem liesOverGaussPoint_pow_add_iff (M : GaussModel b F) {s : F} (hs : s ∈ IntegralOverChart b M.t) {D n : ℕ}
    (hD : ∀ U : ValuationSubring F, (∀ c ∈ b.O, algebraMap Ω F c ∈ U) → M.t ∉ U → U.valuation s ≤ U.valuation M.t ^ D)
    (hn : D < n) (htr : ∀ i (c : b.O), M.red i (M.t ^ n + s) ≠ algebraMap κ (M.Fb i) (b.r c)) (U : ValuationSubring F) :
    LiesOverGaussPoint₂ b (M.t ^ n + s) U ↔ LiesOverGaussPoint₂ b M.t U := by
  haveI : IsAlgClosed Ω := b.ok.1.1
  constructor
  · intro h
    have hO : ∀ c ∈ b.O, algebraMap Ω F c ∈ U := fun c hc => (h.1 c).2 hc
    have h1 : U.valuation (M.t ^ n + s) = 1 := by simpa using h.2 0 b.O.zero_mem
    have ht : M.t ∈ U := by
      by_contra ht
      have hv := hD U hO ht
      have hgt : 1 < U.valuation M.t := by rw [← not_le]; exact fun h' => ht ((U.valuation_le_one_iff _).1 h')
      have hlt : U.valuation s < U.valuation (M.t ^ n) := by
        rw [map_pow]; exact lt_of_le_of_lt hv (pow_lt_pow_right₀ hgt hn)
      have e := Valuation.map_add_eq_of_lt_left U.valuation hlt
      rw [h1, map_pow] at e
      exact absurd e (ne_of_lt (one_lt_pow₀ hgt (by omega)))
    have hs1 := mem_valuationSubring_of_integralOverChart b hs U hO ht
    refine ⟨h.1, fun c hc => ?_⟩
    refine le_antisymm ((U.valuation_le_one_iff _).2 (sub_mem ht (hO c hc))) (not_lt.1 fun hlt => ?_)
    obtain ⟨d, hd⟩ := exists_valuation_sub_const_lt_one₃ b hs U hO ht ⟨c, hc⟩ hlt
    have hmem : c ^ n + d.1 ∈ b.O := add_mem (pow_mem hc n) d.2
    have h3 := h.2 _ hmem
    have e : M.t ^ n + s - algebraMap Ω F (c ^ n + d.1) =
        (M.t ^ n - (algebraMap Ω F c) ^ n) + (s - ArtinSchreierPicard.up b.O d) := by
      simp only [ArtinSchreierPicard.up, RingHom.coe_comp, Function.comp_apply, map_add, map_pow, ValuationSubring.coe_subtype]
      ring
    rw [e] at h3
    have h2 : U.valuation (M.t ^ n - algebraMap Ω F c ^ n) < 1 := valuation_pow_sub_pow_lt_one₅ U ht (hO c hc) hlt n
    exact absurd h3 (ne_of_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 hd)))
  · intro h
    obtain ⟨i, rfl⟩ := (M.ff.2.2.2 U).1 h
    have hO : ∀ c ∈ b.O, algebraMap Ω F c ∈ M.V i := fun c hc => (h.1 c).2 hc
    have ht : M.t ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 (by simpa using (h.2 0 b.O.zero_mem).le)
    have hs1 := mem_valuationSubring_of_integralOverChart b hs (M.V i) hO ht
    have hts : M.t ^ n + s ∈ M.V i := add_mem (pow_mem ht n) hs1
    refine ⟨h.1, fun c hc => ?_⟩
    apply gaussValuation_eq_one_of_red_ne_zero M i (sub_mem hts (hO c hc))
    rw [gaussModel_red_sub₃ M i hts (hO c hc)]
    have h4 := htr i ⟨c, hc⟩
    rw [← red_c M i ⟨c, hc⟩] at h4
    exact sub_ne_zero.2 h4

end ComponentReductionValues
end PadicSections.G.LocalCurveModels
