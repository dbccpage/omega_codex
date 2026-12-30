import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.LogarithmicDerivativeResidue
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.FixedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Values
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem mem_place_of_reduction_eq_of_ne {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (hs : s.IsSpecializationOver (k0 K k Ω)) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (V : C.CurvePlace₂)
    (hV : C.IsRationalPointOver (k0 K k Ω) V) (hfix : rp V = V) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver (k0 K k Ω)) (x : C.CurvePlace₂)
    (hx : rp x = V) (hxV : x ≠ V) : f ∈ x.1 := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  by_cases hf0 : f = 0
  · rw [hf0]; exact zero_mem _
  obtain ⟨t, htL, ht⟩ := hV.1
  have ht0 : t ≠ 0 := uniformizer_ne_zero₄ ht
  have hvl0 : C.vl V t = 0 := PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C V t 0 (by simpa using ht.1)
  have htV : t ∈ (rp V).1 := by
    rw [hfix]; exact (ValuationSubring.valuation_le_one_iff _ _).1 ht.1.le
  have hun : B.IsUnif (rp V) (t - algebraMap Ω C.F (C.vl (rp V) t)) := by
    rw [hfix, hvl0, map_zero, sub_zero]; exact ht
  obtain ⟨⟨-, huniq⟩, -⟩ := placeDivisorNinthStatement_holds p K k Ω hp hU C hC s u rd rp hs hR V t htL htV hun
  have hne : C.vl x t ≠ 0 := by
    intro h
    exact hxV (huniq x (by rw [hx, hfix]) (by rw [h, hvl0]))
  have hex : ∃ a : Ω, x.1.valuation (t - algebraMap Ω C.F a) < 1 := by
    by_contra hn; apply hne; unfold Cv.vl; rw [dif_neg hn]
  obtain ⟨c, hc⟩ := hex
  have hcv : C.vl x t = c := PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C x t c hc
  have hc0 : c ≠ 0 := hcv ▸ hne
  have hvt : x.1.valuation t = 1 := by
    rw [show t = algebraMap Ω C.F c + (t - algebraMap Ω C.F c) by ring,
      Valuation.map_add_eq_of_lt_left _ (by rwa [ExpansionUnderAutomorphism.val_const C x hc0]),
      ExpansionUnderAutomorphism.val_const C x hc0]
  obtain ⟨D, hD⟩ := PadicSections.G.CapCntZ.div_exists hC.1 hf0
  have hn := hD V t ht
  have hvtV := B.Voc_unif_ne_zero V ht
  set φ := f * t ^ (-(D V)) with hφ
  have hφL : φ ∈ C.FunctionSubfieldOver (k0 K k Ω) := mul_mem hf (zpow_mem htL _)
  have hφV : φ ∈ V.1 := by
    apply (ValuationSubring.valuation_le_one_iff _ _).1
    rw [hφ, map_mul, map_zpow₀, hn, ← zpow_add₀ hvtV, add_neg_cancel, zpow_zero]
  have hφx : φ ∈ x.1 := (hR.2.2.2.2.2.1 x φ hφL (by rw [hx]; exact hφV)).1
  have hfe : f = φ * t ^ (D V) := by
    rw [hφ, mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
  rw [hfe]
  refine mul_mem hφx ((ValuationSubring.valuation_le_one_iff _ _).1 ?_)
  rw [map_zpow₀, hvt, one_zpow]

theorem pDivisibleDivisorPairsIntegrally_of_cartierOperator (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) : PDivisibleDivisorPairsIntegrally := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ ξ hξ s u rd rp hs hR g G hg hG hdiv
  have hfix := reduction_place_eq_self_of_rational gn_holds₃ placeDivisorSecondStatement_holds p K k Ω hp hU C hC s u rd rp hs hR
  obtain ⟨a, ha⟩ := hR.2.2.2.2.1 g
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.map_zero, Valuation.zero_iff] at ha
    exact hg ha
  have hc0 : algebraMap Ω C.F a ≠ 0 := (map_ne_zero _).2 ha0
  set g₀ := g / algebraMap Ω C.F a with hg₀
  have hv₀ : u.valuation g₀ = 1 := by
    rw [hg₀, map_div₀, ha, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have hg₀u : g₀ ∈ u := (ValuationSubring.valuation_le_one_iff _ _).1 hv₀.le
  have hg₀i : g₀⁻¹ ∈ u :=
    (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hv₀, inv_one])
  have hdl : Δ.dl g₀ = Δ.dl g := by
    rw [hg₀, dlog_div Δ g _ hg hc0]
    unfold CoordinateDerivation₂.dl
    rw [Derivation.map_algebraMap, zero_div, sub_zero]
  have hR2 := r2_of hDe hCa p K k Ω hp hU C hC Δ s u rd rp hs hR
  obtain ⟨hdu, -, -⟩ := hR2 ⟨g₀, hg₀u⟩ C.inf
  have hdlu : Δ.dl g ∈ u := by
    rw [← hdl]; unfold CoordinateDerivation₂.dl; rw [div_eq_mul_inv]; exact mul_mem hdu hg₀i
  unfold CoordinateDerivation₂.pr Finsupp.sum
  refine sum_mem (fun V hV => ?_)
  show Δ.rs V (ξ V * Δ.dl g) ∈ s.w
  have hVpt : C.IsRationalPointOver (k0 K k Ω) V := (hξ V).2 (Finsupp.mem_support_iff.1 hV)
  obtain ⟨hξu, -⟩ := hR.2.2.2.1 _ (hξ V).1
  have hφu : ξ V * Δ.dl g ∈ u := mul_mem hξu hdlu
  obtain ⟨-, -, hmem, -⟩ := hR2 ⟨ξ V * Δ.dl g, hφu⟩ V
  have hsum : (∑ᶠ (x : C.CurvePlace₂) (_ : rp x = V), Δ.rs x (ξ V * Δ.dl g)) =
      Δ.rs V (ξ V * Δ.dl g) := by
    rw [finsum_eq_single _ V]
    · rw [finsum_eq_if, if_pos (hfix V hVpt)]
    · intro x hxV
      rw [finsum_eq_if]
      split_ifs with hx
      · obtain ⟨m, hm⟩ := hdiv x (by rw [hx]; exact hV)
        exact residue_mul_dlog_eq_zero_of_order_pDivisible hDe hp hU hC Δ x (ξ V) g
          (mem_place_of_reduction_eq_of_ne hp hU hC s u rd rp hs hR V hVpt (hfix V hVpt) (ξ V) (hξ V).1 x hx hxV)
          hg m (by rw [hG x (un C x) (isUnif_chosen_uniformizer hC.1 x), hm])
      · rfl
  rw [← hsum]
  exact hmem

end PadicSections.G.Mv
