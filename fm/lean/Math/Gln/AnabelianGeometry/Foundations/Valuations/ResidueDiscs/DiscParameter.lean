import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.ReductionOrder

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open _root_.PadicSections.B _root_.PadicSections.V

theorem gauss_valuation_eq_one_of_red_ne_zero {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) {g : F} (hg : g ∈ G.A) (hr : G.red g ≠ 0) : G.A.valuation g = 1 := by
  refine le_antisymm ((G.A.valuation_le_one_iff g).2 hg) (not_lt.1 fun hlt => hr ?_)
  rw [Defs_red_mem G hg]
  exact (G.res_eq_zero ⟨g, hg⟩).2 hlt

theorem hPlace_valuation_algebraMap_eq_one₂ {k L : Type} [Field k] [Field L] [Algebra k L] (W : HPlace k L)
    {r : k} (hr : r ≠ 0) : W.1.valuation (algebraMap k L r) = 1 := by
  have h1 : W.1.valuation (algebraMap k L r) ≤ 1 := (W.1.valuation_le_one_iff _).2 (W.2.1 r)
  have h2 : W.1.valuation (algebraMap k L r⁻¹) ≤ 1 := (W.1.valuation_le_one_iff _).2 (W.2.1 _)
  have h3 : W.1.valuation (algebraMap k L r) * W.1.valuation (algebraMap k L r⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hr, map_one, map_one]
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have : W.1.valuation (algebraMap k L r) * W.1.valuation (algebraMap k L r⁻¹) < 1 :=
    calc _ ≤ W.1.valuation (algebraMap k L r) * 1 := mul_le_mul' le_rfl h2
      _ < 1 := by rw [mul_one]; exact hlt
  rw [h3] at this
  exact lt_irrefl _ this

open Classical in
theorem discParameterReduction_holds : DiscParameterReduction := by
  intro E _ O F _ _ Fb _ _ S hs R θ₀ hθA W hW hdisc P hP
  have hall := deg_eq_one_of_goodReductionWithPlaces hs R
  obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one_of_deg_eq_one₂ P (hall P) θ₀ ((P.1.valuation_le_one_iff θ₀).2 (hdisc P hP))
  obtain ⟨tW, htW⟩ := exists_isUnif_reduction hs R W
  have htW0 : 0 < W.1.valuation tW := zero_lt_iff.2 (Voc_unif_ne_zero W htW)
  have RU : ∀ g : F, g ∈ R.Gr.A → R.Gr.A.valuation g = 1 → (∀ P' : HPlace E F,
      R.Gr.RedAt P' W → g ∈ P'.1) → P.1.valuation g < 1 → W.1.valuation (R.Gr.red g) < 1 := by
    intro g hgA hg1 hgd hgP
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg1
    obtain ⟨D, hD⟩ := exists_isDivOf_of_goodReductionWithPlaces hs R g hg0
    rw [valuation_red_eq_zpow_sum_redAt hs R g D hgA hg1 hD W tW htW]
    obtain ⟨tP, htP⟩ := exists_isUnif_of_goodReductionWithPlaces hs R P
    have hDP := one_le_isDivOf_apply_of_valuation_lt_one hD htP hgP
    have hmem : P ∈ D.support.filter (fun V => R.Gr.RedAt V W) :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by omega), hP⟩
    have hsum : 1 ≤ ∑ V ∈ D.support with R.Gr.RedAt V W, D V := by
      refine hDP.trans (Finset.single_le_sum (f := fun V => D V) (fun V hV => ?_) hmem)
      obtain ⟨tV, htV⟩ := exists_isUnif_of_goodReductionWithPlaces hs R V
      exact isDivOf_apply_nonneg_of_mem₂ hD htV (hgd V (Finset.mem_filter.1 hV).2)
    calc W.1.valuation tW ^ (∑ V ∈ D.support with R.Gr.RedAt V W, D V)
        ≤ W.1.valuation tW ^ (1 : ℤ) := (zpow_le_zpow_iff_right_of_lt_one₀ htW0 htW.1).2 hsum
      _ < 1 := by rw [zpow_one]; exact htW.1
  have hθP : ∀ P' : HPlace E F, R.Gr.RedAt P' W → ∀ e : E, θ₀ - algebraMap E F e ∈ P'.1 :=
    fun P' h e => sub_mem (hdisc P' h) (P'.2.1 e)
  have hcO : O.valuation c < 1 := by
    by_contra hnc
    push Not at hnc
    by_cases hcm : c ∈ O
    · have hres : IsLocalRing.residue O ⟨c, hcm⟩ ≠ 0 := by
        intro h0
        rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h0
        exact absurd h0 (not_lt.2 hnc)
      have hcA := (R.Gr.int_iff c).2 hcm
      have hgA : θ₀ - algebraMap E F c ∈ R.Gr.A := sub_mem hθA hcA
      have hredg : R.Gr.red (θ₀ - algebraMap E F c) = R.Gr.red θ₀ -
          algebraMap _ Fb (IsLocalRing.residue O ⟨c, hcm⟩) := by
        rw [Defs_red_mem _ hgA, Defs_red_mem _ hθA, ← R.Gr.res_const c hcm, ← map_sub]
        rfl
      have hWg : W.1.valuation (R.Gr.red (θ₀ - algebraMap E F c)) = 1 := by
        rw [hredg, Valuation.map_sub_eq_of_lt_right, hPlace_valuation_algebraMap_eq_one₂ W hres]
        rw [hPlace_valuation_algebraMap_eq_one₂ W hres]
        exact hW.1
      have hg1 := gauss_valuation_eq_one_of_red_ne_zero R.Gr hgA (fun h0 => by rw [h0, map_zero] at hWg; exact zero_ne_one hWg)
      have := RU _ hgA hg1 (fun P' h => hθP P' h c) hc
      rw [hWg] at this
      exact lt_irrefl _ this
    · have hc0 : c ≠ 0 := by rintro rfl; exact hcm O.zero_mem
      have hv1 : 1 < O.valuation c := by
        refine lt_of_le_of_ne hnc fun h1 => hcm ((O.valuation_le_one_iff c).1 h1.symm.le)
      have hci : O.valuation c⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv1
      have hciO : c⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hci.le
      have hciA := (R.Gr.int_iff c⁻¹).2 hciO
      have hres : IsLocalRing.residue O ⟨c⁻¹, hciO⟩ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; exact hci
      have hgA : 1 - θ₀ * algebraMap E F c⁻¹ ∈ R.Gr.A :=
        sub_mem R.Gr.A.one_mem (mul_mem hθA hciA)
      have hredg : R.Gr.red (1 - θ₀ * algebraMap E F c⁻¹) = 1 := by
        rw [Defs_red_mem _ hgA]
        have e : (⟨1 - θ₀ * algebraMap E F c⁻¹, hgA⟩ : R.Gr.A) =
            1 - ⟨θ₀, hθA⟩ * ⟨algebraMap E F c⁻¹, hciA⟩ := rfl
        rw [e, map_sub, map_mul, map_one, R.Gr.res_const c⁻¹ hciO, hres, map_zero, mul_zero,
          sub_zero]
      have hg1 := gauss_valuation_eq_one_of_red_ne_zero R.Gr hgA (by rw [hredg]; exact one_ne_zero)
      have hgP : P.1.valuation (1 - θ₀ * algebraMap E F c⁻¹) < 1 := by
        have e : 1 - θ₀ * algebraMap E F c⁻¹ =
            algebraMap E F c⁻¹ * (algebraMap E F c - θ₀) := by
          rw [mul_sub, ← map_mul, inv_mul_cancel₀ hc0, map_one, mul_comm]
        rw [e, map_mul, Valuation.map_sub_swap]
        have hle : P.1.valuation (algebraMap E F c⁻¹) ≤ 1 :=
          (P.1.valuation_le_one_iff _).2 (P.2.1 _)
        calc _ ≤ 1 * P.1.valuation (θ₀ - algebraMap E F c) := mul_le_mul' hle le_rfl
          _ < 1 := by rw [one_mul]; exact hc
      have := RU _ hgA hg1 (fun P' h => sub_mem P'.1.one_mem (mul_mem (hdisc P' h) (P'.2.1 _))) hgP
      rw [hredg, map_one] at this
      exact lt_irrefl _ this
  have hcm : c ∈ O := (O.valuation_le_one_iff c).1 hcO.le
  have hcA := (R.Gr.int_iff c).2 hcm
  have hres : IsLocalRing.residue O ⟨c, hcm⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; exact hcO
  have hgA : θ₀ - algebraMap E F c ∈ R.Gr.A := sub_mem hθA hcA
  have hredg : R.Gr.red (θ₀ - algebraMap E F c) = R.Gr.red θ₀ := by
    rw [Defs_red_mem _ hgA, Defs_red_mem _ hθA]
    have e : (⟨θ₀ - algebraMap E F c, hgA⟩ : R.Gr.A) = ⟨θ₀, hθA⟩ - ⟨algebraMap E F c, hcA⟩ := rfl
    rw [e, map_sub, R.Gr.res_const c hcm, hres, map_zero, sub_zero]
  have hred0 : R.Gr.red θ₀ ≠ 0 := fun h0 => Voc_unif_ne_zero W hW (by rw [h0, map_zero])
  have hg1 := gauss_valuation_eq_one_of_red_ne_zero R.Gr hgA (by rw [hredg]; exact hred0)
  have hg0 : θ₀ - algebraMap E F c ≠ 0 := by rintro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
  obtain ⟨D, hD⟩ := exists_isDivOf_of_goodReductionWithPlaces hs R _ hg0
  have hcnt := valuation_red_eq_zpow_sum_redAt hs R _ D hgA hg1 hD W tW htW
  rw [hredg] at hcnt
  have hsum := eq_one_of_isUnif_valuation_eq_zpow htW hW hcnt
  have hnn : ∀ V ∈ D.support.filter (fun V => R.Gr.RedAt V W), 0 ≤ D V := by
    intro V hV
    obtain ⟨tV, htV⟩ := exists_isUnif_of_goodReductionWithPlaces hs R V
    exact isDivOf_apply_nonneg_of_mem₂ hD htV (hθP V (Finset.mem_filter.1 hV).2 c)
  obtain ⟨tP, htP⟩ := exists_isUnif_of_goodReductionWithPlaces hs R P
  have hDP := one_le_isDivOf_apply_of_valuation_lt_one hD htP hc
  have hmem : P ∈ D.support.filter (fun V => R.Gr.RedAt V W) :=
    Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by omega), hP⟩
  have hDP1 : D P = 1 := by
    have := Finset.single_le_sum (f := fun V => D V) hnn hmem
    omega
  refine ⟨c, hcO, hc, hgA, hg1, hredg, isUnif_of_isDivOf_apply_eq_one hD htP hDP1, fun P' hP' hne => ?_⟩
  obtain ⟨tP', htP'⟩ := exists_isUnif_of_goodReductionWithPlaces hs R P'
  refine valuation_eq_one_of_isDivOf_apply_eq_zero hD htP' ?_
  by_cases hs' : P' ∈ D.support
  · have hm' : P' ∈ D.support.filter (fun V => R.Gr.RedAt V W) := Finset.mem_filter.2 ⟨hs', hP'⟩
    have hsub : ({P, P'} : Finset (HPlace E F)) ⊆ D.support.filter (fun V => R.Gr.RedAt V W) := by
      intro V hV
      rcases Finset.mem_insert.1 hV with rfl | hV
      · exact hmem
      · rw [Finset.mem_singleton.1 hV]; exact hm'
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun V => D V) hsub
      (fun V hV _ => hnn V hV)
    rw [Finset.sum_pair (Ne.symm hne)] at h2
    have h3 := hnn P' hm'
    omega
  · exact Finsupp.notMem_support_iff.1 hs'

end FrobeniusTraceConstantExtension
end G
end PadicSections
