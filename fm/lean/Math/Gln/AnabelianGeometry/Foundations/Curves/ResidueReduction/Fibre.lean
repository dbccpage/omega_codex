import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.FibreStatement
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Discreteness

noncomputable section

open Classical

namespace PadicSections.G.PlaceValueFibre

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ResidueReductionFibre

theorem valuation_sub_value_lt_one₃ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) (f : C.F) (hf : f ∈ V.1) :
    V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  obtain ⟨τ, hτ⟩ := PadicSections.V.Sec4RUnifB_unif Ω C.F hC.1 V
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V τ hτ
  obtain ⟨b, hb, -⟩ := hcf.1 f
  have hcfb : ∀ j, C.cf V τ j f = b j := by
    intro j
    have hex : ∃ a, C.IsExp V τ f a := ⟨b, hb⟩
    unfold Cv.cf
    rw [dif_pos hex]
    exact congrFun ((hcf.1 f).unique (Classical.choose_spec hex) hb) j
  have hreg := (hcf.2.2.1 f 0).1 (by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff f).2 hf)
  have hvl := hcf.2.2.2 f hf
  obtain ⟨M, hM, hN⟩ := hb
  have h0 := hN 0
  have hsum : ∑ i ∈ Finset.Icc (-((0 : ℕ) : ℤ)) M, algebraMap Ω C.F (b i) * τ ^ (-i) =
      algebraMap Ω C.F (C.vl V f) := by
    rw [hvl, hcfb 0, Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      have : 0 < i := by simp at hi; omega
      rw [← hcfb i, hreg i this, map_zero, zero_mul]
    · intro h0'
      have : M < 0 := by simp at h0'; omega
      rw [hM 0 (by omega), map_zero, zero_mul]
  rw [hsum] at h0
  calc _ ≤ V.1.valuation τ ^ (((0 : ℕ) : ℤ) + 1) := h0
    _ = V.1.valuation τ := by simp
    _ < 1 := hτ.1

theorem fib_of : Fib := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s u rd rp hs hR y t ht0 hty htu x hx
  obtain ⟨-, -, hc, hfix, -, hP, hD, hV, -⟩ := hR
  have htK : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
    unfold Cv.FunctionSubfieldOver; exact Subfield.subset_closure (Or.inl ht0)
  obtain ⟨htu', hrdt⟩ := hfix t htK
  have exists_place_above₆ : ∀ x', rp x' = y → t ∈ x'.1 := fun x' hx' => (hP x' t htK (hx' ▸ hty)).1
  obtain ⟨-, hTo⟩ := hV ⟨t, htu'⟩ y exists_place_above₆
  obtain ⟨haw, hρ⟩ := hTo x hx
  rw [hrdt] at hρ
  set a := C.vl x t with ha
  have hρ' : s.ρ ⟨a, haw⟩ = C.vl y t := hρ
  obtain ⟨hau, hrda⟩ := hc a haw
  let fu : u := ⟨t, htu'⟩ - ⟨algebraMap Ω C.F a, hau⟩
  have hfu : (fu : C.F) = t - algebraMap Ω C.F a := rfl
  have hrdf : rd fu = t - algebraMap Ω C.F (C.vl y t) := by
    simp only [fu, map_sub, hrdt, hrda, hρ']
  have hτ0 : t - algebraMap Ω C.F (C.vl y t) ≠ 0 := by
    intro h0
    have := B.Voc_unif_ne_zero y htu
    rw [h0, map_zero] at this
    exact this rfl
  have hne : rd fu ≠ 0 := hrdf ▸ hτ0
  have hf0 : (fu : C.F) ≠ 0 := by
    intro h0
    apply hne
    have : fu = 0 := Subtype.ext h0
    rw [this, map_zero]
  obtain ⟨Df, hDf⟩ := PadicSections.G.CapCntZ.div_exists hC.1 hf0
  obtain ⟨Dr, hDr⟩ := PadicSections.G.CapCntZ.div_exists hC.1 hne
  have hmap := hD fu Df Dr hne hDf hDr
  have hDry : Dr y = 1 := by
    have h1 := hDr y _ htu
    rw [hrdf] at h1
    exact (PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj y htu (by rw [zpow_one]; exact h1)).symm
  have hsumy : ∑ b ∈ Df.support, (if rp b = y then Df b else 0) = 1 := by
    rw [← hDry, hmap, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finsupp.single_apply]
  have hnn : ∀ x', rp x' = y → 0 ≤ Df x' := by
    intro x' hx'
    obtain ⟨τ', hτ'⟩ := PadicSections.V.Sec4RUnifB_unif Ω C.F hC.1 x'
    have h1 := hDf x' τ' hτ'
    have hm : (fu : C.F) ∈ x'.1 := by
      rw [hfu]; exact x'.1.sub_mem (exists_place_above₆ x' hx') (x'.2.1 a)
    have h2 : x'.1.valuation (fu : C.F) ≤ 1 := (x'.1.valuation_le_one_iff _).2 hm
    rw [h1] at h2
    exact (zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero x' hτ')) hτ'.1).1 h2
  have hpos : ∀ x', rp x' = y → C.vl x' t = a → 1 ≤ Df x' := by
    intro x' hx' hva
    obtain ⟨τ', hτ'⟩ := PadicSections.V.Sec4RUnifB_unif Ω C.F hC.1 x'
    have h1 := hDf x' τ' hτ'
    have h2 := valuation_sub_value_lt_one₃ p K k Ω hp hU C hC x' t (exists_place_above₆ x' hx')
    rw [hva, ← hfu, h1] at h2
    have := (zpow_lt_one_iff_right_of_lt_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero x' hτ')) hτ'.1).1 h2
    omega
  have hgnn : ∀ b ∈ Df.support, 0 ≤ (if rp b = y then Df b else 0) := by
    intro b _
    split_ifs with hb
    · exact hnn b hb
    · exact le_refl 0
  have hxsupp : x ∈ Df.support := by
    rw [Finsupp.mem_support_iff]; have := hpos x hx rfl; omega
  have hx1 : Df x = 1 := by
    have h1 := Finset.single_le_sum hgnn hxsupp
    rw [hsumy, if_pos hx] at h1
    have := hpos x hx rfl
    omega
  refine ⟨haw, hρ', exists_place_above₆ x hx, ?_, ?_⟩
  · obtain ⟨τ', hτ'⟩ := PadicSections.V.Sec4RUnifB_unif Ω C.F hC.1 x
    have h1 := hDf x τ' hτ'
    rw [hx1, zpow_one, hfu] at h1
    refine ⟨h1 ▸ hτ'.1, fun b hb => h1 ▸ hτ'.2 b hb⟩
  · intro x' hx' hva
    by_contra hxx
    have hx's : x' ∈ Df.support := by
      rw [Finsupp.mem_support_iff]; have := hpos x' hx' hva; omega
    have hsub : ({x, x'} : Finset C.CurvePlace₂) ⊆ Df.support := by
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hxsupp
      · rw [Finset.mem_singleton.1 hb]; exact hx's
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b hb _ => hgnn b hb)
    rw [hsumy, Finset.sum_pair (Ne.symm hxx), if_pos hx, if_pos hx'] at h1
    have := hpos x' hx' hva
    omega

end PadicSections.G.PlaceValueFibre
