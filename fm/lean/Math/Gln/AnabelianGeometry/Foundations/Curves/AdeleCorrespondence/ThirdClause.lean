import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.UniformizerPowerCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.RationalPoints
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem rationalPairingsSeparateForms_of_cartier (hCa : CartierOperatorStatement) : RationalPairingsSeparateForms := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ h hh hpr
  by_contra hne
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hbot := hC.2.2.2.2.2.2.2.1
  obtain ⟨t, htL, ht⟩ := hbot.1
  have hinf : C.IsRationalPointOver (k0 K k Ω) C.inf :=
    RationalSupport.pt_mono ⊥ _ bot_le (placeDivisorSecondStatement_holds p K k Ω hp hU C hC) _ hbot
  have hc : C.HasLaurentCoefficients := fun V τ hτ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V τ hτ
  have ht0 : t ≠ 0 := Cv.ne_zero_of_isUnif₁₀ C.inf ht
  have hvt0 : C.inf.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hdr : Δ.dr t ≠ 0 := by
    intro h0
    have := Δ.hK C.inf t ht
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ hvt0 this.symm
  set g := h / Δ.dr t with hg
  have hg0 : g ≠ 0 := div_ne_zero hne hdr
  have hj : ∃ j : ℤ, C.cf C.inf t j g ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨D, hD⟩ := PadicSections.G.CapCntZ.div_exists hC.1 hg0
    have hn := hD C.inf t ht
    have hle := ((hc C.inf t ht).2.2.1 g (-(D C.inf + 1))).2 (fun j _ => hall j)
    rw [hn, neg_neg, zpow_add_one₀ hvt0] at hle
    have ha : C.inf.1.valuation t ^ D C.inf ≠ 0 := zpow_ne_zero _ hvt0
    have hlt : C.inf.1.valuation t ^ D C.inf * C.inf.1.valuation t <
        C.inf.1.valuation t ^ D C.inf := by
      have := mul_lt_mul_of_pos_left ht.1 (zero_lt_iff.2 ha)
      simpa using this
    exact absurd hle (not_le.2 hlt)
  obtain ⟨j, hj⟩ := hj
  have hFL : C.FunctionSubfieldOver ⊥ ≤ C.FunctionSubfieldOver (k0 K k Ω) := by
    unfold Cv.FunctionSubfieldOver
    exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
      (fun a ha => (bot_le : (⊥ : IntermediateField K Ω) ≤ k0 K k Ω) ha)))
  set x := t ^ (-(1 - j)) with hx
  have hxL : x ∈ C.FunctionSubfieldOver (k0 K k Ω) := zpow_mem (hFL htL) _
  have hXk : IsRationalRepartition k C (Finsupp.single C.inf x) := by
    unfold IsRationalRepartition
    intro V
    by_cases hV : C.inf = V
    · rw [Finsupp.single_apply, if_pos hV]; exact ⟨hxL, fun _ => hV ▸ hinf⟩
    · rw [Finsupp.single_apply, if_neg hV]; exact ⟨zero_mem _, fun h0 => absurd rfl h0⟩
  have h0 := hpr _ hXk
  unfold CoordinateDerivation₂.pr at h0
  rw [Finsupp.sum_single_index (by rw [zero_mul, residue_zero₂ hp hU hC Δ]),
    ((hCa p K k Ω hp hU C hC Δ).2.2.2.2.2.2 C.inf (x * h)).2 t ht, mul_div_assoc, ← hg, hx,
] at h0
  have hs := LaurentCoefficientShift.shift hc ht (1 - j) j g
  rw [show j + (1 - j) = 1 by ring] at hs
  rw [hs] at h0
  exact hj h0

end PadicSections.G.Mv
