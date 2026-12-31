import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Uniqueness

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.LaurentExpansionUniqueness PadicSections.G.LaurentExpansionExistence

theorem laurentExpansion_Cf_holds : CurveWithFormSecondClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC V t ht
  have hff : B.IsFunField Ω C.F := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hres : ∀ u ∈ V.1, ∃ a : Ω, V.1.valuation (u - algebraMap Ω C.F a) < 1 :=
    fun u hu => PadicSections.G.LaurentExpansionInduction.resid V hff hΩ ht hu
  have hex : ∀ (f : C.F) (M : ℤ), V.1.valuation f ≤ V.1.valuation t ^ (-M) →
      IsLaurentExpansionWithBound V t f (co V t f M) M :=
    fun f M hf => exist V ht hres hf
  have hbound : ∀ f : C.F, ∃ M : ℤ, V.1.valuation f ≤ V.1.valuation t ^ (-M) := by
    intro f
    by_cases hf : f = 0
    · exact ⟨0, by rw [hf, map_zero]; exact zero_le⟩
    · obtain ⟨n, hn⟩ := PadicSections.G.LaurentExpansionInduction.arch V hff ht (inv_ne_zero hf)
      refine ⟨n, ?_⟩
      rw [map_inv₀] at hn
      rw [zpow_neg, zpow_natCast]
      have hvf : V.1.valuation f ≠ 0 := (Valuation.ne_zero_iff _).2 hf
      have hvt : V.1.valuation t ^ n ≠ 0 := pow_ne_zero _ (PadicSections.B.Voc_unif_ne_zero V ht)
      calc V.1.valuation f = V.1.valuation f * V.1.valuation t ^ n * (V.1.valuation t ^ n)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hvt, mul_one]
        _ ≤ V.1.valuation f * (V.1.valuation f)⁻¹ * (V.1.valuation t ^ n)⁻¹ :=
            mul_le_mul' (mul_le_mul' le_rfl hn) le_rfl
        _ = (V.1.valuation t ^ n)⁻¹ := by rw [mul_inv_cancel₀ hvf, one_mul]
  have hcf : ∀ (f : C.F) (a : ℤ → Ω) (M : ℤ), IsLaurentExpansionWithBound V t f a M → ∀ j, C.cf V t j f = a j := by
    intro f a M h j
    have hE : ∃ a, C.IsExp V t f a := ⟨a, M, h⟩
    unfold Cv.cf
    rw [dif_pos hE]
    obtain ⟨M', hM'⟩ := hE.choose_spec
    exact congrFun (at_uniq V ht hM' h) j
  refine ⟨fun f => ?_, fun j b f f' => ?_, fun f N => ?_, fun f hf => ?_⟩
  · obtain ⟨M, hM⟩ := hbound f
    refine ⟨co V t f M, ⟨M, hex f M hM⟩, fun a' ha' => ?_⟩
    obtain ⟨M', h'⟩ := ha'
    exact (at_uniq V ht (hex f M hM) h').symm
  · obtain ⟨M1, h1⟩ := hbound f
    obtain ⟨M2, h2⟩ := hbound f'
    have g1 := at_any V (hex f M1 h1) (N := max M1 M2) (fun i hi => (hex f M1 h1).1 i (by omega))
    have g2 := at_any V (hex f' M2 h2) (N := max M1 M2) (fun i hi => (hex f' M2 h2).1 i (by omega))
    have g3 := at_lin V b g1 g2
    rw [hcf _ _ _ g3 j, hcf _ _ _ g1 j, hcf _ _ _ g2 j]
  · obtain ⟨M, hM⟩ := hbound f
    have h := hex f M hM
    constructor
    · intro hf j hj
      have h' := hex f N hf
      rw [hcf _ _ _ h' j]
      exact h'.1 j hj
    · intro hz
      exact at_ord V ht h N (fun j hj => (hcf _ _ _ h j).symm.trans (hz j hj))
  · have hf1 : V.1.valuation f ≤ V.1.valuation t ^ (-(0 : ℤ)) := by
      rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff f).2 hf
    have h := hex f 0 hf1
    have h0 := h.2 0
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zpow_zero, mul_one,
      zero_add, zpow_one] at h0
    have hE := hres f hf
    unfold Cv.vl
    rw [dif_pos hE, hcf _ _ _ h 0]
    apply const_eq V
    have e : algebraMap Ω C.F hE.choose - algebraMap Ω C.F (co V t f 0 0) =
        (f - algebraMap Ω C.F (co V t f 0 0)) - (f - algebraMap Ω C.F hE.choose) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt h0 ht.1) hE.choose_spec)

end PadicSections.G.ThetaVarieties
