import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ClosedPairs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace HE

theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem₆ {F : Type} [Field F] (W : ValuationSubring F) (y : F) :
    W.valuation y < 1 ↔ (y = 0 ∨ y⁻¹ ∉ W) := by
  by_cases hy : y = 0
  · simp [hy]
  · have hy' : y⁻¹ ≠ 0 := inv_ne_zero hy
    have h1 := (W.valuation.one_lt_val_iff hy')
    rw [inv_inv] at h1
    rw [← h1, ← ValuationSubring.valuation_le_one_iff]
    simp [hy, not_le]

theorem valuation_comap_lt_one_iff₈ {F : Type} [Field F] (W : ValuationSubring F) (s : F →+* F) (y : F) :
    (W.comap s).valuation y < 1 ↔ W.valuation (s y) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₆, valuation_lt_one_iff_eq_zero_or_inv_not_mem₆, ValuationSubring.mem_comap]
  simp [map_inv₀]

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)

omit [Fact p.Prime] in
theorem absoluteGalois_apply_mem_kSet {E : Type} [Field E] (g : GK E) {c : Cl E} (hc : c ∈ kSet (K := E) p) :
    g c ∈ kSet (K := E) p := by
  obtain ⟨n, hn, h⟩ := hc
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem mem_act_iff_inv_apply_mem {E : Type} [Field E] (g : GK E) (W : ValuationSubring (Cl E)) (a : Cl E) :
    a ∈ act g W ↔ g⁻¹ a ∈ W := by
  unfold act
  rw [ValuationSubring.mem_comap]
  rfl

theorem isFrobeniusAt_conj_act {E : Type} [Field E] {x : GK E} {W : ValuationSubring (Cl E)} {n : ℕ}
    (h : Fr p x W n) (c : GK E) : Fr p (c * x * c⁻¹) (act c W) n := by
  refine ⟨h.1, ?_, ?_⟩
  · intro a
    rw [mem_act_iff_inv_apply_mem, mem_act_iff_inv_apply_mem]
    have := h.2.1 (c⁻¹ a)
    simpa [AlgEquiv.mul_apply] using this
  · intro a ha
    rw [mem_act_iff_inv_apply_mem] at ha
    unfold act
    rw [valuation_comap_lt_one_iff₈]
    have := h.2.2 _ ha
    have e : (c.symm : Cl E →+* Cl E) ((c * x * c⁻¹) a - a ^ p ^ n) = x (c⁻¹ a) - (c⁻¹ a) ^ p ^ n := by
      simp [AlgEquiv.mul_apply, map_sub, map_pow, AlgEquiv.aut_inv]
    rw [e]
    exact this

theorem conj_snd_mem_partnerGeneratingSet (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om)
    (S : Set (ValuationSubring K)) (c : RatFuncZModGaloisGroup p) (hc : c ∈ ConstantsFixingSubgroup₂ p D e1 k0) (q : GK K × RatFuncZModGaloisGroup p)
    (hq : q ∈ partnerGeneratingSet p D e1 t H k0 S) :
    (q.1, c * q.2 * c⁻¹) ∈ partnerGeneratingSet p D e1 t H k0 S := by
  obtain ⟨h1, h2, u, hu, hS, n, hF, i, hti, hki, W, hW, cv, hcv, hv, j, hj, hjr, hje, hjc⟩ := hq
  have hfix : ∀ z ∈ k0, c (e1 z) = e1 z := by
    intro z hz
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hc _
      (IntermediateField.subset_adjoin _ _ ⟨z, hz, rfl⟩)
  have hinv : ∀ y : RatFuncZModClosure p, c⁻¹ (c y) = y := fun y => by simp [AlgEquiv.aut_inv]
  have hinv2 : ∀ y : RatFuncZModClosure p, c (c⁻¹ y) = y := fun y => by simp [AlgEquiv.aut_inv]
  refine ⟨h1, (ConstantsFixingSubgroup₂ p D e1 k0).mul_mem ((ConstantsFixingSubgroup₂ p D e1 k0).mul_mem hc h2)
    ((ConstantsFixingSubgroup₂ p D e1 k0).inv_mem hc), u, hu, hS, n, hF, i, hti, hki, act c W,
    isFrobeniusAt_conj_act p hW c, c cv, absoluteGalois_apply_mem_kSet p c hcv, ?_, fun y => j (c⁻¹ y), ?_, ?_, ?_, ?_⟩
  · have hX : c⁻¹ (cX p) = cX p := by
      unfold cX
      exact AlgEquiv.commutes _ _
    unfold act at *
    rw [valuation_comap_lt_one_iff₈]
    have e : (c.symm : RatFuncZModClosure p →+* RatFuncZModClosure p) (cX p - c cv) = cX p - cv := by
      have := hX
      simp only [AlgEquiv.aut_inv] at this
      simp [map_sub, this]
    rw [e]
    exact hv
  · refine ⟨fun y hy => hj.mapsTo (absoluteGalois_apply_mem_kSet p c⁻¹ hy), ?_, ?_⟩
    · intro y hy y' hy' h
      have := hj.injOn (absoluteGalois_apply_mem_kSet p c⁻¹ hy) (absoluteGalois_apply_mem_kSet p c⁻¹ hy') h
      rw [← hinv2 y, ← hinv2 y', this]
    · intro w hw
      obtain ⟨y, hy, rfl⟩ := hj.surjOn hw
      exact ⟨c y, absoluteGalois_apply_mem_kSet p c hy, by simp only [hinv]⟩
  · intro y hy y' hy'
    have := hjr _ (absoluteGalois_apply_mem_kSet p c⁻¹ hy) _ (absoluteGalois_apply_mem_kSet p c⁻¹ hy')
    simpa [map_add, map_mul] using this
  · intro z hz
    have : c⁻¹ (e1 z) = e1 z := by
      calc c⁻¹ (e1 z) = c⁻¹ (c (e1 z)) := by rw [hfix z hz]
        _ = e1 z := hinv _
    simp only [this]
    exact hje z hz
  · simp only [hinv]
    exact hjc

theorem partnerConjRightStable_holds : PartnerConjRightStable := by
  intro p _ K _ D e1 t H k0 g x hgx c hc
  have := map_mem_partnerPairLimitSet_of_continuous p D e1 t H k0 (fun q => (q.1, c * q.2 * c⁻¹))
    (continuous_fst.prodMk ((continuous_const.mul continuous_snd).mul continuous_const))
    ∅ Set.finite_empty (fun S _ _ q hq => conj_snd_mem_partnerGeneratingSet p D e1 t H k0 S c hc q hq) (g, x) hgx
  exact this

end HE
end G
end PadicSections

end
