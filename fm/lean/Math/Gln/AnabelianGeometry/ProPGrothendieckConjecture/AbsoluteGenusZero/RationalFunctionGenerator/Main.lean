import Mathlib.FieldTheory.RatFunc.IntermediateField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InertiaSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField Polynomial

theorem natDegree_le_one_of_adjoin_eq_top {k : Type} [Field k] (f : RatFunc k) (h : k⟮f⟯ = ⊤) :
    f.num.natDegree ≤ 1 ∧ f.denom.natDegree ≤ 1 := by
  have h1 := f.finrank_eq_max_natDegree
  rw [h, IntermediateField.finrank_top] at h1
  exact ⟨h1 ▸ le_max_left _ _, h1 ▸ le_max_right _ _⟩

theorem metabelianQuotients_holds₄ : RationalGeneratorsMoebiusRelated := by
  intro k F _ _ _ w w' hw hE
  let e := RatFunc.algEquivOfTranscendental w hw
  let φ : RatFunc k →ₐ[k] F := (k⟮w⟯.val).comp e.toAlgHom
  have hm : w' ∈ k⟮w⟯ := hE ▸ mem_adjoin_simple_self k w'
  let f : RatFunc k := e.symm ⟨w', hm⟩
  have hf : φ f = w' := by simp [φ, f]
  have hX : φ RatFunc.X = w := RatFunc.algEquivOfTranscendental_X w hw
  have htop : k⟮f⟯ = ⊤ := by
    rw [← RatFunc.adjoin_X]
    apply IntermediateField.map_injective φ
    rw [adjoin_map, adjoin_map, Set.image_singleton, Set.image_singleton, hf, hX, hE]
  obtain ⟨hn, hd⟩ := natDegree_le_one_of_adjoin_eq_top f htop
  have hv : w' = aeval w f.num / aeval w f.denom :=
    hf.symm.trans (RatFunc.algEquivOfTranscendental_apply w hw f)
  have hd0 : aeval w f.denom ≠ 0 := fun h => hw ⟨f.denom, f.denom_ne_zero, h⟩
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hn
  obtain ⟨c, d, hcd⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  rw [eq_div_iff hd0] at hv
  rw [hcd] at hd0
  rw [hab, hcd] at hv
  simp only [map_add, map_mul, aeval_C, aeval_X] at hv hd0
  refine ⟨a, b, c, d, fun hdet => ?_, by simpa only [Algebra.smul_def] using hv⟩
  have hdet' : algebraMap k F a * algebraMap k F d = algebraMap k F b * algebraMap k F c := by
    rw [← map_mul, ← map_mul, hdet]
  have hc : ∃ s : k, algebraMap k F s = w' := by
    by_cases h0 : c = 0
    · have hd1 : algebraMap k F d ≠ 0 := by simpa [h0] using hd0
      refine ⟨b / d, ?_⟩
      rw [map_div₀, div_eq_iff hd1]
      apply mul_right_cancel₀ hd0
      linear_combination (-algebraMap k F d) * hv - w * hdet'
    · have hc1 : algebraMap k F c ≠ 0 := by simpa using h0
      refine ⟨a / c, ?_⟩
      rw [map_div₀, div_eq_iff hc1]
      apply mul_right_cancel₀ hd0
      linear_combination (-algebraMap k F c) * hv + hdet'
  have hb : k⟮w'⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr hc)
  have hw0 : w ∈ (⊥ : IntermediateField k F) := hb ▸ hE ▸ mem_adjoin_simple_self k w
  obtain ⟨s, hs⟩ := mem_bot.mp hw0
  exact hw (hs ▸ isAlgebraic_algebraMap s)

theorem transcendental_X_and_adjoin_X_eq_adjoin_inv : Transcendental ℂ (RatFunc.X : RatFunc ℂ) ∧
    ℂ⟮(RatFunc.X : RatFunc ℂ)⟯ = ℂ⟮(RatFunc.X : RatFunc ℂ)⁻¹⟯ := by
  refine ⟨RatFunc.transcendental_X, le_antisymm ?_ ?_⟩
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self ℂ (RatFunc.X : RatFunc ℂ)⁻¹)
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self ℂ _)

end ProPGrothendieck.AbsoluteGenusZero
