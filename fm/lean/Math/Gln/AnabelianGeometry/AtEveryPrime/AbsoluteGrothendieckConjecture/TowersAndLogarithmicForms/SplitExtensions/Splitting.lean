import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Splitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Section
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Twist

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem markedExtension_splits_atEveryPrime (hp : 2 ≤ p) : AbsoluteGrothendieck.CrossedProductTowers.MarkedExtensionSplits₂ p := by
  intro G1 E _ _ _ _ _ _ pr n α β x hprc hsurj hP hM hmk hG1c c
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1
    (by rw [MonoidHom.coe_ker]; exact (isClosed_singleton.preimage hprc).isCompact)
  have : CompactSpace G1 := isCompact_iff_compactSpace.1 hG1c.isCompact
  have hn : 3 ≤ n := by have := hM.2.1; omega
  obtain ⟨c2, hc2⟩ : ∃ c2 : Fin n, c2 ≠ c := by
    by_contra h
    push Not at h
    have : Fintype.card (Fin n) ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
    simp at this; omega
  obtain ⟨c3, hc3, hc32⟩ : ∃ c3 : Fin n, c3 ≠ c ∧ c3 ≠ c2 := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (Fin n)) ⊆ {c, c2} := fun d _ => by
      by_cases hd : d = c
      · simp [hd]
      · simp [h d hd]
    have := Finset.card_le_card this
    simp at this
    have := Finset.card_le_two (a := c) (b := c2)
    omega
  obtain ⟨l, hl, hlx⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_ex p hM
    (fun d => (if d = c then 1 else 0) - (if d = c3 then 1 else 0)) (by simp [Finset.sum_sub_distrib])
  have hlc : l (x c) = 1 := by rw [hlx]; simp [hc3.symm]
  have hlc2 : l (x c2) = 0 := by rw [hlx]; simp [hc2, hc32.symm]
  set T := normalizingSectionSet pr x l c c2 with hT
  have : CompactSpace T := isCompact_iff_compactSpace.1 (isClosed_normalizingSectionSet pr x l c c2 hl).isCompact
  let f : T → G1 := fun t => pr t
  have hf : Function.Bijective f := by
    refine ⟨fun t t' h => Subtype.ext (normalizingSectionSet_injOn_atEveryPrime pr x l c c2 hp hP hM hl hlc hlc2 t.2 t'.2 h), fun σ => ?_⟩
    obtain ⟨t, ht, htσ⟩ := normalizingSectionSet_surjOn pr x l c c2 hsurj hmk hl hlc σ
    exact ⟨⟨t, ht⟩, htσ⟩
  have hfc : Continuous (Equiv.ofBijective f hf) := hprc.comp continuous_subtype_val
  set h := hfc.homeoOfEquivCompactToT2 with hh
  have hpr : ∀ σ, pr (h.symm σ : E) = σ := fun σ => by
    have := h.apply_symm_apply σ
    rw [hh, Continuous.homeoOfEquivCompactToT2] at this
    exact this
  let s : G1 →* E := MonoidHom.mk' (fun σ => (h.symm σ : E)) (fun σ τ => by
    refine normalizingSectionSet_injOn_atEveryPrime pr x l c c2 hp hP hM hl hlc hlc2 (h.symm (σ * τ)).2
      (mul_mem_normalizingSectionSet pr x l c c2 hM hmk hl (h.symm σ).2 (h.symm τ).2) ?_
    rw [hpr, map_mul, hpr, hpr])
  refine ⟨s, continuous_subtype_val.comp h.symm.continuous, hpr, fun σ => ?_⟩
  obtain ⟨z, hz, hzs⟩ := (h.symm σ).2.1
  exact ⟨z, hz, hzs⟩

theorem genusZero_twist_normalizes_cusp_atEveryPrime (hp : 2 ≤ p) : AbsoluteGrothendieck.CrossedProductTowers.GenusZeroTwistNormalizesCusp p := genusZero_twist_normalizes_cusp_of_splits_atEveryPrime hp (markedExtension_splits_atEveryPrime hp)

end

end AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
