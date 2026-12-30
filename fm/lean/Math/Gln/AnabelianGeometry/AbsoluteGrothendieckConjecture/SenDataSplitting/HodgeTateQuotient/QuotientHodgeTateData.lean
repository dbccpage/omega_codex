import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HodgeTateQuotient.QuotientFormsBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.SenDataStatements

namespace AbsoluteGrothendieck.W71.HodgeTateQuotient₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem combinedFormFamily_cont {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    (t : Fin (d + 1) ⊕ Fin e) : Continuous (combinedFormFamily c up t) := by
  cases t with
  | inl j => exact hHT.2.2.1 j
  | inr l => exact hHT.2.2.2.1 l

theorem hodgeTateQuotientExists_of_three_le (hp3 : 3 ≤ p) : AbsoluteGrothendieck.W71.TorsionTranslateSplitting.hodgeTateQuotientExists p := by
  intro d e act c up hHT d0 ι hsat
  have hp : p ≠ 2 := by omega
  obtain ⟨h0, q, actB, hG, hqi, hqo, hker, heq⟩ :=
    exists_equivariant_lattice_quotient_map (commonKernelOfForms c hHT.2.2.1 ι) act hHT.1 (fun σ hσ a ha => commonKernelOfForms_st hHT ι σ hσ a ha)
  have hsurj : Function.Surjective q := by
    intro b
    obtain ⟨t, w, ht, hw⟩ := exists_smul_eq_padicIntVecCast b
    obtain ⟨a, -, ha⟩ := hqo (padicIntVecCast w) (fun i => (w i).2)
    refine ⟨t⁻¹ • a, ?_⟩
    rw [map_smul, ha, ← hw, smul_smul, inv_mul_cancel₀ ht, one_smul]
  obtain ⟨s, hs'⟩ := LinearMap.exists_rightInverse_of_surjective q (LinearMap.range_eq_top.2 hsurj)
  have hs : ∀ b, q (s b) = b := fun b => LinearMap.congr_fun hs' b
  have hsc : Continuous s := LinearMap.continuous_of_finiteDimensional s
  have hqc : Continuous q := LinearMap.continuous_of_finiteDimensional q
  obtain ⟨m, f, k, μ, h01, hwt, hli, hspan, hμ, hco, hsat'⟩ := exists_weight_basis_annihilator hp hHT ι hsat
  have hFA : ∀ i, ∀ a ∈ commonKernelOfForms c hHT.2.2.1 ι, formCombination c up (μ i) a = 0 := fun i a ha => by
    rw [formCombination_coe, ← hμ]
    have hm : f i ∈ Submodule.span ℂ_[p] (Set.range f) := Submodule.subset_span ⟨i, rfl⟩
    rw [hspan] at hm
    exact (Submodule.mem_inf.1 hm).2 a ha
  obtain ⟨e0, he0⟩ : ∃ e0, Fintype.card {i // k i = 0} = e0 := ⟨_, rfl⟩
  have hLF : ∀ x, quotientFormFamily c up ι s μ (Fintype.equivFinOfCardEq he0).symm x ∈ stdBasisDeterminedForms h0 := by
    intro x
    cases x with
    | inl j => exact stdBasisDeterminedForms_of _ ((hHT.2.2.1 (ι j)).comp hsc)
    | inr l => exact stdBasisDeterminedForms_of _ ((formCombination_cont (combinedFormFamily_cont hHT) _).comp hsc)
  have hLI := linearIndependent_quotientFormFamily hHT ι q s hs hker hli hμ hco hFA (Fintype.equivFinOfCardEq he0).symm
  have hle := card_le_of_linearIndependent_stdBasisForms hLF hLI
  have hge := le_card_of_coord_mem_span (quotientFormFamily_spans hHT ι q s hs hker h01 hspan hμ hco hsat'
    (Fintype.equivFinOfCardEq he0).symm)
  simp only [Fintype.card_sum, Fintype.card_fin] at hle hge
  have hh : h0 = d0 + 1 + e0 := by omega
  subst hh
  have hB : ∀ σ b, actB σ b = q (act σ (s b)) := fun σ b => by rw [heq, hs]
  refine ⟨e0, actB, formThroughSection c ι s, fun l => combinationThroughSection c up s (μ ((Fintype.equivFinOfCardEq he0).symm l).1),
    q, ⟨?_, ?_, fun j => (hHT.2.2.1 (ι j)).comp hsc,
      fun l => (formCombination_cont (combinedFormFamily_cont hHT) _).comp hsc, ?_, ?_, ?_, ?_⟩, hqi, hqo, heq,
    fun j a => formThroughSection_q hHT.2.2.1 ι q s hs hker j a, fun l => ⟨fun t => μ ((Fintype.equivFinOfCardEq he0).symm l).1 (Sum.inr t), fun a => ?_⟩⟩
  · intro σ b hb i
    obtain ⟨a, ha, rfl⟩ := hqo b hb
    rw [← heq]
    exact hqi _ (hHT.1 σ a ha) i
  · intro b
    have e1 : (fun σ => actB σ b) = fun σ => q (act σ (s b)) := funext fun σ => hB σ b
    rw [e1]
    exact hqc.comp (hHT.2.1 (s b))
  · intro b hb
    have hA : s b ∈ commonKernelOfForms c hHT.2.2.1 ι := fun j => hb j
    rw [← hs b, (hker _).2 hA]
  · intro σ hσ j b
    rw [hG] at hσ
    rw [hB, ← formThroughSection_q hHT.2.2.1 ι q s hs hker j]
    exact hHT.2.2.2.2.2.1 σ hσ (ι j) (s b)
  · intro σ hσ l b
    rw [hG] at hσ
    set i := ((Fintype.equivFinOfCardEq he0).symm l).1 with hi
    have hk0 : k i = 0 := ((Fintype.equivFinOfCardEq he0).symm l).2
    have hw := hwt i σ hσ (s b)
    simp only [hk0, CleanQuotientHodgeTate.cl_chi_zero, one_mul] at hw
    rw [hB, combinationThroughSection_q q s hs hker _ (hFA _)]
    calc formCombination c up (μ i) (act σ (s b)) = f i (act σ (s b)) := by rw [formCombination_coe, ← hμ]
      _ = σ • f i (s b) := hw
      _ = σ • combinationThroughSection c up s (μ i) b := by
        show _ = σ • formCombination c up (μ i) (s b)
        rw [formCombination_coe, ← hμ]
  · intro lc lu hl
    have h0 : ∑ x, Sum.elim lc lu x • quotientFormFamily c up ι s μ (Fintype.equivFinOfCardEq he0).symm x = 0 := by
      funext b
      have := hl b
      simpa [Fintype.sum_sum_type, quotientFormFamily, Finset.sum_apply] using this
    have hz := Fintype.linearIndependent_iff.mp hLI _ h0
    exact ⟨funext fun j => hz (Sum.inl j), funext fun l => hz (Sum.inr l)⟩
  · have hz : ∀ j, μ ((Fintype.equivFinOfCardEq he0).symm l).1 (Sum.inl j) = 0 := fun j =>
      hco _ _ (by simp [combinedFormWeight, ((Fintype.equivFinOfCardEq he0).symm l).2])
    rw [combinationThroughSection_q q s hs hker _ (hFA _) a, formCombination_coe]
    simp [Fintype.sum_sum_type, Finset.sum_apply, combinedFormFamily, hz]

end

end AbsoluteGrothendieck.W71.HodgeTateQuotient₂
