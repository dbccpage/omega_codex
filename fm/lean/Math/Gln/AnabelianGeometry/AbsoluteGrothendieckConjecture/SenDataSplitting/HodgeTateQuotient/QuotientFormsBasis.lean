import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HodgeTateQuotient.QuotientForms

namespace AbsoluteGrothendieck.W71.HodgeTateQuotient₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e d0 h0 : ℕ}

def quotientFormFamily (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (s : padicRationalSpace p h0 →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)) {m : ℕ}
    (μ : Fin m → Fin (d + 1) ⊕ Fin e → ℂ_[p]) {k : Fin m → ℤ} {e0 : ℕ} (eq : Fin e0 ≃ {i // k i = 0}) :
    Fin (d0 + 1) ⊕ Fin e0 → padicRationalSpace p h0 → ℂ_[p] :=
  Sum.elim (fun j => ⇑(formThroughSection c ι s j)) (fun l => ⇑(combinationThroughSection c up s (μ (eq l).1)))

variable {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem linearIndependent_quotientFormFamily (hHT : openActionHodgeTateData p d e act c up) (ι : Fin (d0 + 1) ↪ Fin (d + 1))
    (q : padicRationalSpace p (d + 1 + e) →ₗ[ℚ_[p]] padicRationalSpace p h0) (s : padicRationalSpace p h0 →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))
    (hs : ∀ b, q (s b) = b) (hker : ∀ a, q a = 0 ↔ a ∈ commonKernelOfForms c hHT.2.2.1 ι) {m : ℕ}
    {f : Fin m → padicRationalSpace p (d + 1 + e) → ℂ_[p]} {k : Fin m → ℤ} {μ : Fin m → Fin (d + 1) ⊕ Fin e → ℂ_[p]}
    (hli : LinearIndependent ℂ_[p] f) (hμ : ∀ i, f i = ∑ t, μ i t • ⇑(combinedFormFamily c up t))
    (hco : ∀ i t, combinedFormWeight d e t ≠ k i → μ i t = 0)
    (hFA : ∀ i, ∀ a ∈ commonKernelOfForms c hHT.2.2.1 ι, formCombination c up (μ i) a = 0)
    {e0 : ℕ} (eq : Fin e0 ≃ {i // k i = 0}) : LinearIndependent ℂ_[p] (quotientFormFamily c up ι s μ eq) := by
  apply LinearIndependent.of_comp (LinearMap.funLeft ℂ_[p] ℂ_[p] q)
  have e1 : (LinearMap.funLeft ℂ_[p] ℂ_[p] q) ∘ quotientFormFamily c up ι s μ eq =
      Sum.elim (fun j => ⇑(c (ι j))) (fun l => f (eq l).1) := by
    funext x
    cases x with
    | inl j =>
      funext a
      exact (formThroughSection_q hHT.2.2.1 ι q s hs hker j a).symm
    | inr l =>
      funext a
      show combinationThroughSection c up s (μ (eq l).1) (q a) = f (eq l).1 a
      rw [combinationThroughSection_q q s hs hker _ (hFA _) a, formCombination_coe, hμ]
  rw [e1]
  refine LinearIndependent.sum_type ?_ ?_ ?_
  · exact (linearIndependent_combinedFormFamily hHT).comp (fun j => Sum.inl (ι j)) (Sum.inl_injective.comp ι.injective)
  · exact hli.comp (fun l => (eq l).1) (Subtype.val_injective.comp eq.injective)
  · have hd := (linearIndependent_combinedFormFamily hHT).disjoint_span_image Set.isCompl_range_inl_range_inr.disjoint
    refine hd.mono (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl (ι j), ⟨ι j, rfl⟩, rfl⟩
    · rintro _ ⟨l, rfl⟩
      have hz : ∀ j, μ (eq l).1 (Sum.inl j) = 0 := fun j => hco _ _ (by simp [combinedFormWeight, (eq l).2])
      show f (eq l).1 ∈ _
      rw [hμ, Fintype.sum_sum_type]
      simp only [hz, zero_smul, Finset.sum_const_zero, zero_add]
      exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr t, ⟨t, rfl⟩, rfl⟩)

theorem quotientFormFamily_spans (hHT : openActionHodgeTateData p d e act c up) (ι : Fin (d0 + 1) ↪ Fin (d + 1))
    (q : padicRationalSpace p (d + 1 + e) →ₗ[ℚ_[p]] padicRationalSpace p h0) (s : padicRationalSpace p h0 →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))
    (hs : ∀ b, q (s b) = b) (hker : ∀ a, q a = 0 ↔ a ∈ commonKernelOfForms c hHT.2.2.1 ι) {m : ℕ}
    {f : Fin m → padicRationalSpace p (d + 1 + e) → ℂ_[p]} {k : Fin m → ℤ} {μ : Fin m → Fin (d + 1) ⊕ Fin e → ℂ_[p]}
    (h01 : ∀ i, k i = 0 ∨ k i = 1)
    (hspan : Submodule.span ℂ_[p] (Set.range f) =
        Submodule.span ℂ_[p] (Set.range fun t => ⇑(combinedFormFamily c up t)) ⊓ functionsVanishingOn (commonKernelOfForms c hHT.2.2.1 ι))
    (hμ : ∀ i, f i = ∑ t, μ i t • ⇑(combinedFormFamily c up t)) (hco : ∀ i t, combinedFormWeight d e t ≠ k i → μ i t = 0)
    (hsat : ∀ i, k i = 1 → ∀ l, l ∉ Set.range ι → μ i (Sum.inl l) = 0)
    {e0 : ℕ} (eq : Fin e0 ≃ {i // k i = 0}) (i : Fin h0) :
    (fun b : padicRationalSpace p h0 => algebraMap ℚ_[p] ℂ_[p] (b i)) ∈
      Submodule.span ℂ_[p] (Set.range (quotientFormFamily c up ι s μ eq)) := by
  let gh : padicRationalSpace p (d + 1 + e) →+ ℂ_[p] :=
    (algebraMap ℚ_[p] ℂ_[p]).toAddMonoidHom.comp ((LinearMap.proj i).comp q).toAddMonoidHom
  have hgc : Continuous gh := AbsoluteGrothendieck.MultivariableSenOperator.Inst.continuous_algebraMap_padic_padicComplex₂.comp
    ((continuous_apply i).comp (LinearMap.continuous_of_finiteDimensional q))
  have hgS : ⇑gh ∈ Submodule.span ℂ_[p] (Set.range fun t => ⇑(combinedFormFamily c up t)) :=
    stdBasisDeterminedForm_mem_span (combinedFormFamily_L hHT) (linearIndependent_combinedFormFamily hHT) (by simp) (stdBasisDeterminedForms_of gh hgc)
  have hgE : ⇑gh ∈ Submodule.span ℂ_[p] (Set.range f) := by
    rw [hspan]
    refine Submodule.mem_inf.2 ⟨hgS, fun a ha => ?_⟩
    show algebraMap ℚ_[p] ℂ_[p] (q a i) = 0
    rw [(hker a).2 ha]
    simp
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hgE
  have hfs : ∀ s', (fun b => f s' (s b)) ∈ Submodule.span ℂ_[p] (Set.range (quotientFormFamily c up ι s μ eq)) := by
    intro s'
    rcases h01 s' with h0' | h1'
    · have e2 : (fun b => f s' (s b)) = quotientFormFamily c up ι s μ eq (Sum.inr (eq.symm ⟨s', h0'⟩)) := by
        funext b
        show _ = formCombination c up (μ (eq (eq.symm ⟨s', h0'⟩)).1) (s b)
        rw [formCombination_coe, ← hμ, Equiv.apply_symm_apply]
      rw [e2]
      exact Submodule.subset_span ⟨_, rfl⟩
    · have hz : ∀ l, μ s' (Sum.inr l) = 0 := fun l => hco s' _ (by simp [combinedFormWeight, h1'])
      have e2 : (fun b => f s' (s b)) =
          ∑ j, μ s' (Sum.inl (ι j)) • quotientFormFamily c up ι s μ eq (Sum.inl j) := by
        funext b
        rw [hμ s']
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, hz, zero_mul,
          Finset.sum_const_zero, add_zero]
        symm
        exact Fintype.sum_of_injective ι ι.injective _ _
          (fun l hl => by rw [hsat s' h1' l hl, zero_mul]) (fun j => rfl)
      rw [e2]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have e3 : (fun b : padicRationalSpace p h0 => algebraMap ℚ_[p] ℂ_[p] (b i)) =
      ∑ s', β s' • (fun b => f s' (s b)) := by
    funext b
    have h1 := congrFun hβ (s b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1]
    show algebraMap ℚ_[p] ℂ_[p] (b i) = algebraMap ℚ_[p] ℂ_[p] (q (s b) i)
    rw [hs]
  rw [e3]
  exact Submodule.sum_mem _ fun s' _ => Submodule.smul_mem _ _ (hfs s')

end

end AbsoluteGrothendieck.W71.HodgeTateQuotient₂
