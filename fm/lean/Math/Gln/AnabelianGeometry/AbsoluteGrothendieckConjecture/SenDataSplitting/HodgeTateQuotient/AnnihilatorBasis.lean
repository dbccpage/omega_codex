import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HodgeTateQuotient.WeightFormFamily

namespace AbsoluteGrothendieck.W71.HodgeTateQuotient₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}

def commonKernelOfForms (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (hc : ∀ j, Continuous (c j)) {d0 : ℕ}
    (ι : Fin (d0 + 1) ↪ Fin (d + 1)) : Submodule ℚ_[p] (padicRationalSpace p (d + 1 + e)) where
  carrier := {a | ∀ j, c (ι j) a = 0}
  add_mem' := fun {a b} ha hb j => by
    show c (ι j) (a + b) = 0
    rw [map_add, ha j, hb j, add_zero]
  zero_mem' := fun j => map_zero _
  smul_mem' := fun t a ha j => by
    show c (ι j) (t • a) = 0
    rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_map_padic_smul₂ _ (hc _), ha j, mul_zero]

def functionsVanishingOn {h : ℕ} (A : Submodule ℚ_[p] (padicRationalSpace p h)) : Submodule ℂ_[p] (padicRationalSpace p h → ℂ_[p]) where
  carrier := {f | ∀ a ∈ A, f a = 0}
  add_mem' := fun {f g} hf hg a ha => by
    show f a + g a = 0
    rw [hf a ha, hg a ha, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun t f hf a ha => by
    show t • f a = 0
    rw [hf a ha, smul_zero]

theorem inertia_smul_zero₃ (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)

variable {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem commonKernelOfForms_st (hHT : openActionHodgeTateData p d e act c up) {d0 : ℕ} (ι : Fin (d0 + 1) ↪ Fin (d + 1))
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (a : padicRationalSpace p (d + 1 + e)) (ha : a ∈ commonKernelOfForms c hHT.2.2.1 ι) :
    act σ a ∈ commonKernelOfForms c hHT.2.2.1 ι := fun j => by
  rw [hHT.2.2.2.2.2.1 σ hσ (ι j) a, ha j, inertia_smul_zero₃, mul_zero]

theorem exists_weight_basis_annihilator (hp : p ≠ 2) (hHT : openActionHodgeTateData p d e act c up) {d0 : ℕ} (ι : Fin (d0 + 1) ↪ Fin (d + 1))
    (hsat : ∀ la : Fin (d + 1) → ℂ_[p], (∀ a, (∀ j, c (ι j) a = 0) → ∑ l, la l * c l a = 0) →
      ∀ l, l ∉ Set.range ι → la l = 0) :
    ∃ (m : ℕ) (f : Fin m → padicRationalSpace p (d + 1 + e) → ℂ_[p]) (k : Fin m → ℤ)
      (μ : Fin m → Fin (d + 1) ⊕ Fin e → ℂ_[p]),
      (∀ i, k i = 0 ∨ k i = 1) ∧ (∀ i, WtA p (fun σ => ⇑(act σ)) act.G (k i) (f i)) ∧
      LinearIndependent ℂ_[p] f ∧
      Submodule.span ℂ_[p] (Set.range f) =
        Submodule.span ℂ_[p] (Set.range fun t => ⇑(combinedFormFamily c up t)) ⊓ functionsVanishingOn (commonKernelOfForms c hHT.2.2.1 ι) ∧
      (∀ i, f i = ∑ t, μ i t • ⇑(combinedFormFamily c up t)) ∧ (∀ i t, combinedFormWeight d e t ≠ k i → μ i t = 0) ∧
      ∀ i, k i = 1 → ∀ l, l ∉ Set.range ι → μ i (Sum.inl l) = 0 := by
  set S := Submodule.span ℂ_[p] (Set.range fun t => ⇑(combinedFormFamily c up t)) with hS
  set E0 := S ⊓ functionsVanishingOn (commonKernelOfForms c hHT.2.2.1 ι) with hE0
  have : FiniteDimensional ℂ_[p] S :=
    FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range fun t => ⇑(combinedFormFamily c up t))
  have hfin : FiniteDimensional ℂ_[p] E0 := Submodule.finiteDimensional_of_le inf_le_left
  have hWS : E0 ≤ WeightFunctionSpan p (fun σ => ⇑(act σ)) act.G {0, 1} := by
    refine inf_le_left.trans (Submodule.span_mono ?_)
    rintro _ ⟨t, rfl⟩
    refine ⟨combinedFormWeight d e t, ?_, combinedFormFamily_wt hHT t⟩
    cases t <;> simp [combinedFormWeight]
  have hst : ∀ σ ∈ act.G, ∀ f ∈ E0, (fun y => σ⁻¹ • f (act σ y)) ∈ E0 := by
    intro σ hσ f hf
    obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.1 hf
    refine Submodule.mem_inf.2 ⟨?_, fun a ha => ?_⟩
    · obtain ⟨μ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hf1
      rw [AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.twisted_action_sum_weightVectors p (fun σ => ⇑(act σ)) act.G _ _ (combinedFormFamily_wt hHT) σ hσ μ]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    · show σ⁻¹ • f (act σ a) = 0
      rw [hf2 _ (commonKernelOfForms_st hHT ι σ hσ a ha), inertia_smul_zero₃]
  obtain ⟨m, f, k, hk, hli, hsp⟩ :=
    AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.stableSubspaceWeightBasis_holds p (padicRationalSpace p (d + 1 + e)) (fun σ => ⇑(act σ)) act.G {0, 1} E0 hfin hWS hst
  have hfE : ∀ i, f i ∈ E0 := fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  have hμ : ∀ i, ∃ μ : Fin (d + 1) ⊕ Fin e → ℂ_[p], f i = ∑ t, μ t • ⇑(combinedFormFamily c up t) := fun i => by
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (Submodule.mem_inf.1 (hfE i)).1
    exact ⟨μ, hμ.symm⟩
  choose μ hμ using hμ
  have h01 : ∀ i, k i = 0 ∨ k i = 1 := fun i => by
    have := (hk i).1
    simpa using this
  have hco : ∀ i t, combinedFormWeight d e t ≠ k i → μ i t = 0 := fun i t ht =>
    coeff_eq_zero_of_weight_ne hp (fun σ => ⇑(act σ)) act.G_open _ (combinedFormWeight d e) (combinedFormFamily_wt hHT) (linearIndependent_combinedFormFamily hHT) (μ i) (k i)
      (by rw [← hμ i]; exact (hk i).2) t ht
  refine ⟨m, f, k, μ, h01, fun i => (hk i).2, hli, hsp, hμ, hco, fun i hi l hl => ?_⟩
  refine hsat (fun l => μ i (Sum.inl l)) (fun a ha => ?_) l hl
  have h0 := (Submodule.mem_inf.1 (hfE i)).2 a ha
  rw [hμ i] at h0
  have hz : ∀ l, μ i (Sum.inr l) = 0 := fun l => hco i (Sum.inr l) (by simp [combinedFormWeight, hi])
  simpa [Finset.sum_apply, Fintype.sum_sum_type, combinedFormFamily, hz] using h0

end

end AbsoluteGrothendieck.W71.HodgeTateQuotient₂
