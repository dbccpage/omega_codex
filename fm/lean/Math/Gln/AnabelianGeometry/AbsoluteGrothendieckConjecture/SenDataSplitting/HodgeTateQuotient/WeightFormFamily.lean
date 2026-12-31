import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HodgeTateQuotient.QuotientMapLattices

namespace AbsoluteGrothendieck.W71.HodgeTateQuotient₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem stdBasisDeterminedForm_mem_span {m : ℕ} {ι : Type} [Fintype ι] {F : ι → padicRationalSpace p m → ℂ_[p]}
    (hF : ∀ i, F i ∈ stdBasisDeterminedForms m) (hli : LinearIndependent ℂ_[p] F) (hc : Fintype.card ι = m)
    {g : padicRationalSpace p m → ℂ_[p]} (hg : g ∈ stdBasisDeterminedForms m) : g ∈ Submodule.span ℂ_[p] (Set.range F) := by
  have hspL : Submodule.span ℂ_[p] (Set.range F) ≤ stdBasisDeterminedForms m := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hF i
  have hli' : LinearIndependent ℂ_[p] (evalAtStdBasis m ∘ F) := by
    refine hli.map ?_
    rw [Submodule.disjoint_def]
    intro f hf hk
    exact evalAtStdBasis_inj (hspL hf) hk
  have htop := hli'.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fin_fun, hc])
  have hmem : evalAtStdBasis m g ∈ Submodule.span ℂ_[p] (Set.range (evalAtStdBasis m ∘ F)) := by
    rw [htop]; trivial
  rw [Set.range_comp, Submodule.span_image] at hmem
  obtain ⟨g', hg', he⟩ := hmem
  have h0 : g' - g = 0 := evalAtStdBasis_inj (sub_mem (hspL hg') hg) (by rw [map_sub, he, sub_self])
  rw [sub_eq_zero] at h0
  rwa [← h0]

theorem coeff_eq_zero_of_weight_ne (hp : p ≠ 2) {X ι : Type} [Fintype ι] (a : padicInertiaSubgroup p → X → X)
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (x : ι → X → ℂ_[p]) (kx : ι → ℤ)
    (hx : ∀ i, WtA p a H (kx i) (x i)) (hli : LinearIndependent ℂ_[p] x) (μ : ι → ℂ_[p]) (k : ℤ)
    (hf : WtA p a H k (∑ i, μ i • x i)) (i : ι) (hi : kx i ≠ k) : μ i = 0 := by
  refine AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hp H (k - kx i) (μ i) hH (sub_ne_zero.2 (Ne.symm hi)) fun σ hσ => ?_
  have hs := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.twisted_action_sum_weightVectors p a H x kx hx σ hσ μ
  have h2 : (fun y => σ⁻¹ • (∑ i, μ i • x i) (a σ y)) = ∑ i, (cyclotomicCharPow p σ k * μ i) • x i := by
    funext y
    rw [hf σ hσ y, CleanQuotientHodgeTate.cl_smul_mul, CleanQuotientHodgeTate.cl_fix_chi, CleanQuotientHodgeTate.cl_inv_smul_smul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have h3 : ∑ i, (σ⁻¹ • μ i * cyclotomicCharPow p σ (kx i) - cyclotomicCharPow p σ k * μ i) • x i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hs, h2, sub_self]
  have h4 := sub_eq_zero.1 (Fintype.linearIndependent_iff.mp hli _ h3 i)
  have h5 : μ i * cyclotomicCharPow p σ (kx i) = cyclotomicCharPow p σ k * σ • μ i := by
    have := congrArg (fun z => σ • z) h4
    simpa only [CleanQuotientHodgeTate.cl_smul_mul, CleanQuotientHodgeTate.cl_fix_chi, CleanQuotientHodgeTate.cl_smul_inv_smul] using this
  calc cyclotomicCharPow p σ (k - kx i) * σ • μ i
      = cyclotomicCharPow p σ (-kx i) * (cyclotomicCharPow p σ k * σ • μ i) := by
        rw [← mul_assoc, FreeProPHodgeTateWeights.chiPow_add, sub_eq_neg_add]
    _ = cyclotomicCharPow p σ (-kx i) * (μ i * cyclotomicCharPow p σ (kx i)) := by rw [h5]
    _ = μ i := by
        rw [mul_comm (μ i), ← mul_assoc, FreeProPHodgeTateWeights.chiPow_add, neg_add_cancel, FreeProPHodgeTateWeights.chiPow_zero,
          one_mul]

section
variable {d e : ℕ}

def combinedFormFamily (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) :
    Fin (d + 1) ⊕ Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]) := Sum.elim c up

def combinedFormWeight (d e : ℕ) : Fin (d + 1) ⊕ Fin e → ℤ := Sum.elim (fun _ => 1) (fun _ => 0)

variable {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem combinedFormFamily_wt (hHT : openActionHodgeTateData p d e act c up) (t : Fin (d + 1) ⊕ Fin e) :
    WtA p (fun σ => ⇑(act σ)) act.G (combinedFormWeight d e t) ⇑(combinedFormFamily c up t) := by
  intro σ hσ y
  cases t with
  | inl j =>
    show c j (act σ y) = cyclotomicCharPow p σ 1 * σ • c j y
    rw [AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction.ht_chi_one]
    exact hHT.2.2.2.2.2.1 σ hσ j y
  | inr l =>
    show up l (act σ y) = cyclotomicCharPow p σ 0 * σ • up l y
    rw [CleanQuotientHodgeTate.cl_chi_zero, one_mul]
    exact hHT.2.2.2.2.2.2.1 σ hσ l y

theorem linearIndependent_combinedFormFamily (hHT : openActionHodgeTateData p d e act c up) :
    LinearIndependent ℂ_[p] (fun t => ⇑(combinedFormFamily c up t)) := by
  rw [Fintype.linearIndependent_iff]
  intro L hL t
  have h := hHT.2.2.2.2.2.2.2 (fun j => L (Sum.inl j)) (fun l => L (Sum.inr l)) (fun a => by
    have := congrFun hL a
    simpa [Fintype.sum_sum_type, combinedFormFamily, Finset.sum_apply] using this)
  cases t with
  | inl j => exact congrFun h.1 j
  | inr l => exact congrFun h.2 l

theorem combinedFormFamily_L (hHT : openActionHodgeTateData p d e act c up) (t : Fin (d + 1) ⊕ Fin e) :
    ⇑(combinedFormFamily c up t) ∈ stdBasisDeterminedForms (d + 1 + e) := by
  cases t with
  | inl j => exact stdBasisDeterminedForms_of _ (hHT.2.2.1 j)
  | inr l => exact stdBasisDeterminedForms_of _ (hHT.2.2.2.1 l)

end

end

end AbsoluteGrothendieck.W71.HodgeTateQuotient₂
