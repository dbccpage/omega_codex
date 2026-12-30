import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Transfer.RestrictionIndices

namespace AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] {V : Subgroup F}
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])}

theorem exists_weightOne_bounded_trace_eq (hV : V.Normal) (hB : Bas p ρ T V) {n : ℕ} (t : Fin n → F)
    (hc : ∀ (q : F) (k : ℤ), ∀ φ ∈ WeightHomSpan p ρ V k, cj p hV q φ ∈ WeightHomSpan p ρ V k) {A : ℝ}
    (hN : ∀ f ∈ Pol p V 3, ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ y, ‖T f y‖ ≤ A * C)
    {κ b : V → ℂ_[p]} (hκ : κ ∈ WeightHomSpan p ρ V 1) (hb : b ∈ HomsKillingCusps p V) {C : ℝ} (hC : ∀ v, ‖b v‖ ≤ C)
    (e : ∀ v, ∑ i, cj p hV (t i) b v = κ v) :
    ∃ b1 ∈ WeightHomSpan p ρ V 1, (∀ v, ‖b1 v‖ ≤ A * C) ∧ κ = ∑ i, cj p hV (t i) b1 := by
  obtain ⟨b0, h0, b1, h1, rfl⟩ := hB.dec b hb
  refine ⟨b1, h1, fun v => ?_, funext fun v => ?_⟩
  · rw [← AdjointOperator.ad_Thom hB (AdjointOperator.extendByZero_mem_quotientPolynomialFunctions hB hb) h0 h1 (fun u => AdjointOperator.extendByZero_coe_apply _ u) v]
    refine hN _ (AdjointOperator.extendByZero_mem_quotientPolynomialFunctions hB hb).1 C (fun y => ?_) v
    unfold xt
    split_ifs
    · exact hC _
    · simpa using (norm_nonneg _).trans (hC 1)
  · have hm := AdjointOperator.extendByZero_mem_quotientPolynomialFunctions hB ((hB.sub 1).2 _ hκ)
    have e1 := AdjointOperator.ad_Thom hB hm (Submodule.zero_mem _) hκ (fun u => by simp [AdjointOperator.extendByZero_coe_apply]) v
    have e2 := AdjointOperator.ad_Thom hB hm (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => hc (t i) 0 _ h0)
      (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => hc (t i) 1 _ h1) (fun u => by
        rw [AdjointOperator.extendByZero_coe_apply, ← e u]
        simp only [Finset.sum_apply, ← Finset.sum_add_distrib]
        rfl) v
    exact e1.symm.trans e2

theorem norm_nilpotent_sub_mul_le (hV : V.Normal) (hB : Bas p ρ T V) {g : ℕ} {α β : Fin g → V} (hS : IsSurfaceGroupQuotient p ρ V g α β)
    {n : ℕ} (hn : n ≠ 0) (t : Fin n → F)
    (hi : ∀ q : F, ∀ φ ∈ HomsKillingCusps p V, ∀ ψ ∈ HomsKillingCusps p V, om p α β (cj p hV q φ) (cj p hV q ψ) = om p α β φ ψ)
    {A : ℝ} (hA : 1 ≤ A) (hN : ∀ f ∈ Pol p V 3, ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ y, ‖T f y‖ ≤ A * C)
    {l : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {K : Submodule ℂ_[p] (V → ℂ_[p])} (hG : Gd p ρ T V l K)
    {φ κ b : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V 0) (hκ : κ ∈ WeightHomSpan p ρ V 1) (hb : b ∈ WeightHomSpan p ρ V 1)
    (hφt : ∀ i, cj p hV (t i) φ = φ) (hK : ∀ i, cj p hV (t i) b - b ∈ K) (e : κ = ∑ i, cj p hV (t i) b)
    {C C' : ℝ} (hC : ∀ v, ‖b v‖ ≤ C) (hC' : ∀ v, ‖φ v‖ ≤ C') {f : F → ℂ_[p]} (hf : HasBilinearPart p V ![φ] ![κ] f)
    (hk : FactorsThroughCuspQuotient f) (v : V) : ‖NN p T f v - l φ * κ v‖ ≤ ‖(n : ℂ_[p])‖ * (A * (A * (C' * C)) + ‖l φ‖ * C) := by
  have hφ' := (hB.sub 0).2 _ hφ
  have hκ' := (hB.sub 1).2 _ hκ
  have hb' := (hB.sub 1).2 _ hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hC0' : 0 ≤ C' := (norm_nonneg _).trans (hC' 1)
  have o1 : om p α β φ κ = 0 := by
    simpa using hS.nec 1 ![φ] ![κ] f (fun i => by simpa using ⟨hφ', hκ'⟩) hf hk
  have o2 : om p α β φ b = 0 := by
    rw [e, ← AdjointOperator.intersectionFormBilin_apply, map_sum] at o1
    have : ∀ i, AdjointOperator.intersectionFormBilin α β φ (cj p hV (t i) b) = om p α β φ b := fun i => by
      rw [← hi (t i) φ hφ' b hb', hφt i]
      rfl
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at o1
    exact (mul_eq_zero.1 o1).resolve_left (Nat.cast_ne_zero.2 hn)
  obtain ⟨f', hf', hk', hb2⟩ := hS.int 1 ![φ] ![b] (fun i => by simpa using ⟨hφ', hb'⟩) (by simpa using o2)
  have n1 := hb2 (C' * C) (mul_nonneg hC0' hC0) fun i u w => by
    simp only [Matrix.cons_val_fin_one, norm_mul]
    exact mul_le_mul (hC' u) (hC w) (norm_nonneg _) hC0'
  have m0 : f' ∈ AdjointOperator.quotientPolynomialFunctions p V 3 := ⟨hf'.1, hk'⟩
  have m1 : T f' - f' ∈ AdjointOperator.quotientPolynomialFunctions p V 3 :=
    Submodule.sub_mem _ ⟨(hB.st 3 f' hf'.1).1, (hB.st 3 f' hf'.1).2.2 hk'⟩ m0
  have n2 : ‖NN p T f' v‖ ≤ A * (A * (C' * C)) := hN _ m1.1 _ (fun y => by
    rw [Pi.sub_apply, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hN f' hf'.1 _ n1 y) ?_)
    rw [norm_neg]
    exact (n1 y).trans (le_mul_of_one_le_left (mul_nonneg hC0' hC0) hA)) v
  have m2 : f - (n : ℂ_[p]) • f' ∈ AdjointOperator.quotientPolynomialFunctions p V 3 :=
    Submodule.sub_mem _ ⟨hf.1, hk⟩ (Submodule.smul_mem _ _ m0)
  have hK2 : κ - (n : ℂ_[p]) • b ∈ K := by
    have : κ - (n : ℂ_[p]) • b = ∑ i, (cj p hV (t i) b - b) := by
      rw [Finset.sum_sub_distrib, ← e]
      simp [Nat.cast_smul_eq_nsmul]
    rw [this]
    exact K.sum_mem fun i _ => hK i
  have e3 := hG.2.2 1 ![φ] ![κ - (n : ℂ_[p]) • b] _ (by simpa using hφ) (by simpa using hK2)
    ⟨m2.1, by simp [hf.2.1, hf'.2.1], fun u w => by
      have a1 := hf.2.2 u w
      have a2 := hf'.2.2 u w
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at a1 a2 ⊢
      linear_combination a1 - n * a2⟩ m2.2 v
  have e4 : NN p T f v - l φ * κ v = n * (NN p T f' v - l φ * b v) := by
    simp only [NN, map_sub, map_smul, Fin.sum_univ_one, Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at e3 ⊢
    linear_combination e3
  rw [e4, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add n2 ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC v) (norm_nonneg _)
end
end AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
