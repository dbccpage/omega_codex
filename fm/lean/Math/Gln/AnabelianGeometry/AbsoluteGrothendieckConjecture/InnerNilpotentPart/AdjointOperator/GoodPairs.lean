import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.ClassUniqueness

namespace AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
  {g : ℕ} {α β : Fin g → V}

omit [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem intersectionForm_antisymm (φ ψ : V → ℂ_[p]) : om p α β φ ψ = -om p α β ψ φ := by
  simp only [om, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

omit [IsTopologicalGroup F] in
theorem ad_nondeg (hS : IsSurfaceGroupQuotient p ρ V g α β) {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) (h : ∀ ψ ∈ HomsKillingCusps p V, om p α β φ ψ = 0) :
    φ = 0 := by
  classical
  have z : ∀ i, φ (α i) = 0 ∧ φ (β i) = 0 := fun i => by
    obtain ⟨ψ, hψ, e⟩ := hS.exC 0 (Pi.single i 1)
    obtain ⟨ψ', hψ', e'⟩ := hS.exC (Pi.single i 1) 0
    have a := h ψ hψ
    have b := h ψ' hψ'
    simp [om, (e _).1, (e _).2, (e' _).1, (e' _).2, Pi.single_apply] at a b
    exact ⟨a, b⟩
  funext v
  exact norm_le_zero_iff.mp (hS.bd φ hφ 0 le_rfl (fun i => by simp [(z i).1, (z i).2]) v)

omit [IsTopologicalGroup F] in
theorem ad_nondeg1 (hB : Bas p ρ T V) (hS : IsSurfaceGroupQuotient p ρ V g α β) {κ : V → ℂ_[p]} (hκ : κ ∈ WeightHomSpan p ρ V 1)
    (h : ∀ φ ∈ WeightHomSpan p ρ V 0, om p α β φ κ = 0) : κ = 0 := by
  refine ad_nondeg hS ((hB.sub 1).2 _ hκ) fun ψ hψ => ?_
  obtain ⟨ψ0, h0, ψ1, h1, rfl⟩ := hB.dec ψ hψ
  rw [← intersectionFormBilin_apply, map_add, intersectionFormBilin_apply, intersectionFormBilin_apply, intersectionForm_antisymm, h ψ0 h0,
    (hS.iso 1 (Or.inr rfl)).1 κ hκ ψ1 h1]
  simp

omit [IsTopologicalGroup F] in
theorem ad_nondeg0 (hB : Bas p ρ T V) (hS : IsSurfaceGroupQuotient p ρ V g α β) {φ : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V 0)
    (h : ∀ κ ∈ WeightHomSpan p ρ V 1, om p α β φ κ = 0) : φ = 0 := by
  refine ad_nondeg hS ((hB.sub 0).2 _ hφ) fun ψ hψ => ?_
  obtain ⟨ψ0, h0, ψ1, h1, rfl⟩ := hB.dec ψ hψ
  rw [← intersectionFormBilin_apply, map_add, intersectionFormBilin_apply, intersectionFormBilin_apply, h ψ1 h1, (hS.iso 0 (Or.inl rfl)).1 φ hφ ψ0 h0]
  simp

omit [IsTopologicalGroup F] in
theorem ad_inf (hB : Bas p ρ T V) (hS : IsSurfaceGroupQuotient p ρ V g α β) (hg : 8 ≤ g) {l l' : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    {K K' : Submodule ℂ_[p] (V → ℂ_[p])} (h : Gd p ρ T V l K) (h' : Gd p ρ T V l' K') (φ : V → ℂ_[p]) :
    ∃ κ ∈ K ⊓ K', κ ≠ 0 ∧ om p α β φ κ = 0 := by
  have := (hB.sub 1).1
  have : FiniteDimensional ℂ_[p] K := Submodule.finiteDimensional_of_le h.1
  have : FiniteDimensional ℂ_[p] K' := Submodule.finiteDimensional_of_le h'.1
  have a := Submodule.finrank_sup_add_finrank_inf_eq K K'
  have b := Submodule.finrank_mono (sup_le h.1 h'.1)
  have c1 := h.2.1
  have c2 := h'.2.1
  rw [(hS.iso 1 (Or.inr rfl)).2] at b c1 c2
  have hk : LinearMap.ker ((intersectionFormBilin α β φ).comp (K ⊓ K').subtype) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_self]; omega)
  obtain ⟨κ, hκ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨κ, κ.2, fun e => hne (Subtype.ext e), hκ⟩

omit [IsTopologicalGroup F] in
theorem ad_agree (hB : Bas p ρ T V) (hS : IsSurfaceGroupQuotient p ρ V g α β) (hg : 8 ≤ g) {l l' : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    {K K' : Submodule ℂ_[p] (V → ℂ_[p])} (h : Gd p ρ T V l K) (h' : Gd p ρ T V l' K') : Gd p ρ T V l K' := by
  have key : ∀ φ ∈ WeightHomSpan p ρ V 0, l φ = l' φ := fun φ hφ => by
    obtain ⟨κ, hκ, hne, ho⟩ := ad_inf hB hS hg h h' φ
    obtain ⟨f, hf, kf, -⟩ := hS.int 1 ![φ] ![κ] (fun i => by
      simpa using ⟨(hB.sub 0).2 _ hφ, (hB.sub 1).2 _ (h.1 hκ.1)⟩) (by rw [Fin.sum_univ_one]; exact ho)
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hne
    have := (h.2.2 1 _ _ f (by simpa using hφ) (by simpa using hκ.1) hf kf v).symm.trans
      (h'.2.2 1 _ _ f (by simpa using hφ) (by simpa using hκ.2) hf kf v)
    simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one] at this
    exact mul_right_cancel₀ hv this
  refine ⟨h'.1, h'.2.1, fun n φ κ f hφ hκ hf kf v => ?_⟩
  rw [h'.2.2 n φ κ f hφ hκ hf kf v]
  exact Finset.sum_congr rfl fun i _ => by rw [key _ (hφ i)]

theorem ad_sup (hB : Bas p ρ T V) (hS : IsSurfaceGroupQuotient p ρ V g α β) (hg : 8 ≤ g) {l : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    {K K' : Submodule ℂ_[p] (V → ℂ_[p])} (h : Gd p ρ T V l K) (h' : Gd p ρ T V l K') : Gd p ρ T V l (K ⊔ K') := by
  have := (hB.sub 1).1
  have : FiniteDimensional ℂ_[p] (K ⊔ K' : Submodule ℂ_[p] (V → ℂ_[p])) :=
    Submodule.finiteDimensional_of_le (sup_le h.1 h'.1)
  refine ⟨sup_le h.1 h'.1, h.2.1.trans (Nat.add_le_add_right (Submodule.finrank_mono le_sup_left) 3),
    fun n φ κ f hφ hκ hf kf v => ?_⟩
  choose a ha b hb e using fun i => Submodule.mem_sup.mp (hκ i)
  obtain ⟨κ0, hκ0, hne, -⟩ := ad_inf hB hS hg h h' 0
  obtain ⟨φ0, hφ0, ho⟩ : ∃ φ0 ∈ WeightHomSpan p ρ V 0, om p α β φ0 κ0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (ad_nondeg1 hB hS (h.1 hκ0.1) hc)
  obtain ⟨s, hs⟩ : ∃ s : ℂ_[p], s * om p α β φ0 κ0 + ∑ i, om p α β (φ i) (a i) = 0 :=
    ⟨-(∑ i, om p α β (φ i) (a i)) / om p α β φ0 κ0, by field_simp; ring⟩
  have pφ : ∀ i, (Fin.cons φ0 φ : Fin (n + 1) → V → ℂ_[p]) i ∈ WeightHomSpan p ρ V 0 := Fin.cases hφ0 hφ
  have pa : ∀ i, (Fin.cons (s • κ0) a : Fin (n + 1) → V → ℂ_[p]) i ∈ K := Fin.cases (K.smul_mem s hκ0.1) ha
  have pb : ∀ i, (Fin.cons (-s • κ0) b : Fin (n + 1) → V → ℂ_[p]) i ∈ K' := Fin.cases (K'.smul_mem _ hκ0.2) hb
  obtain ⟨f1, hf1, k1, -⟩ := hS.int (n + 1) _ _ (fun i => ⟨(hB.sub 0).2 _ (pφ i), (hB.sub 1).2 _ (h.1 (pa i))⟩) (by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← intersectionFormBilin_apply, map_smul]
    exact hs)
  have m2 := Submodule.sub_mem (quotientPolynomialFunctions p V 3) ⟨hf.1, kf⟩ ⟨hf1.1, k1⟩
  have hf2 : HasBilinearPart p V (Fin.cons φ0 φ : Fin (n + 1) → V → ℂ_[p]) (Fin.cons (-s • κ0) b) (f - f1) := by
    refine ⟨m2.1, by simp [hf.2.1, hf1.2.1], fun u w => ?_⟩
    have x := hf.2.2 u w
    have y := hf1.2.2 u w
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← e,
      Pi.add_apply, mul_add, Finset.sum_add_distrib] at x y ⊢
    linear_combination x - y
  have x := h.2.2 _ _ _ f1 pφ pa hf1 k1 v
  have y := h'.2.2 _ _ _ _ pφ pb hf2 m2.2 v
  simp only [NN, map_sub, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    ← e, Pi.add_apply, mul_add, Finset.sum_add_distrib] at x y ⊢
  linear_combination x + y
end
end AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
