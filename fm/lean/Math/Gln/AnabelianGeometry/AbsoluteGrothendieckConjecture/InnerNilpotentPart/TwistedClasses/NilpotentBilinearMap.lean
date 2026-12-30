import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.ClassUniqueness

namespace AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

def polynomialsOfDegreeLt (p : ℕ) [Fact p.Prime] (V : Subgroup F) (j : ℕ) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := Pol p V j
  add_mem' := by
    rintro f g ⟨f1, f2⟩ ⟨g1, g2⟩
    refine ⟨f1.add g1, fun l hl hn y => ?_⟩
    have := SenOperatorTraceBound.MagnusExpansion₂.dif_fun_add l (fun z => f (z * y)) (fun z => g (z * y))
    rw [f2 l hl hn y, g2 l hl hn y, add_zero] at this
    exact this
  zero_mem' := ⟨continuous_const, fun l _ _ _ => SenOperatorTraceBound.MagnusExpansion₂.dif_fun_zero l⟩
  smul_mem' := by
    rintro c f ⟨f1, f2⟩
    refine ⟨f1.const_smul c, fun l hl hn y => ?_⟩
    have := SenOperatorTraceBound.MagnusExpansion₂.dif_const_mul c l (fun z => f (z * y))
    rw [f2 l hl hn y, mul_zero] at this
    exact this

theorem operator_eq_weightOne_part_of_eq_add (hB : Bas p ρ T V) {f : F → ℂ_[p]} (hf : f ∈ Pol p V 3) {φ0 φ1 : V → ℂ_[p]}
    (h0 : φ0 ∈ WeightHomSpan p ρ V 0) (h1 : φ1 ∈ WeightHomSpan p ρ V 1) (e : ∀ v : V, f v = φ0 v + φ1 v) (v : V) : T f v = φ1 v := by
  have m0 := (extendByZero_mem_quotientPolynomialFunctions hB ((hB.sub 0).2 _ h0)).1
  have a := hB.wt 3 0 φ0 h0 _ m0 (extendByZero_coe_apply φ0) v
  have b := hB.wt 3 1 φ1 h1 _ ((polynomialsOfDegreeLt p V 3).sub_mem hf m0) (fun u => by simp [e u, extendByZero_coe_apply]) v
  simp only [map_sub, Pi.sub_apply, a] at b
  simpa using b

theorem sub_one_apply_eq_weightZero_add_nilpotent (hB : Bas p ρ T V) (hH : ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ HomsKillingCusps p V) {n : ℕ}
    {φ κ : Fin n → V → ℂ_[p]} (hφ : ∀ i, φ i ∈ WeightHomSpan p ρ V 0) (hκ : ∀ i, κ i ∈ WeightHomSpan p ρ V 1) {f : F → ℂ_[p]}
    (h : HasBilinearPart p V φ κ f) : ∃ n0 ∈ WeightHomSpan p ρ V 0, (fun v : V => NN p T f v) ∈ WeightHomSpan p ρ V 1 ∧
      ∀ v : V, T f v - f v = n0 v + NN p T f v := by
  obtain ⟨n0, h0, n1, h1, e⟩ := hB.dec _ (hH _ (hB.hom 0 1 n φ κ f hφ hκ h))
  have e' : ∀ u : V, T f u - f u = n0 u + n1 u := fun u => by simpa using congrFun e u
  have a : ∀ v : V, NN p T f v = n1 v := operator_eq_weightOne_part_of_eq_add hB ((polynomialsOfDegreeLt p V 3).sub_mem (hB.st 3 f h.1).1 h.1) h0 h1 e'
  exact ⟨n0, h0, by rw [funext a]; exact h1, fun v => by rw [a, e']⟩

theorem nilpotent_eq_of_bilinearPart_eq (hB : Bas p ρ T V) (hH : ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ HomsKillingCusps p V) {f g : F → ℂ_[p]}
    (hf : f ∈ Pol p V 3) (hg : g ∈ Pol p V 3)
    (h : ∀ u v : V, f (u * v) - f u - f v = g (u * v) - g u - g v) (v : V) : NN p T f v = NN p T g v := by
  have hd : f - g ∈ Pol p V 3 := (polynomialsOfDegreeLt p V 3).sub_mem hf hg
  obtain ⟨n0, h0, n1, h1, e⟩ := hB.dec _ (hH (fun v : V => (f - g) v) ⟨hd.1.comp continuous_subtype_val,
    fun u w => by
      simp only [Pi.sub_apply, Subgroup.coe_mul]
      linear_combination h u w⟩)
  have e' : ∀ u : V, (f - g) u = n0 u + n1 u := fun u => congrFun e u
  have a := operator_eq_weightOne_part_of_eq_add hB hd h0 h1 e'
  have b := operator_eq_weightOne_part_of_eq_add hB ((polynomialsOfDegreeLt p V 3).sub_mem (hB.st 3 _ hd).1 hd) (Submodule.neg_mem _ h0) (Submodule.zero_mem _)
    (fun u => by rw [Pi.sub_apply, a, e']; simp) v
  simp only [NN, map_sub, Pi.sub_apply, Pi.zero_apply] at b ⊢
  linear_combination b

theorem exists_bilinear_nilpotent_eq_sum (hB : Bas p ρ T V) (hH : ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ HomsKillingCusps p V)
    (hE : ∀ (n : ℕ) (φ ψ : Fin n → V → ℂ_[p]), (∀ i, φ i ∈ HomsKillingCusps p V ∧ ψ i ∈ HomsKillingCusps p V) → ∃ f : F → ℂ_[p], HasBilinearPart p V φ ψ f) :
    ∃ N : WeightHomSpan p ρ V 0 →ₗ[ℂ_[p]] WeightHomSpan p ρ V 1 →ₗ[ℂ_[p]] WeightHomSpan p ρ V 1,
      ∀ (n : ℕ) (φ κ : Fin n → V → ℂ_[p]) (hφ : ∀ i, φ i ∈ WeightHomSpan p ρ V 0) (hκ : ∀ i, κ i ∈ WeightHomSpan p ρ V 1)
        (f : F → ℂ_[p]), HasBilinearPart p V φ κ f →
        ∀ v : V, NN p T f v = ∑ i, (N ⟨φ i, hφ i⟩ ⟨κ i, hκ i⟩ : V → ℂ_[p]) v := by
  choose G hG using fun (φ : WeightHomSpan p ρ V 0) (κ : WeightHomSpan p ρ V 1) => hE 1 ![φ] ![κ] fun i => by
    simpa using ⟨(hB.sub 0).2 _ φ.2, (hB.sub 1).2 _ κ.2⟩
  have hG2 : ∀ φ κ (u v : V), G φ κ (u * v) - G φ κ u - G φ κ v = φ.1 u * κ.1 v := fun φ κ u v => by
    simpa using (hG φ κ).2.2 u v
  let N0 : WeightHomSpan p ρ V 0 → WeightHomSpan p ρ V 1 → WeightHomSpan p ρ V 1 := fun φ κ => ⟨fun v : V => NN p T (G φ κ) v,
    (sub_one_apply_eq_weightZero_add_nilpotent hB hH (by simpa using φ.2) (by simpa using κ.2) (hG φ κ)).choose_spec.2.1⟩
  have hadd : ∀ φ κ φ1 κ1 φ2 κ2, (∀ u v : V, φ.1 u * κ.1 v = φ1.1 u * κ1.1 v + φ2.1 u * κ2.1 v) →
      N0 φ κ = N0 φ1 κ1 + N0 φ2 κ2 := fun φ κ φ1 κ1 φ2 κ2 h => Subtype.ext (funext fun v => by
    have := nilpotent_eq_of_bilinearPart_eq hB hH (hG φ κ).1 ((polynomialsOfDegreeLt p V 3).add_mem (hG φ1 κ1).1 (hG φ2 κ2).1) (fun u w => by
      simp only [Pi.add_apply]
      linear_combination hG2 φ κ u w - hG2 φ1 κ1 u w - hG2 φ2 κ2 u w + h u w) v
    simp only [NN, map_sub, map_add, Pi.sub_apply, Pi.add_apply, N0, Submodule.coe_add] at this ⊢
    linear_combination this)
  have hsm : ∀ (a : ℂ_[p]) φ κ φ1 κ1, (∀ u v : V, φ.1 u * κ.1 v = a * (φ1.1 u * κ1.1 v)) →
      N0 φ κ = a • N0 φ1 κ1 := fun a φ κ φ1 κ1 h => Subtype.ext (funext fun v => by
    have := nilpotent_eq_of_bilinearPart_eq hB hH (hG φ κ).1 ((polynomialsOfDegreeLt p V 3).smul_mem a (hG φ1 κ1).1) (fun u w => by
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination hG2 φ κ u w - a * hG2 φ1 κ1 u w + h u w) v
    simp only [NN, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, N0, Submodule.coe_smul, smul_eq_mul] at this ⊢
    linear_combination this)
  refine ⟨LinearMap.mk₂ ℂ_[p] N0 (fun x y z => hadd _ _ _ _ _ _ fun u v => by simp [add_mul])
    (fun a x z => hsm _ _ _ _ _ fun u v => by simp [mul_assoc])
    (fun x y z => hadd _ _ _ _ _ _ fun u v => by simp [mul_add])
    (fun a x z => hsm _ _ _ _ _ fun u v => by simp [mul_left_comm]), fun n φ κ hφ hκ f hf v => ?_⟩
  have := nilpotent_eq_of_bilinearPart_eq hB hH hf.1 ((polynomialsOfDegreeLt p V 3).sum_mem (t := Finset.univ)
    fun i _ => (hG ⟨φ i, hφ i⟩ ⟨κ i, hκ i⟩).1) (fun u w => by
      simp only [Finset.sum_apply, ← Finset.sum_sub_distrib, hG2]
      exact hf.2.2 u w) v
  rw [this]
  simp only [NN, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, LinearMap.mk₂_apply, N0, Finset.sum_sub_distrib]
end

theorem exists_bilinear_nilpotent_part {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B) {T : Module.End ℂ_[p] (c.F → ℂ_[p])}
    (hB : Bas p c.ρ T ⊤) (hS : IsSurfaceGroupQuotient p c.ρ ⊤ c.g (ta c) (tb c)) (hC : QuadraticFunctionsCyclicIdentity c T) :
    ∃ N : WeightHomSpan p c.ρ ⊤ 0 →ₗ[ℂ_[p]] WeightHomSpan p c.ρ ⊤ 1 →ₗ[ℂ_[p]] WeightHomSpan p c.ρ ⊤ 1,
      (∀ (n : ℕ) (φ κ : Fin n → (⊤ : Subgroup c.F) → ℂ_[p]) (hφ : ∀ i, φ i ∈ WeightHomSpan p c.ρ ⊤ 0)
        (hκ : ∀ i, κ i ∈ WeightHomSpan p c.ρ ⊤ 1) (f : c.F → ℂ_[p]), HasBilinearPart p ⊤ φ κ f →
        ∀ v : (⊤ : Subgroup c.F), NN p T f v = ∑ i, (N ⟨φ i, hφ i⟩ ⟨κ i, hκ i⟩).1 v) ∧
      ∀ (φ : WeightHomSpan p c.ρ ⊤ 0) (κ : WeightHomSpan p c.ρ ⊤ 1), om p (ta c) (tb c) φ (N φ κ) = 0 := by
  obtain ⟨N, hN⟩ := exists_bilinear_nilpotent_eq_sum hB hC.1 hC.2.1
  refine ⟨N, hN, fun φ κ => ?_⟩
  have hφ := (hB.sub 0).2 _ φ.2
  obtain ⟨f2, hf2⟩ := hC.2.1 1 ![φ] ![κ] fun i => by simpa using ⟨hφ, (hB.sub 1).2 _ κ.2⟩
  obtain ⟨f, hf, -, e, hT⟩ := hB.mul 0 0 φ φ.2 φ φ.2
  have hb : HasBilinearPart p ⊤ ![φ.1] ![φ.1] ((2⁻¹ : ℂ_[p]) • f) := by
    refine ⟨(polynomialsOfDegreeLt p ⊤ 3).smul_mem _ hf, ?_, fun u v => ?_⟩
    · have := e 1
      rw [ad_hom1 hφ] at this
      simpa using this
    · have := e (u * v)
      rw [ad_hom hφ, Subgroup.coe_mul] at this
      simp only [Pi.smul_apply, smul_eq_mul, this, e u, e v, Fin.sum_univ_one, Matrix.cons_val_fin_one]
      ring
  have h := hC.2.2 φ φ.2 φ φ.2 κ κ.2 _ f2 hb hf2
  obtain ⟨n0, h0, -, e2⟩ := sub_one_apply_eq_weightZero_add_nilpotent hB hC.1 (by simpa using φ.2) (by simpa using κ.2) hf2
  have e3 : (fun v : (⊤ : Subgroup c.F) => T f2 v - f2 v) = n0 + (N φ κ).1 := funext fun v => by
    rw [e2, hN 1 ![φ] ![κ] (by simpa using φ.2) (by simpa using κ.2) f2 hf2 v]
    simp
  have e4 : (fun v : (⊤ : Subgroup c.F) => T ((2⁻¹ : ℂ_[p]) • f) v) = 0 := funext fun v => by simp [hT v]
  rw [e3, e4, ← intersectionFormBilin_apply, ← intersectionFormBilin_apply, map_add, map_zero, intersectionFormBilin_apply,
    (hS.iso 0 (Or.inl rfl)).1 φ φ.2 n0 h0] at h
  simpa [intersectionFormBilin_apply] using h

end
end AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
