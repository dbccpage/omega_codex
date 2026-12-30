import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.Basic

namespace AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

omit [IsTopologicalGroup F] in
theorem ad_hom {φ : V → ℂ_[p]} (h : φ ∈ HomsKillingCusps p V) (u v : V) : φ (u * v) = φ u + φ v := h.1.2 u v

omit [IsTopologicalGroup F] in
theorem ad_hom1 {φ : V → ℂ_[p]} (h : φ ∈ HomsKillingCusps p V) : φ 1 = 0 := by
  have := ad_hom h 1 1
  rw [mul_one] at this
  exact left_eq_add.mp this

omit [IsTopologicalGroup F] in
theorem ad_split (hB : Bas p ρ T V) (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) {f : F → ℂ_[p]} (hf : f ∈ Pol p V 3) (hk : FactorsThroughCuspQuotient f)
    (h1 : f 1 = 0) : ∃ (n : ℕ) (a b : Fin n → ℤ) (φ ψ : Fin n → V → ℂ_[p]), (∀ i, (a i = 0 ∨ a i = 1) ∧
      (b i = 0 ∨ b i = 1) ∧ φ i ∈ WeightHomSpan p ρ V (a i) ∧ ψ i ∈ WeightHomSpan p ρ V (b i)) ∧ HasBilinearPart p V φ ψ f := by
  obtain ⟨n, φ, ψ, h, hb⟩ := hB.top f hf h1 hk hN
  choose φ0 hφ0 φ1 hφ1 eφ using fun i => hB.dec (φ i) (h i).1
  choose ψ0 hψ0 ψ1 hψ1 eψ using fun i => hB.dec (ψ i) (h i).2
  let e := (Fintype.equivFin (Fin n × Bool × Bool)).symm
  let A : Fin n × Bool × Bool → V → ℂ_[p] := fun x => if x.2.1 then φ1 x.1 else φ0 x.1
  let B : Fin n × Bool × Bool → V → ℂ_[p] := fun x => if x.2.2 then ψ1 x.1 else ψ0 x.1
  refine ⟨_, fun i => if (e i).2.1 then 1 else 0, fun i => if (e i).2.2 then 1 else 0, fun i => A (e i),
    fun i => B (e i), fun i => ⟨?_, ?_, ?_, ?_⟩, hb.1, hb.2.1, fun u v => ?_⟩
  · cases (e i).2.1 <;> simp
  · cases (e i).2.2 <;> simp
  · simp only [A]; cases (e i).2.1 <;> simp [hφ0, hφ1]
  · simp only [B]; cases (e i).2.2 <;> simp [hψ0, hψ1]
  · rw [hb.2.2 u v, Equiv.sum_comp e fun x => A x u * B x v, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eφ i, eψ i]
    simp [A, B, Fintype.sum_prod_type]
    ring

theorem ad_Dbl (hV : V.Normal) (hB : Bas p ρ T V) (l : V →₀ ℂ_[p]) {n : ℕ} {a b : Fin n → ℤ}
    {φ ψ : Fin n → V → ℂ_[p]} (hφ : ∀ i, φ i ∈ WeightHomSpan p ρ V (a i)) (hψ : ∀ i, ψ i ∈ WeightHomSpan p ρ V (b i)) {f : F → ℂ_[p]}
    (h : HasBilinearPart p V φ ψ f) (hk : FactorsThroughCuspQuotient f) :
    HasBilinearPart p V (fun i => ((a i + b i : ℤ) : ℂ_[p]) • φ i) ψ ((T - adjointDualOperator p (l.mapDomain Subtype.val)) f) := by
  have h2 := hB.hom2 n a b φ ψ f hφ hψ h
  have hφ' := fun i => (hB.sub _).2 _ (hφ i)
  have hψ' := fun i => (hB.sub _).2 _ (hψ i)
  refine ⟨(ad_D hV hB _ ⟨h.1, hk⟩).1, ?_, fun u v => ?_⟩
  · have := adjointDualOperator_apply_of_hasBilinearPart h l 1
    simp only [ad_hom1 (hφ' _), ad_hom1 (hψ' _), mul_zero, sub_zero, Finset.sum_const_zero, OneMemClass.coe_one] at this
    simp [h2.2.1, this]
  · have e := adjointDualOperator_apply_of_hasBilinearPart h l (u * v)
    simp only [ad_hom (hφ' _), ad_hom (hψ' _), Subgroup.coe_mul] at e
    simp only [LinearMap.sub_apply, Pi.sub_apply]
    rw [← h2.2.2 u v, e, adjointDualOperator_apply_of_hasBilinearPart h l u, adjointDualOperator_apply_of_hasBilinearPart h l v]
    simp only [mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring

theorem ad_const (a : ℂ_[p]) (j : ℕ) : (fun _ : F => a) ∈ quotientPolynomialFunctions p V (j + 1) := by
  refine ⟨⟨continuous_const, fun l _ hn _ => ?_⟩, fun _ _ _ => rfl⟩
  cases l with
  | nil => simp at hn
  | cons v l => simp only [dif, sub_self]; exact SenOperatorTraceBound.MagnusExpansion₂.dif_fun_zero l

omit [IsTopologicalGroup F] in
theorem sub_adjointDualOperator_const (hB : Bas p ρ T V) (L : F →₀ ℂ_[p]) (a : ℂ_[p]) : (T - adjointDualOperator p L) (fun _ : F => a) = 0 := by
  have : (fun _ : F => a) = a • fun _ : F => (1 : ℂ_[p]) := by funext y; simp
  rw [this, map_smul]
  funext y
  simp [hB.one y, ad_apply]

theorem ad_add (hV : V.Normal) (hB : Bas p ρ T V) (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) (l : V →₀ ℂ_[p])
    {f : F → ℂ_[p]} (hf : f ∈ quotientPolynomialFunctions p V 3) (u v : V) :
    PP (T - adjointDualOperator p (l.mapDomain Subtype.val)) 3 f (u * v : V) =
      PP (T - adjointDualOperator p (l.mapDomain Subtype.val)) 3 f u + PP (T - adjointDualOperator p (l.mapDomain Subtype.val)) 3 f v := by
  have hf0 := Submodule.sub_mem _ hf (ad_const (V := V) (f 1) 2)
  obtain ⟨n, a, b, φ, ψ, h, hb⟩ := ad_split hB hN hf0.1 hf0.2 (by simp)
  have k1 := ad_D hV hB (l.mapDomain Subtype.val) hf0
  have k2 := ad_D hV hB (l.mapDomain Subtype.val) k1
  have b1 := ad_Dbl hV hB l (fun i => (h i).2.2.1) (fun i => (h i).2.2.2) hb hf0.2
  have b2 := ad_Dbl hV hB l (fun i => Submodule.smul_mem _ _ (h i).2.2.1) (fun i => (h i).2.2.2) b1 k1.2
  have b3 := ad_Dbl hV hB l (fun i => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h i).2.2.1))
    (fun i => (h i).2.2.2) b2 k2.2
  rw [map_sub _ f, sub_adjointDualOperator_const hB, sub_zero] at b1 b2 b3
  have e1 := b1.2.2 u v
  have e2 := b2.2.2 u v
  have e3 := b3.2.2 u v
  rw [fallingFactorialOperator_three_apply]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Subgroup.coe_mul] at e1 e2 e3 ⊢
  have z : (∑ i, ((a i + b i : ℤ) : ℂ_[p]) * (((a i + b i : ℤ) : ℂ_[p]) * (((a i + b i : ℤ) : ℂ_[p]) * φ i u)) * ψ i v) -
      3 * (∑ i, ((a i + b i : ℤ) : ℂ_[p]) * (((a i + b i : ℤ) : ℂ_[p]) * φ i u) * ψ i v) +
      2 * ∑ i, ((a i + b i : ℤ) : ℂ_[p]) * φ i u * ψ i v = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (h i).1 with ha | ha <;> rcases (h i).2.1 with hb | hb <;> rw [ha, hb] <;> push_cast <;> ring
  linear_combination e3 - 3 * e2 + 2 * e1 + z

theorem ad_van {G : Type} [Group G] (W : Subgroup G) [W.Normal] [W.FiniteIndex] (g : G → ℂ_[p])
    (h : ∀ u v, g (u * v) = g u + g v) (h0 : ∀ w ∈ W, g w = 0) (v : G) : g v = 0 := by
  have h1 : g 1 = 0 := h0 1 W.one_mem
  have hp : ∀ n : ℕ, g (v ^ n) = n * g v := fun n => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, h, ih]; push_cast; ring
  have := hp W.index
  rw [h0 _ (W.pow_index_mem v)] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero)
end
end AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
