import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.BilinearPart

namespace AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

omit [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem extendByZero_coe_apply (φ : V → ℂ_[p]) (v : V) : xt p V 1 φ v = φ v := by simp [xt]

theorem extendByZero_mem_quotientPolynomialFunctions (hB : Bas p ρ T V) {φ : V → ℂ_[p]} (h : φ ∈ HomsKillingCusps p V) : xt p V 1 φ ∈ quotientPolynomialFunctions p V 3 :=
  ⟨hB.mono 2 (hB.ext φ h).1, (hB.ext φ h).2⟩

theorem ad_Thom (hB : Bas p ρ T V) {f : F → ℂ_[p]} (hf : f ∈ quotientPolynomialFunctions p V 3) {φ0 φ1 : V → ℂ_[p]}
    (h0 : φ0 ∈ WeightHomSpan p ρ V 0) (h1 : φ1 ∈ WeightHomSpan p ρ V 1) (e : ∀ v : V, f v = φ0 v + φ1 v) (v : V) : T f v = φ1 v := by
  have m0 := extendByZero_mem_quotientPolynomialFunctions hB ((hB.sub 0).2 _ h0)
  have a := hB.wt 3 0 φ0 h0 _ m0.1 (extendByZero_coe_apply φ0) v
  have b := hB.wt 3 1 φ1 h1 _ (Submodule.sub_mem _ hf m0).1 (fun u => by simp [e u, extendByZero_coe_apply]) v
  simp only [map_sub, Pi.sub_apply, a] at b
  simpa using b

theorem sub_adjointDualOperator_apply_eq_weightOne (hB : Bas p ρ T V) (l : V →₀ ℂ_[p]) {f : F → ℂ_[p]} (hf : f ∈ quotientPolynomialFunctions p V 3) {φ0 φ1 : V → ℂ_[p]}
    (h0 : φ0 ∈ WeightHomSpan p ρ V 0) (h1 : φ1 ∈ WeightHomSpan p ρ V 1) (e : ∀ v : V, f v = φ0 v + φ1 v) (v : V) :
    (T - adjointDualOperator p (l.mapDomain Subtype.val)) f v = φ1 v := by
  have z : adjointDualOperator p (l.mapDomain Subtype.val) f v = 0 := by
    rw [ad_map]
    have : (fun u : V => f (u * v) - f (v * u)) = 0 := by
      funext u
      have a := e (u * v)
      have b := e (v * u)
      simp only [Subgroup.coe_mul, ad_hom ((hB.sub 0).2 _ h0), ad_hom ((hB.sub 1).2 _ h1)] at a b
      rw [a, b, Pi.zero_apply]; ring
    rw [this]
    exact (finsuppEvalLinear l).map_zero
  simp [z, ad_Thom hB hf h0 h1 e v]

omit [IsTopologicalGroup F] in
theorem finsuppEval_eq_zero_of_mem_weightHomSpan_one {l : V →₀ ℂ_[p]} (h : ∀ κ ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V 1, pv p l κ = 0) {κ : V → ℂ_[p]} (hκ : κ ∈ WeightHomSpan p ρ V 1) :
    pv p l κ = 0 :=
  (Submodule.span_le (p := LinearMap.ker (finsuppEvalLinear l))).mpr (fun x hx => h x hx) hκ

omit [IsTopologicalGroup F] in
theorem ad_low (hB : Bas p ρ T V) (a b : ℤ) {n : ℕ} {φ ψ : Fin n → V → ℂ_[p]} {f : F → ℂ_[p]}
    (hφ : ∀ i, φ i ∈ WeightHomSpan p ρ V a) (hψ : ∀ i, ψ i ∈ WeightHomSpan p ρ V b) (h : HasBilinearPart p V φ ψ f) (hk : FactorsThroughCuspQuotient f) :
    (fun v : V => T f v - (a + b) * f v) ∈ HomsKillingCusps p V := by
  refine ⟨hB.hom a b n φ ψ f hφ hψ h, fun r hr => ?_⟩
  have e1 := hk 1 r hr
  have e2 := (hB.st 3 f h.1).2.2 hk 1 r hr
  rw [one_mul] at e1 e2
  simp [e1, e2, h.2.1, (hB.st 3 f h.1).2.1 h.2.1]

theorem ad_nn (hV : V.Normal) (hB : Bas p ρ T V) {l : V →₀ ℂ_[p]} (hl : IsInnerNilpotentPart p ρ T V l) {φ κ : V → ℂ_[p]}
    (hφ : φ ∈ WeightHomSpan p ρ V 0) (hκ : κ ∈ WeightHomSpan p ρ V 1) {f : F → ℂ_[p]} (h : HasBilinearPart p V ![φ] ![κ] f) (hk : FactorsThroughCuspQuotient f) (v : V) :
    NN p T f v = pv p l φ * κ v := by
  obtain ⟨n0, h0, n1, h1, e⟩ := hB.dec _ (ad_low hB 0 1 (by simpa using hφ) (by simpa using hκ) h hk)
  have e' : ∀ u : V, T f u - f u = n0 u + n1 u := fun u => by simpa using congrFun e u
  have hf : f ∈ quotientPolynomialFunctions p V 3 := ⟨h.1, hk⟩
  have hT : T f ∈ quotientPolynomialFunctions p V 3 := ⟨(hB.st 3 f h.1).1, (hB.st 3 f h.1).2.2 hk⟩
  have a : NN p T f v = n1 v := ad_Thom hB (Submodule.sub_mem _ hT hf) h0 h1 e' v
  set D := T - adjointDualOperator p (l.mapDomain Subtype.val) with hD
  have hm : n1 - pv p l φ • κ ∈ WeightHomSpan p ρ V 1 := Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ hκ)
  have g1 := Submodule.sub_mem _ (ad_D hV hB (l.mapDomain Subtype.val) hf) hf
  have r1 : ∀ u : V, (D f - f) u = n0 u + (n1 - pv p l φ • κ) u := fun u => by
    have := adjointDualOperator_apply_of_hasBilinearPart h l u
    simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, finsuppEval_eq_zero_of_mem_weightHomSpan_one hl.1 hκ] at this
    simp only [hD, LinearMap.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this]
    linear_combination e' u
  have r2 := sub_adjointDualOperator_apply_eq_weightOne hB l g1 h0 hm r1
  have r3 := sub_adjointDualOperator_apply_eq_weightOne hB l (ad_D hV hB (l.mapDomain Subtype.val) g1) (Submodule.zero_mem _) hm
    (fun u => by rw [r2 u]; simp) v
  have z := hl.2 f h.1 hk v
  have r2v := r2 v
  rw [fallingFactorialOperator_three_apply] at z
  rw [← hD] at r3 r2v z
  simp only [map_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at r3 r2v z
  rw [a]
  linear_combination r3 - 2 * r2v - z

def intersectionFormBilin {g : ℕ} (α β : Fin g → V) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  LinearMap.mk₂ ℂ_[p] (om p α β)
    (fun x y z => by
      simp only [om, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun a x z => by
      simp only [om, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun x y z => by
      simp only [om, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun a x z => by
      simp only [om, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

omit [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem intersectionFormBilin_apply {g : ℕ} (α β : Fin g → V) (φ ψ : V → ℂ_[p]) : intersectionFormBilin α β φ ψ = om p α β φ ψ := rfl

theorem ad_uniq (hV : V.Normal) (hB : Bas p ρ T V) {g : ℕ} {α β : Fin g → V} (hS : IsSurfaceGroupQuotient p ρ V g α β) (hg : 2 ≤ g)
    {l l' : V →₀ ℂ_[p]} (hl : IsInnerNilpotentPart p ρ T V l) (hl' : IsInnerNilpotentPart p ρ T V l') {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) :
    pv p l' φ = pv p l φ := by
  obtain ⟨φ0, h0, φ1, h1, rfl⟩ := hB.dec φ hφ
  have s : ∀ m : V →₀ ℂ_[p], pv p m (φ0 + φ1) = pv p m φ0 + pv p m φ1 := fun m => (finsuppEvalLinear m).map_add _ _
  rw [s, s, finsuppEval_eq_zero_of_mem_weightHomSpan_one hl.1 h1, finsuppEval_eq_zero_of_mem_weightHomSpan_one hl'.1 h1]
  have := (hB.sub 1).1
  let w : WeightHomSpan p ρ V 1 →ₗ[ℂ_[p]] ℂ_[p] := (intersectionFormBilin α β φ0).comp (WeightHomSpan p ρ V 1).subtype
  have hk : LinearMap.ker w ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [(hS.iso 1 (Or.inr rfl)).2, Module.finrank_self]; omega)
  obtain ⟨κ, hκ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨f, hf, kf, -⟩ := hS.int 1 ![φ0] ![κ] (fun i => by
    simpa using ⟨(hB.sub 0).2 _ h0, (hB.sub 1).2 _ κ.2⟩) (by rw [Fin.sum_univ_one]; exact hκ)
  obtain ⟨v, hv⟩ : ∃ v, (κ : V → ℂ_[p]) v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (Subtype.ext (funext hc))
  have := (ad_nn hV hB hl' h0 κ.2 hf kf v).symm.trans (ad_nn hV hB hl h0 κ.2 hf kf v)
  rw [mul_right_cancel₀ hv this]
end
end AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
