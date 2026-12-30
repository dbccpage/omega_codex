import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.MonomialWeights

namespace AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F]

def quotientPolynomialFunctions (p : ℕ) [Fact p.Prime] (V : Subgroup F) (j : ℕ) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := {f | f ∈ Pol p V j ∧ FactorsThroughCuspQuotient f}
  add_mem' := by
    rintro f g ⟨⟨f1, f2⟩, f3⟩ ⟨⟨g1, g2⟩, g3⟩
    refine ⟨⟨f1.add g1, fun l hl hn y => ?_⟩, fun y r hr => by simp [f3 y r hr, g3 y r hr]⟩
    have := SenOperatorTraceBound.MagnusExpansion₂.dif_fun_add l (fun z => f (z * y)) (fun z => g (z * y))
    simp only [Pi.add_apply]
    rw [f2 l hl hn y, g2 l hl hn y, add_zero] at this
    exact this
  zero_mem' := ⟨⟨continuous_const, fun l _ _ _ => SenOperatorTraceBound.MagnusExpansion₂.dif_fun_zero l⟩, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨⟨f1, f2⟩, f3⟩
    refine ⟨⟨f1.const_smul c, fun l hl hn y => ?_⟩, fun y r hr => by simp [f3 y r hr]⟩
    have := SenOperatorTraceBound.MagnusExpansion₂.dif_const_mul c l (fun z => f (z * y))
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [f2 l hl hn y, mul_zero] at this
    exact this

theorem ad_mem {V : Subgroup F} {j : ℕ} {f : F → ℂ_[p]} : f ∈ quotientPolynomialFunctions p V j ↔ f ∈ Pol p V j ∧ FactorsThroughCuspQuotient f := Iff.rfl

omit [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem ad_pol_le {V V' : Subgroup F} (h : V' ≤ V) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ Pol p V j) : f ∈ Pol p V' j :=
  ⟨hf.1, fun l hl hn y => hf.2 l (fun v hv => h (hl v hv)) hn y⟩

theorem mul_right_mem_quotientPolynomialFunctions {V : Subgroup F} {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientPolynomialFunctions p V j) (v : F) :
    (fun y => f (y * v)) ∈ quotientPolynomialFunctions p V j := by
  refine ⟨⟨hf.1.1.comp (continuous_id.mul continuous_const), fun l hl hn y => ?_⟩, fun y r hr => ?_⟩
  · simpa only [mul_assoc] using hf.1.2 l hl hn (y * v)
  · have := hf.2 (y * v) (v⁻¹ * r * v) (by simpa using ClosedNormalSubgroupData.nrm.conj_mem r hr v⁻¹)
    simpa only [mul_assoc, mul_inv_cancel_left] using this

theorem ad_lt {V : Subgroup F} (hV : V.Normal) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientPolynomialFunctions p V j) (v : F) :
    (fun y => f (v * y)) ∈ quotientPolynomialFunctions p V j := by
  refine ⟨⟨hf.1.1.comp (continuous_const.mul continuous_id), fun l hl hn y => ?_⟩, fun y r hr => ?_⟩
  · have e := SenOperatorOnFunctions.SenLeibnizRule.dif_comp_monoidHom (MulAut.conj v).toMonoidHom l (fun w => f (w * (v * y)))
    have h0 := hf.1.2 (l.map (MulAut.conj v).toMonoidHom) (fun u hu => by
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      exact hV.conj_mem u' (hl u' hu') v) (by simpa using hn) (v * y)
    rw [h0] at e
    simpa [mul_assoc] using e
  · simpa only [mul_assoc] using hf.2 (v * y) r hr

omit [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem ad_apply (L : F →₀ ℂ_[p]) (f : F → ℂ_[p]) (y : F) :
    adjointDualOperator p L f y = ∑ v ∈ L.support, L v * (f (v * y) - f (y * v)) := rfl

theorem adl_mem_polynomialFunctions {V : Subgroup F} (hV : V.Normal) {j : ℕ} (L : F →₀ ℂ_[p]) {f : F → ℂ_[p]} (hf : f ∈ quotientPolynomialFunctions p V j) :
    adjointDualOperator p L f ∈ quotientPolynomialFunctions p V j := by
  have : adjointDualOperator p L f = ∑ v ∈ L.support, L v • ((fun y => f (v * y)) - fun y => f (y * v)) := by
    funext y; simp [ad_apply, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.sub_mem _ (ad_lt hV hf v) (mul_right_mem_quotientPolynomialFunctions hf v))

omit [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem ad_map {V : Subgroup F} (l : V →₀ ℂ_[p]) (f : F → ℂ_[p]) (y : F) :
    adjointDualOperator p (l.mapDomain Subtype.val) f y = pv p l fun v : V => f (v * y) - f (y * v) := by
  show (l.mapDomain Subtype.val).sum (fun v a => a * (f (v * y) - f (y * v))) = _
  rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => by ring)]
  rfl

theorem finsuppEval_mapDomain {G G' : Type} (t : G → G') (l : G →₀ ℂ_[p]) (φ : G' → ℂ_[p]) :
    pv p (l.mapDomain t) φ = pv p l (fun v => φ (t v)) := by
  unfold pv
  rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => by ring)]

def finsuppEvalLinear {G : Type} (l : G →₀ ℂ_[p]) : (G → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] where
  toFun := pv p l
  map_add' f g := by simp [pv, Finsupp.sum, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by simp [pv, Finsupp.sum, Finset.mul_sum, mul_left_comm]

omit [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem adjointDualOperator_apply_of_hasBilinearPart {V : Subgroup F} {n : ℕ} {φ ψ : Fin n → V → ℂ_[p]} {f : F → ℂ_[p]} (h : HasBilinearPart p V φ ψ f)
    (l : V →₀ ℂ_[p]) (y : V) :
    adjointDualOperator p (l.mapDomain Subtype.val) f y = ∑ i, (pv p l (φ i) * ψ i y - pv p l (ψ i) * φ i y) := by
  rw [ad_map]
  have : (fun v : V => f (v * y) - f (y * v)) = ∑ i, (ψ i y • φ i - φ i y • ψ i) := by
    funext v
    have a := h.2.2 v y
    have b := h.2.2 y v
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
    rw [show ∑ i, ψ i y * φ i v = ∑ i, φ i v * ψ i y from Finset.sum_congr rfl fun _ _ => mul_comm _ _, ← a, ← b]
    ring
  rw [this]
  show finsuppEvalLinear l _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_smul, map_smul]
  simp only [smul_eq_mul]
  show ψ i y * pv p l (φ i) - φ i y * pv p l (ψ i) = _
  ring

omit [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem fallingFactorialOperator_three_apply (D : Module.End ℂ_[p] (F → ℂ_[p])) (f : F → ℂ_[p]) :
    PP D 3 f = D (D (D f)) - (3 : ℂ_[p]) • D (D f) + (2 : ℂ_[p]) • D f := by
  simp only [PP, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.natCast_apply, map_sub,
    map_nsmul]
  funext y
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem ad_D {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
    (hV : V.Normal) (hB : Bas p ρ T V) (L : F →₀ ℂ_[p]) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientPolynomialFunctions p V j) :
    (T - adjointDualOperator p L) f ∈ quotientPolynomialFunctions p V j :=
  Submodule.sub_mem _ ⟨(hB.st j f hf.1).1, (hB.st j f hf.1).2.2 hf.2⟩ (adl_mem_polynomialFunctions hV L hf)
end
end AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
