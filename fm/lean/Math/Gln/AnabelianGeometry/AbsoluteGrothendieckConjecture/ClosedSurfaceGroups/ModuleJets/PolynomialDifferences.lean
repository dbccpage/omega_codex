import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.PolynomialFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.DegreeBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.MonomialWeights

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open MvPolynomial AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ}

def polynomialDifferenceFunctions (x : Fin h → V → ℂ_[p]) (j : ℕ) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := {f | Continuous f ∧ f 1 = 0 ∧ ∀ y, dy p V f y ∈ polynomialFunctions₂ x j}
  zero_mem' := ⟨continuous_const, rfl, fun y => by
    rw [show dy p V 0 y = 0 from funext fun v => by simp [dy]]; exact zero_mem _⟩
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, by simp [hf.2.1, hg.2.1], fun y => by
    rw [show dy p V (f + g) y = dy p V f y + dy p V g y from funext fun v => by simp only [dy, Pi.add_apply]; ring]
    exact add_mem (hf.2.2 y) (hg.2.2 y)⟩
  smul_mem' := fun c f hf => ⟨hf.1.const_smul c, by simp [hf.2.1], fun y => by
    rw [show dy p V (c • f) y = c • dy p V f y from funext fun v => by simp [dy, mul_sub]]
    exact Submodule.smul_mem _ _ (hf.2.2 y)⟩

def differenceCoeff (lam : (V → ℂ_[p]) →ₗ[ℂ_[p]] MvPolynomial (Fin h) ℂ_[p]) (s : Fin h →₀ ℕ) :
    Module.End ℂ_[p] (F → ℂ_[p]) where
  toFun f := fun y => coeff s (lam (dy p V f y))
  map_add' f g := funext fun y => by
    rw [show dy p V (f + g) y = dy p V f y + dy p V g y from funext fun v => by simp only [dy, Pi.add_apply]; ring]
    simp
  map_smul' c f := funext fun y => by
    rw [show dy p V (c • f) y = c • dy p V f y from funext fun v => by simp [dy, mul_sub]]
    simp

theorem exists_leftInverse_eval (x : Fin h → V → ℂ_[p])
    (hi : ∀ Φ : MvPolynomial (Fin h) ℂ_[p], (∀ v : V, eval (fun i => x i v) Φ = 0) → Φ = 0) :
    ∃ lam : (V → ℂ_[p]) →ₗ[ℂ_[p]] MvPolynomial (Fin h) ℂ_[p], ∀ Φ, lam (fun v => eval (fun i => x i v) Φ) = Φ := by
  let ev : MvPolynomial (Fin h) ℂ_[p] →ₗ[ℂ_[p]] (V → ℂ_[p]) :=
    { toFun := fun Φ v => eval (fun i => x i v) Φ
      map_add' := fun Φ Ψ => funext fun v => by simp
      map_smul' := fun c Φ => funext fun v => by simp [smul_eval] }
  obtain ⟨g, hg⟩ := ev.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun Φ h => hi Φ fun v => congrFun h v)
  exact ⟨g, fun Φ => LinearMap.congr_fun hg Φ⟩

variable {x : Fin h → V → ℂ_[p]}

theorem polynomialDifferenceFunctions_zero {f : F → ℂ_[p]} (hf : f ∈ polynomialDifferenceFunctions x 0) : f = 0 := funext fun y => by
  simpa [dy, hf.2.1] using congrFun (polynomialFunctions_zero (hf.2.2 y)) 1

theorem continuous_of_mem_polynomialFunctions (hx : ∀ i, isContinuousHomToCp p V (x i)) {j : ℕ} {g : V → ℂ_[p]} (hg : g ∈ polynomialFunctions₂ x j) :
    Continuous g := by
  obtain ⟨Φ, -, h2⟩ := hg
  rw [show g = fun v => eval (fun i => x i v) Φ from funext h2]
  exact (MvPolynomial.continuous_eval Φ).comp (continuous_pi fun i => (hx i).1)

theorem mem_pol_of_polynomialDifference (hx : ∀ i, isContinuousHomToCp p V (x i)) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ polynomialDifferenceFunctions x j) :
    f ∈ Pol p V (j + 1) := by
  refine ⟨hf.1, fun l hl hlen y => ?_⟩
  rcases List.eq_nil_or_concat l with rfl | ⟨l0, v, rfl⟩
  · simp at hlen
  simp only [List.concat_eq_append] at hl hlen ⊢
  rw [poly_dif_concat, ← poly_dif_sub]
  obtain ⟨l', rfl⟩ := poly_lift V l0 (fun w hw => hl w (by simp [hw]))
  rw [poly_dif_congr V l' _ (dy p V f (v * y) - dy p V f y) ?_]
  · exact Q_dif (fun i => (hx i).2) j _ (sub_mem (hf.2.2 _) (hf.2.2 _)) l' (by simpa using hlen)
  · intro w; simp only [dy, Pi.sub_apply, mul_assoc]; ring

variable {lam : (V → ℂ_[p]) →ₗ[ℂ_[p]] MvPolynomial (Fin h) ℂ_[p]}
  (hl : ∀ Φ, lam (fun v => eval (fun i => x i v) Φ) = Φ)
include hl

theorem eq_zero_of_eval_coords_eq_zero (Φ : MvPolynomial (Fin h) ℂ_[p]) (h0 : ∀ v : V, eval (fun i => x i v) Φ = 0) : Φ = 0 := by
  rw [← hl Φ, show (fun v => eval (fun i => x i v) Φ) = 0 from funext h0, map_zero]

theorem differenceCoeff_eq_coeff {f : F → ℂ_[p]} {y : F} {Φ : MvPolynomial (Fin h) ℂ_[p]}
    (hΦ : ∀ v : V, dy p V f y v = eval (fun i => x i v) Φ) (s : Fin h →₀ ℕ) : differenceCoeff lam s f y = coeff s Φ := by
  show coeff s (lam (dy p V f y)) = _
  rw [show dy p V f y = fun v => eval (fun i => x i v) Φ from funext hΦ, hl]

theorem L_sh (hx : ∀ i, isContinuousHomToCp p V (x i)) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ polynomialDifferenceFunctions x j) {y : F}
    {Φ : MvPolynomial (Fin h) ℂ_[p]} (hΦ : ∀ v : V, dy p V f y v = eval (fun k => x k v) Φ) (i : Fin h) (v : V) :
    dy p V (differenceCoeff lam (Finsupp.single i 1) f) y v = eval (fun k => x k v) (pderiv i Φ) := by
  obtain ⟨Φv, -, hΦv⟩ := hf.2.2 (v : F)
  have hΨ : ∀ u : V, dy p V f ((v : F) * y) u = eval (fun k => x k u) (mvPolynomialTranslate (fun k => x k v) Φ + Φv) := by
    intro u
    rw [map_add, eval_mvPolynomialTranslate, ← hΦv u]
    have hh : (fun k => x k u + x k v) = fun k => x k (u * v) := funext fun k => ((hx k).2 u v).symm
    rw [hh, ← hΦ (u * v)]
    simp only [dy, Subgroup.coe_mul, mul_assoc]; ring
  show differenceCoeff lam _ f (v * y) - differenceCoeff lam _ f v = _
  rw [differenceCoeff_eq_coeff hl hΨ, differenceCoeff_eq_coeff hl hΦv, coeff_add, add_sub_cancel_right, coeff_single_mvPolynomialTranslate]

theorem L_C (j : ℕ) (s : Fin h →₀ ℕ) : ∃ c : V →₀ ℂ_[p], ∀ f ∈ polynomialDifferenceFunctions x j, differenceCoeff lam s f = translationDifferenceCombination p c f := by
  obtain ⟨c, hc⟩ := exists_sum_eval_eq_coeff p (Finsupp.finite_of_degree_lt (σ := Fin h) j).toFinset x (eq_zero_of_eval_coords_eq_zero hl) s
  refine ⟨c, fun f hf => funext fun y => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := hf.2.2 y
  rw [differenceCoeff_eq_coeff hl h2, translationDifferenceCombination_coeff p x _ s c hc f y Φ h2 fun t ht => by simpa using h1 t ht]

theorem differenceCoeff_single_mem [IsTopologicalGroup F] (hx : ∀ i, isContinuousHomToCp p V (x i)) (j : ℕ) (f : F → ℂ_[p])
    (hf : f ∈ polynomialDifferenceFunctions x (j + 1)) (i : Fin h) : differenceCoeff lam (Finsupp.single i 1) f ∈ polynomialDifferenceFunctions x j := by
  obtain ⟨c, hc⟩ := L_C hl (j + 1) (Finsupp.single i 1)
  refine ⟨by rw [hc f hf]; exact translationDifferenceCombination_cont p _ f hf.1, by rw [hc f hf]; exact translationDifferenceCombination_one p _ f, fun y => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := hf.2.2 y
  refine ⟨pderiv i Φ, fun t ht => ?_, L_sh hl hx hf h2 i⟩
  rw [mem_support_iff, coeff_pderiv] at ht
  have := h1 _ (mem_support_iff.2 (left_ne_zero_of_mul ht))
  simp only [map_add, Finsupp.degree_single] at this
  omega

theorem taylor_difference_eq_add_linear (hx : ∀ i, isContinuousHomToCp p V (x i)) (j : ℕ) (f : F → ℂ_[p]) (hf : f ∈ polynomialDifferenceFunctions x j) (y : F)
    (c : Fin h → ℂ_[p]) (hc : ∀ i (v : V), differenceCoeff lam (Finsupp.single i 1) f (v * y) -
      differenceCoeff lam (Finsupp.single i 1) f v = c i) (v : V) : f (v * y) - f v = f y + ∑ i, c i * x i v := by
  classical
  obtain ⟨Φ, -, h2⟩ := hf.2.2 y
  have h3 : ∀ i, pderiv i (Φ - ∑ k, C (c k) * X k) = 0 := fun i => by
    have : pderiv i Φ - C (c i) = 0 := eq_zero_of_eval_coords_eq_zero hl _ fun v => by
      rw [map_sub, ← L_sh hl hx hf h2 i v, eval_C]; exact sub_eq_zero.2 (hc i v)
    rw [← this]
    simp [pderiv_X, Pi.single_apply]
  have h4 : Φ - ∑ k, C (c k) * X k = C (coeff 0 (Φ - ∑ k, C (c k) * X k)) := by
    generalize Φ - ∑ k, C (c k) * X k = Ψ at h3
    ext t
    rw [CompatibilityTheory.MvPolynomial.coeff_C]
    split_ifs with h0
    · rw [h0]
    · obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
        by_contra hn; push Not at hn; exact h0 (Finsupp.ext hn).symm
      obtain ⟨s, rfl⟩ : ∃ s, t = s + Finsupp.single i 1 :=
        ⟨t - Finsupp.single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
      have := congrArg (coeff s) (h3 i)
      rw [CompatibilityTheory.MvPolynomial.coeff_pderiv, CompatibilityTheory.MvPolynomial.coeff_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
  have h5 := fun u : V => congrArg (eval fun i => x i u) h4
  simp only [map_sub, map_sum, map_mul, eval_C, eval_X, ← h2, dy] at h5
  have h6 : ∀ i, x i 1 = 0 := fun i => by simpa using (hx i).2 1 1
  have h7 := h5 1
  simp only [h6, OneMemClass.coe_one, one_mul, hf.2.1, mul_zero, Finset.sum_const_zero, sub_zero] at h7
  linear_combination h5 v - h7

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
