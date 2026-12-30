import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.PolynomialDifferences
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.DiagonalAction

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open MvPolynomial AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {V : Subgroup F} {h : ℕ} {x : Fin h → V → ℂ_[p]}

theorem xt_mem_pol_of_mem_polynomials (hx : ∀ i, isContinuousHomToCp p V (x i)) (hV : IsOpen (V : Set F)) (j : ℕ) {g : V → ℂ_[p]}
    (hg : g ∈ polynomialFunctions₂ x j) : xt p V 1 g ∈ Pol p V j := by
  refine ⟨continuous_extendByZero p V hV 1 (continuous_of_mem_polynomialFunctions hx hg), fun l hl hlen y => ?_⟩
  obtain ⟨l', rfl⟩ := poly_lift V l hl
  by_cases hy : y * 1⁻¹ ∈ V
  · rw [poly_dif_congr V l' _ (fun w => g (⟨y * 1⁻¹, hy⟩ * w)) ?_]
    · exact Q_dif (fun i => (hx i).2) j _ (polynomialFunctions_translate (fun i => (hx i).2) _ j g hg) l' (by simpa using hlen)
    · intro w
      have hw : (w : F) * y * 1⁻¹ ∈ V := by simpa [mul_assoc] using V.mul_mem w.2 hy
      simp only [xt]; rw [dif_pos hw]
      refine Q_cm (fun i => (hx i).2) hg fun i => ?_
      rw [(hx i).2, add_comm, ← (hx i).2]; congr 1; ext; simp
  · rw [poly_dif_congr V l' _ (fun _ => (0 : ℂ_[p])) ?_]
    · exact poly_dif_zero l'
    · intro w; simp only [xt]; rw [dif_neg]; intro hw; apply hy
      have := V.mul_mem (V.inv_mem w.2) hw
      simpa [mul_assoc] using this

variable {H0 H : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {w : Fin h → ℕ} (p2 : p ≠ 2)
  (hVo : IsOpen (V : Set F)) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V)
  (hx : ∀ i, w i ≤ 1 ∧ isCyclotomicEigenHom p ρ V H (w i : ℤ) (x i))
  {T : Module.End ℂ_[p] (F → ℂ_[p])} (hT : IsSen p (ac p ρ) T)
  (hFin : ∀ m, ∀ f ∈ Pol p V (m + 1), f ∈ Fn p (ac p ρ) ∧ Continuous (T f) ∧ (f 1 = 0 → T f 1 = 0))
include p2 hVo hHo hH0 hK hx hT hFin

theorem monomialExtendByZero_eigenvector (s : Fin h →₀ ℕ) : monomialExtendByZero p V x s ∈ Fn p (ac p ρ) ∧
    T (monomialExtendByZero p V x s) = ((exponentBidegree w s).2 : ℂ_[p]) • monomialExtendByZero p V x s := by
  have hq : (fun v => ∏ i, x i v ^ s i) ∈ polynomialFunctions₂ x (s.degree + 1) := by
    refine ⟨monomial s 1, fun t ht => ?_, fun v => by simp [eval_monomial, finsupp_prod_pow_eq_prod_univ]⟩
    have : s = t := by simpa [support_monomial] using ht
    rw [this]; omega
  have h1 : monomialExtendByZero p V x s ∈ Fn p (ac p ρ) := (hFin _ _ (xt_mem_pol_of_mem_polynomials (fun i => (hx i).2.1) hVo _ hq)).1
  refine ⟨h1, ?_⟩
  rw [Top.weightVectorIsEigenvector_holds p p2 F _ T hT _ h1 H _ hHo (monomialExtendByZero_wt p ρ V H x w hH0 hK hx s)]
  simp

theorem differenceCoeff_leibniz (hVn : V.Normal) {lam : (V → ℂ_[p]) →ₗ[ℂ_[p]] MvPolynomial (Fin h) ℂ_[p]}
    (hl : ∀ Φ, lam (fun v => eval (fun i => x i v) Φ) = Φ) (j : ℕ) (f : F → ℂ_[p]) (hf : f ∈ polynomialDifferenceFunctions x j) :
    T f ∈ polynomialDifferenceFunctions x j ∧ ∀ i, differenceCoeff lam (Finsupp.single i 1) (T f) =
      T (differenceCoeff lam (Finsupp.single i 1) f) + (w i : ℂ_[p]) • differenceCoeff lam (Finsupp.single i 1) f := by
  classical
  have hM := monomialExtendByZero_eigenvector p2 hVo hHo hH0 hK hx hT hFin
  have hfP := mem_pol_of_polynomialDifference (fun i => (hx i).2.1) hf
  set S := (Finsupp.finite_of_degree_lt (σ := Fin h) (j + 2)).toFinset with hS
  have hCfn : ∀ s, differenceCoeff lam s f ∈ Fn p (ac p ρ) := by
    intro s
    obtain ⟨A, hA⟩ := (Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 F _ T hT).1
    obtain ⟨c, hc⟩ := L_C hl j s
    have e : translationDifferenceCombination p c f = ∑ v ∈ c.support,
        c v • ((fun y => f ((v : F) * y)) - algebraMap ℂ_[p] (F → ℂ_[p]) (f v)) := by
      funext y; rw [translationDifferenceCombination_apply]; simp [Finsupp.sum, Finset.sum_apply]
    rw [hc f hf, ← hA, SetLike.mem_coe, e]
    refine A.sum_mem fun v _ => A.smul_mem (A.sub_mem ?_ (A.algebraMap_mem _)) _
    have h1 := (hFin _ _ (pol_transl p V hVn (j + 1) f hfP v v.2)).1
    rw [← hA] at h1; exact h1
  have hid : ∀ u y, f (u * y) * monomialExtendByZero p V x 0 u - f u * monomialExtendByZero p V x 0 u =
      ∑ s ∈ S, monomialExtendByZero p V x s u * differenceCoeff lam s f y := by
    intro u y
    by_cases hu : u ∈ V
    · rw [monomialExtendByZero_mem p V x 0 u hu]
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
      obtain ⟨Φ, h1, h2⟩ := hf.2.2 y
      rw [show f (u * y) - f u = dy p V f y ⟨u, hu⟩ from rfl, h2,
        eval_eq_sum_of_support_subset S Φ fun t ht => by have := h1 t ht; simp [hS]; omega]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [monomialExtendByZero_mem p V x s u hu, differenceCoeff_eq_coeff hl h2 s, mul_comm]
    · simp [monomialExtendByZero_of_notMem p V x _ u hu]
  have hT0 : T (monomialExtendByZero p V x 0) = 0 := by rw [(hM 0).2]; simp [exponentBidegree]
  have hev : ∀ (y : F) (v : V), dy p V (T f) y v = eval (fun i => x i v) (∑ s ∈ S, monomial s
      (T (differenceCoeff lam s f) y + ((exponentBidegree w s).2 : ℂ_[p]) * differenceCoeff lam s f y)) := by
    intro y v
    have key := senOperator_difference_eq_sum p ρ (SenOperatorExistence.ext_main p) (Top.senFunctions_innerNilpotentAlgebraStep_holds p) (FiniteFunctionAlgebra.senOperatorEquivariance_holds p) p2 T hT S (fun s => monomialExtendByZero p V x s)
      (fun s => differenceCoeff lam s f) (monomialExtendByZero p V x 0) f (fun s => ((exponentBidegree w s).2 : ℂ_[p])) (hFin _ _ hfP).1
      (fun s => (hM s).1) hCfn (hM 0).1 hT0 (fun s => (hM s).2) hid v y
    rw [monomialExtendByZero_mem p V x 0 v v.2] at key
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at key
    rw [eval_sum_monomial_eq]
    show T f (v * y) - T f v = _
    rw [key]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [monomialExtendByZero_mem p V x s v v.2, mul_comm]
  refine ⟨⟨(hFin _ _ hfP).2.1, (hFin _ _ hfP).2.2 hf.2.1, fun y => ⟨_, fun t ht => ?_, hev y⟩⟩, fun i => ?_⟩
  · rw [CompatibilityTheory.MvPolynomial.mem_support_iff, coeff_sum_monomial_ite] at ht
    split_ifs at ht with htS
    · by_contra hbd
      have h0 : differenceCoeff lam t f = 0 := by
        funext y'
        obtain ⟨Φ, h1, h2⟩ := hf.2.2 y'
        rw [differenceCoeff_eq_coeff hl h2 t, Pi.zero_apply]
        exact CompatibilityTheory.MvPolynomial.notMem_support_iff.mp fun h => hbd (h1 t h)
      apply ht; rw [h0, map_zero]; simp
    · exact absurd rfl ht
  · have hb : (exponentBidegree w (Finsupp.single i 1)).2 = w i := by
      have h1 := bdeg_add_single w 0 i
      rw [zero_add] at h1; rw [h1]
      have h2 := (hx i).1
      split_ifs with h <;> simp [exponentBidegree, h] <;> omega
    funext y
    rw [differenceCoeff_eq_coeff hl (hev y), coeff_sum_monomial_ite, if_pos (by simp [hS]), hb]
    simp

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
