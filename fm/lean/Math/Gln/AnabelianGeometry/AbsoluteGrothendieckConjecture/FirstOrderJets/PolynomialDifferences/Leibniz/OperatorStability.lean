import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.SenOperatorStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Leibniz.DegreeCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.MonomialWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.DiagonalAction
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open MvPolynomial

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] [IsTopologicalGroup F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F} {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]}
  {w : Fin R → ℕ}

theorem senOperator_stable_of_leibniz (hFr : Frame p ρ V H x w) (j : ℕ) (c : (Fin R →₀ ℕ) → V →₀ ℂ_[p])
    (hc : ∀ s (Φ : MvPolynomial (Fin R) ℂ_[p]), (∀ t ∈ Φ.support, t ∈ boundedExponents R j) →
      ((c s).sum fun v t => t * eval (fun i => x i v) Φ) = coeff s Φ)
    (hVn : V.Normal) (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T)
    (hFin : ∀ m, ∀ f ∈ Pol p V m, f ∈ Fn p (ac p ρ) ∧ T f ∈ Pol p V m ∧ (f 1 = 0 → T f 1 = 0))
    (hxt : ∀ m, ∀ h ∈ BidegreeSpan p ρ V (TotalDegreeBelow m), xt p V 1 h ∈ Pol p V m)
    (hSP : CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j) ⊆ Pol p V (j + 1))
    (hWT : ∀ f ∈ Fn p (ac p ρ), ∀ k : ℤ, WtA p (ac p ρ) H k f → T f = (k : ℂ_[p]) • f)
    (hAlg : ∃ A : Subalgebra ℂ_[p] (F → ℂ_[p]), (A : Set (F → ℂ_[p])) = Fn p (ac p ρ))
    (hEXT : AuxiliaryIntermediateStatement p) (hALG : AlgebraicStep p) (hsenEquivariant : SenOperatorEquivariance p) (p2 : p ≠ 2) :
    (∀ D ⊆ TotalDegreeBelow j, ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V D, T f ∈ CuspQuotientBidegreeFunctionals p ρ V D) ∧
    (∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j), ∀ i, translationDifferenceCombination p (c (Finsupp.single i 1)) (T f) =
      T (translationDifferenceCombination p (c (Finsupp.single i 1)) f) + (w i : ℂ_[p]) • translationDifferenceCombination p (c (Finsupp.single i 1)) f) := by
  have hEfn : ∀ s, monomialExtendByZero p V x s ∈ Fn p (ac p ρ) := by
    intro s
    have hq : (fun v => ∏ i, x i v ^ s i) ∈ BidegreeSpan p ρ V (TotalDegreeBelow (∑ i, s i + 1)) := by
      refine (hFr.2.2.2.2.2.2 _ _).mpr ⟨monomial s 1, fun t ht => ?_, fun v => ?_⟩
      · have : s = t := by simpa [support_monomial] using ht
        subst this
        simp only [TotalDegreeBelow, Set.mem_setOf_eq]
        rw [bdeg_fst_add_snd]; omega
      · simp [eval_monomial, finsupp_prod_pow_eq_prod_univ]
    exact (hFin _ _ (hxt _ _ hq)).1
  have hET : ∀ s, T (monomialExtendByZero p V x s) = ((exponentBidegree w s).2 : ℂ_[p]) • monomialExtendByZero p V x s := by
    intro s
    rw [hWT _ (hEfn s) _ (monomialExtendByZero_wt p ρ V H x w hFr.2.1 hFr.2.2.1 hFr.2.2.2.1 s)]
    simp
  have hCfn : ∀ s, ∀ f ∈ Pol p V (j + 1), translationDifferenceCombination p (c s) f ∈ Fn p (ac p ρ) := by
    intro s f hf
    obtain ⟨A, hA⟩ := hAlg
    have e : translationDifferenceCombination p (c s) f = ∑ v ∈ (c s).support,
        c s v • ((fun y => f ((v : F) * y)) - algebraMap ℂ_[p] (F → ℂ_[p]) (f v)) := by
      funext y; rw [translationDifferenceCombination_apply]; simp [Finsupp.sum, Finset.sum_apply]
    rw [← hA, SetLike.mem_coe, e]
    refine A.sum_mem fun v _ => A.smul_mem (A.sub_mem ?_ (A.algebraMap_mem _)) _
    have h1 := (hFin _ _ (pol_transl p V hVn (j + 1) f hf v v.2)).1
    rw [← hA] at h1; exact h1
  have hPR : ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j), ∀ (u : F) (hu : u ∈ V) (y : F), T f (u * y) - T f u =
      ∑ s ∈ boundedExponents R j, (∏ i, x i ⟨u, hu⟩ ^ s i) *
        (T (translationDifferenceCombination p (c s) f) y + ((exponentBidegree w s).2 : ℂ_[p]) * translationDifferenceCombination p (c s) f y) := by
    intro f hf u hu y
    have hfP := hSP hf
    have hid : ∀ u y, f (u * y) * monomialExtendByZero p V x 0 u - f u * monomialExtendByZero p V x 0 u =
        ∑ s ∈ boundedExponents R j, monomialExtendByZero p V x s u * translationDifferenceCombination p (c s) f y := by
      intro u y
      by_cases hu : u ∈ V
      · rw [monomialExtendByZero_mem p V x 0 u hu]
        simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
        obtain ⟨Φ, h1, h2⟩ := exists_mvPolynomial_eq_difference p hFr f hf y
        rw [show f (u * y) - f u = dy p V f y ⟨u, hu⟩ from rfl, h2,
          eval_eq_sum_of_support_subset (boundedExponents R j) Φ (supp_S p j Φ h1)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [monomialExtendByZero_mem p V x s u hu, leibniz_coeff_eq_poly_coeff p hFr j c hc f hf y Φ h2 s, mul_comm]
      · simp [monomialExtendByZero_of_notMem p V x _ u hu]
    have hT0 : T (monomialExtendByZero p V x 0) = 0 := by rw [hET]; simp [exponentBidegree]
    have key := senOperator_difference_eq_sum p ρ hEXT hALG hsenEquivariant p2 T hT (boundedExponents R j) (fun s => monomialExtendByZero p V x s)
      (fun s => translationDifferenceCombination p (c s) f) (monomialExtendByZero p V x 0) f (fun s => ((exponentBidegree w s).2 : ℂ_[p])) (hFin _ _ hfP).1
      hEfn (fun s => hCfn s f hfP) (hEfn 0) hT0 hET hid u y
    rw [monomialExtendByZero_mem p V x 0 u hu] at key
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at key
    rw [key]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [monomialExtendByZero_mem p V x s u hu]
  have hTSS : ∀ D ⊆ TotalDegreeBelow j, ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V D, T f ∈ CuspQuotientBidegreeFunctionals p ρ V D ∧ ∀ (y : F) (v : V), dy p V (T f) y v =
      eval (fun i => x i v) (∑ s ∈ boundedExponents R j, monomial s
        (T (translationDifferenceCombination p (c s) f) y + ((exponentBidegree w s).2 : ℂ_[p]) * translationDifferenceCombination p (c s) f y)) := by
    intro D hD f hf
    have hf' := polyDifference_mono_of_frame p hFr hD f hf
    have hfP := hSP hf'
    have hev : ∀ (y : F) (v : V), dy p V (T f) y v = eval (fun i => x i v) (∑ s ∈ boundedExponents R j, monomial s
        (T (translationDifferenceCombination p (c s) f) y + ((exponentBidegree w s).2 : ℂ_[p]) * translationDifferenceCombination p (c s) f y)) := by
      intro y v
      rw [eval_sum_monomial_eq]
      show T f (v * y) - T f v = _
      rw [hPR f hf' v v.2 y]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_comm]
    refine ⟨⟨(hFin _ _ hfP).2.1.1, (hFin _ _ hfP).2.2 hf.2.1,
      fun y => (hFr.2.2.2.2.2.2 _ _).mpr ⟨_, fun t ht => ?_, hev y⟩⟩, hev⟩
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff, coeff_sum_monomial_ite] at ht
    split_ifs at ht with htS
    · by_contra hbd
      have h0 : translationDifferenceCombination p (c t) f = 0 := by
        funext y'
        obtain ⟨Φ, h1, h2⟩ := exists_mvPolynomial_eq_difference p hFr f hf y'
        rw [leibniz_coeff_eq_poly_coeff p hFr j c hc f hf' y' Φ h2 t, Pi.zero_apply]
        exact CompatibilityTheory.MvPolynomial.notMem_support_iff.mp fun h => hbd (h1 t h)
      apply ht; rw [h0, map_zero]; simp
    · exact absurd rfl ht
  refine ⟨fun D hD f hf => (hTSS D hD f hf).1, fun f hf i => ?_⟩
  obtain ⟨hTf, hev⟩ := hTSS (TotalDegreeBelow j) subset_rfl f hf
  have hS : Finsupp.single i 1 ∈ boundedExponents R j := mem_boundedExponents _ fun k => by
    rw [Finsupp.single_apply]; split_ifs <;> omega
  have hb : (exponentBidegree w (Finsupp.single i 1)).2 = w i := by
    have h1 := bdeg_add_single w 0 i
    rw [zero_add] at h1; rw [h1]
    have h2 := (hFr.2.2.2.1 i).1
    split_ifs with h <;> simp [exponentBidegree, h] <;> omega
  funext y
  rw [leibniz_coeff_eq_poly_coeff p hFr j c hc (T f) hTf y _ (hev y), coeff_sum_monomial_ite, if_pos hS, hb]
  simp
end
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
