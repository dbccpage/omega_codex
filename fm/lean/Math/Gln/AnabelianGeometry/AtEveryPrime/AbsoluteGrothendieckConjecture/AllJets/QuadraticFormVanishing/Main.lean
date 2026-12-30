import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.ConjugationInnerDerivation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.LevelForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.LevelTraces

namespace AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas cj)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
theorem degreeTwoFormVanishes_of_generatorsExist_atEveryPrime (hTA : SenOperatorBasicFactsAtEveryPrime p) (hGEN : GenericOrGeneratorStatementAtEveryPrime p) (hNRM : FunctionNormBoundAtEveryPrime p) (weaklySpecialConjugate₂ : ConjugationShiftsByDirectionAtEveryPrime p) : DegreeTwoFormVanishesAtEveryPrime p := by
  intro B c T hT l hl _ hKap V hV
  obtain ⟨κ, hκ, hO⟩ := hKap V hV
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  suffices key : ∀ φ : c.F → ℂ_[p], (fun v : V => φ v) ∈ WeightHomSpan p c.ρ V 0 → κ (φ ^ 2) = 0 by
    intro f hf z hz
    rw [hO f hf z hz]
    refine form_eq_zero_of_monomials hκ.1 (D := TotalAndWeightOneDegreeBelow 4 1) (fun d hd m hm => ?_) (hf.1.2.2 z)
    by_cases h : d.1 + d.2 = 2
    · have h2 : d = (2, 0) := Prod.ext (by have := hd.2; simp only; omega) (Nat.lt_one_iff.1 hd.2)
      exact kl_mon hκ.1 key m (h2 ▸ hm)
    · exact hκ.2 d h m hm
  intro φ hφ
  by_cases h0 : (fun v : V => φ v) = 0
  · exact hκ.1 _ fun v hv => by simp [show φ v = 0 from congrFun h0 ⟨v, hv⟩]
  obtain ⟨⟨g, α, β, hG, hg⟩, -⟩ := hGEN B c V hV.1
  have hg9 : 9 ≤ g := by have := hV.2; omega
  have hH := mem_hom_of_mem_weightSpace hφ
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have hBV := InnerNilpotentPart.DerivativeBasics.basicProperties_derivative_of_prime_atEveryPrime p B c T hT.2 V hV.1
  obtain ⟨Φ, hΦ, hz⟩ := kl_nz hV.1 hG (by omega) hφ h0
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV.1.2.1).isCompact
  obtain ⟨C, hCb⟩ := isCompact_univ.exists_bound_of_continuousOn hH.1.1.continuousOn
  have hCb : ∀ v : V, ‖φ v‖ ≤ C := fun v => hCb v trivial
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCb 1)
  obtain ⟨hOp, hN⟩ := hNRM B c T hT V hV.1
  obtain ⟨C0, -, hN⟩ := hN 5
  have est : ∀ k : ℕ, ‖108 * (4 * κ (φ ^ 2))‖ * (p : ℝ) ^ k ≤ max C0 1 ^ 8 * C ^ 2 := by
    intro k
    have hM := hOp k
    have hle := FirstOrderJetsCompleteCurves.InductionSteps.st_M_le p V k
    have hidx := kl_idx_atEveryPrime c hG.surface₃ k
    obtain ⟨t, ht, htr⟩ := exists_hom_bounded_trace_from_level_atEveryPrime c hV.1 hM hle (FirstOrderJetsCompleteCurves.InductionSteps.st_M_pow p V k) hG.surface₃
    have hN := hN k
    generalize st_M p V k = M at hM hle hidx t ht htr hN
    have : Finite (c.F ⧸ M) := M.quotient_finite_of_isOpen hM.2.1
    have norms_le_uniformBound : Big M := ⟨hM, hV.2.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero M.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le hle))⟩
    obtain ⟨μ, hμ, hOM⟩ := hKap M norms_le_uniformBound
    obtain ⟨⟨g', α', β', hG', hg'⟩, -⟩ := hGEN B c M hM
    have hg2 : 2 ≤ g' := by have := norms_le_uniformBound.2; omega
    have hBM := InnerNilpotentPart.DerivativeBasics.basicProperties_derivative_of_prime_atEveryPrime p B c T hT.2 M hM
    have hA := hTA B c T hT M hM
    have hTW := fun q => (InnerNilpotentPart.DerivativeBasics.conjugationShiftsByInnerDerivation_holds_atEveryPrime p B c T hT.2 M hM q).1
    have hφM : (fun v : M => φ v) ∈ WeightHomSpan p c.ρ M 0 :=
      hBM.tw 2 0 _ ⟨⟨hH.1.1.comp (continuous_subtype_val.subtype_mk fun v : M => hle v.2),
        fun u v => hH.1.2 ⟨u, hle u.2⟩ ⟨v, hle v.2⟩⟩, fun r hr => hH.2 ⟨r, hle r.2⟩ hr⟩ _
        (InnerNilpotentPart.AdjointOperator.ad_pol_le hle (hBV.ext _ hH).1) (fun v => InnerNilpotentPart.AdjointOperator.extendByZero_coe_apply (fun v : V => φ v) ⟨v, hle v.2⟩)
        fun v => hBV.wt 2 0 _ hφ _ (hBV.ext _ hH).1 (InnerNilpotentPart.AdjointOperator.extendByZero_coe_apply _) ⟨v, hle v.2⟩
    have hres := (FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds_atEveryPrime p B.H0 c.F c.ρ hC V hV.1.1 hV.1.2.1).2.2.2.2.2.1 M hle
    have hΦM : kl_Fam c.ρ M φ Φ := ⟨hφM, fun n => ⟨⟨(hΦ.sk n).1.1, (hΦ.sk n).1.2.1, fun y => by
      have : BidegreeSpan p c.ρ V (TotalAndWeightOneDegreeBelow n 1) ≤ (BidegreeSpan p c.ρ M (TotalAndWeightOneDegreeBelow n 1)).comap
          (LinearMap.funLeft ℂ_[p] ℂ_[p] fun v : M => (⟨v, hle v.2⟩ : V)) :=
        Submodule.span_le.2 fun h ⟨d, hd, hh⟩ => Submodule.subset_span ⟨d, hd, hres d h hh⟩
      exact this ((hΦ.sk n).1.2.2 y)⟩, (hΦ.sk n).2⟩, fun y hy => hΦ.z0 y (hle hy),
      fun n w hw y hy => hΦ.ex n w (hle hw) y (hle hy)⟩
    have e1 : κ (φ ^ 2) = μ (φ ^ 2) := by
      obtain ⟨z, hz, hne⟩ := hz M hM
      have hzV : z ∈ AbelianisationKernel p V := ⟨hle hz.1, fun x hx => hz.2 (fun v : M => x ⟨v, hle v.2⟩)
        ⟨⟨hx.1.1.comp (continuous_subtype_val.subtype_mk _), fun u v => hx.1.2 ⟨u, hle u.2⟩ ⟨v, hle v.2⟩⟩,
          fun r hr => hx.2 ⟨r, hle r.2⟩ hr⟩⟩
      have a := (hO _ (hΦ.sk 4) z hzV).symm.trans (hOM _ (hΦM.sk 4) z hz)
      rw [contraction_family_eq_choose_mul hΦ hκ (a := 2) (fun i hi => by simpa using hi) 4 hzV.1,
        contraction_family_eq_choose_mul hΦM hμ (a := 2) (fun i hi => by simpa using hi) 4 hz.1] at a
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (by decide)) (mul_right_cancel₀ hne a)
    set P := (p : ℝ) ^ k with hP
    have hP1 : 1 ≤ P := one_le_pow₀ hp1.le
    have hA1 : 1 ≤ max C0 1 * P := one_le_mul_of_one_le_of_one_le (le_max_right _ _) hP1
    have hN' : ∀ f ∈ Pol p M 5, ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ y, ‖T f y‖ ≤ max C0 1 * P * C := fun f hf D hD y =>
      (hN f hf D hD y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) ((norm_nonneg _).trans (hD 1)))
    obtain ⟨b, hb, hbn, hbe⟩ := htr _ hH C hCb
    obtain ⟨b0, hb0, hn0, he0⟩ := exists_weightZero_bounded_trace_eq hM.1 hBM t hTW hA1 hN' hφM hb hbn hbe
    have hw : ∀ s : ℤ, (fun v : M => (φ + (s : ℂ_[p]) • extendByZeroLinear₂ p M b0) v) ∈ WeightHomSpan p c.ρ M 0 := fun s => by
      convert Submodule.add_mem _ hφM (Submodule.smul_mem _ (s : ℂ_[p]) hb0) using 2
      simp [extendByZeroLinear_apply]
    have q1 := fun s : ℤ => norm_108_mul_quadraticForm_le_atEveryPrime c.hyp.1.1 hM hA hG' hg2 (hl M hM) hμ hOM hA1 hN' (hw s)
      (C := max C0 1 * P * (P * C)) fun v hv => padicComplex_norm_add_le ((hCb ⟨v, hle hv⟩).trans
        ((le_mul_of_one_le_left hC0 hP1).trans (le_mul_of_one_le_left (by positivity) hA1)))
        (padicComplex_norm_intCast_mul_le s (by rw [extendByZeroLinear_apply b0 ⟨v, hv⟩]; exact hn0 _))
    have q2 := fun (s : ℤ) (q : c.F) => (weaklySpecialConjugate₂ B c T hT M hM q).elim fun a ha =>
      quadraticVanishing_conjInvariant hM hA hG' hg2 (hl M hM) hμ hOM (FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds_atEveryPrime p B.H0 c.F c.ρ hC M hM.1 hM.2.1).2.2.1 q
        (hTW q⁻¹ 0) ha.1 ha.2.2 (hw s)
    have e2 : μ ((4 : ℂ_[p]) • φ ^ 2) = μ (∑ i, ((fun y => (φ + ((1 : ℤ) : ℂ_[p]) • extendByZeroLinear₂ p M b0)
        ((t i)⁻¹ * y * (t i)⁻¹⁻¹)) ^ 2 - (fun y => (φ + ((-1 : ℤ) : ℂ_[p]) • extendByZeroLinear₂ p M b0)
        ((t i)⁻¹ * y * (t i)⁻¹⁻¹)) ^ 2)) := kl_sup hμ.1 fun v hv => by
      have a : φ v = _ := (he0 ⟨v, hv⟩).symm
      rw [Pi.smul_apply, Pi.pow_apply, pow_two, smul_eq_mul, ← mul_assoc, Finset.sum_apply]
      nth_rewrite 2 [a]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have a1 : φ ((t i)⁻¹ * v * t i) = φ v :=
        congrFun (InnerNilpotentPart.TransferCorestriction.cj_eq_self_of_mem₂ hV.1.1 (ht i) hH) ⟨v, hle hv⟩
      have a2 : extendByZeroLinear₂ p M b0 ((t i)⁻¹ * v * t i) = cj p hM.1 (t i) b0 ⟨v, hv⟩ := extendByZeroLinear_apply b0 ⟨_, _⟩
      simp only [inv_inv, Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a1, a2]
      push_cast
      ring
    simp only [map_sum, map_sub, q2, map_smul, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at e2
    have hn : ‖((M.relIndex V : ℕ) : ℂ_[p])‖ * P ^ 11 ≤ 1 := by
      obtain ⟨m, hm⟩ := hidx
      rw [hm, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, InnerNilpotentPart.TransferCorestriction.norm_prime_padicComplex₄, hP, ← pow_mul, inv_pow, mul_right_comm]
      refine mul_le_one₀ ?_ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ m)
      exact inv_mul_le_one_of_le₀ (pow_le_pow_right₀ hp1.le (Nat.mul_le_mul_left k (by omega))) (by positivity)
    have q3 := padicComplex_norm_add_le (q1 1) (padicComplex_norm_intCast_mul_le (-1) (q1 (-1)))
    rw [e1, e2, mul_left_comm, norm_mul, mul_sub, sub_eq_add_neg, ← neg_one_mul]
    push_cast at q3 ⊢
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q3 (norm_nonneg _)) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (by positivity) hn)
    ring
  by_contra hne
  have hpos : 0 < ‖108 * (4 * κ (φ ^ 2))‖ := norm_pos_iff.2 (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hne))
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp1).eventually_gt_atTop
    (max C0 1 ^ 8 * C ^ 2 / ‖108 * (4 * κ (φ ^ 2))‖)).exists
  rw [div_lt_iff₀ hpos, mul_comm ((p : ℝ) ^ k)] at hk
  exact absurd (est k) (not_le.2 hk)

end

end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
