import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.InductiveStep.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.InductionStep.MonomialBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.InductionStep.Monotonicity
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.InductiveStepBounds
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem step_of (hTOP : TopBidegreeCoeffHom p) (hQF : BidegreeSpanBasicFacts p) (hINT : FreeOnDifferentials p) (hNRM : FunctionNormBound p)
    (hSM : HomSmallOnLevel p) (hFIN : PolyDifferenceFiniteDim p) : LevelGainExceedsBound p := by
  classical
  intro H0 F _ _ _ _ _ _ _ ρ hC T hT D t n hDf hD ht hn h1 h2 V hV hVo hN0 f hf hK
  obtain ⟨j, hDJ⟩ : ∃ j, insert t D ⊆ TotalDegreeBelow j := by
    obtain ⟨j0, hj0⟩ := ((hDf.insert t).image (fun d : ℕ × ℕ => d.1 + d.2)).bddAbove
    refine ⟨j0 + 1, fun d hd => ?_⟩
    have : d.1 + d.2 ≤ j0 := hj0 ⟨d, hd, rfl⟩
    show d.1 + d.2 < j0 + 1
    omega
  obtain ⟨m, M, c, hMc, hdy⟩ := hTOP H0 F ρ hC V hV hVo D t hDf hD ht f hf
  obtain ⟨cN, hN⟩ := hNRM H0 F ρ hC T hT V hV hVo hN0 (j + 1)
  obtain ⟨-, -, -, -, -, hres, -, -, -, -⟩ := hQF H0 F ρ hC V hV hVo
  choose Cc hCc0 hCcb using fun i => step_hom_bound p ρ hSM hC V hVo _ (hMc i).2.1 ((hMc i).2.2 hN0 hK)
  choose CM hCM0 hCMb using fun i => step_mon_bound p ρ hSM hC V hVo t (M i) (hMc i).1
  have hK10 : 0 ≤ ∑ i, Cc i * CM i := Finset.sum_nonneg fun i _ => mul_nonneg (hCc0 i) (hCM0 i)
  have ha0 : 0 ≤ (p : ℝ) ^ cN := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  funext y
  rw [Pi.zero_apply]
  apply step_zero p _ (((p : ℝ) ^ cN + n) ^ n * ∑ i, Cc i * CM i)
  intro k
  obtain ⟨N, hNn, hNo, hNV, hN1, hdiv, hNb⟩ := hN k
  have := hNn
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  obtain ⟨-, Rb, bb, -, hfree, -⟩ := hC.2.2 N hNo
  obtain ⟨-, -, -, -, -, -, -, hxtP, hSSP, -⟩ := hQF H0 F ρ hC N hNn hNo
  obtain ⟨hGenusOneFiniteness, S, -, hSeq⟩ := hFIN H0 F ρ hC T hT N hNn hNo (j + 1)
  have hmemS : ∀ g, g ∈ S ↔ g ∈ Pol p N (j + 1) := fun g => Set.ext_iff.1 hSeq g
  let M' : Fin m → N → ℂ_[p] := fun i => step_res p V N hNV (M i)
  have hM' : ∀ i, M' i ∈ Mon p ρ N t := fun i => hres N hNV t (M i) (hMc i).1
  have hMQ : ∀ i, M' i ∈ BidegreeSpan p ρ N (insert t D) :=
    fun i => step_mon_mem p ρ N (Set.mem_insert t D) (hM' i)
  have hfN : ∀ y, dy p N f y - ∑ i, c i y • M' i ∈ BidegreeSpan p ρ N D := fun y => by
    have := restrict_mem_bidegreeSpan p ρ V N hNV D (hres N hNV) _ (hdy y)
    simp only [map_sub, map_sum, map_smul, restrict_translateDifference] at this
    exact this
  obtain ⟨hI1, -⟩ := hINT H0 F ρ hC N hNn hNo Rb bb hfree D hDf hD
  obtain ⟨-, hI2⟩ := hINT H0 F ρ hC N hNn hNo Rb bb hfree (insert t D) (hDf.insert t)
    (step_lower_insert D t hD ht)
  obtain ⟨h, hhS, hhb, hhq, hhC⟩ := hI2 (fun r => ∑ i, c i ((bb r : N) : F) • M' i) 0
    (fun r => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hMQ i))
    (fun q => Submodule.zero_mem _)
  let s : Finset (F ⧸ N) := Finset.univ.filter (fun q' => q'.out ∉ N)
  have hs : ∀ q' ∈ s, q'.out ∉ N := fun q' hq' => (Finset.mem_filter.1 hq').2
  obtain ⟨g, hgdef⟩ : ∃ g : F → ℂ_[p], g = ∑ q' ∈ s, ∑ i, c i q'.out • xt p N q'.out (M' i) :=
    ⟨_, rfl⟩
  have hg_eq : ∀ y, g y = ∑ q' ∈ s, ∑ i, c i q'.out * xt p N q'.out (M' i) y := by
    intro y
    simp only [hgdef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hgN : ∀ y ∈ N, g y = 0 := fun y hy => by
    rw [hg_eq]
    exact Finset.sum_eq_zero fun q' hq' => Finset.sum_eq_zero fun i _ => by
      rw [extendByZero_eq_zero_of_notMem p N _ y _ (hs q' hq') hy, mul_zero]
  have hgc : Continuous g := (continuous_congr hg_eq).2 (continuous_finsetSum _ fun q' _ =>
    continuous_finsetSum _ fun i _ => continuous_const.mul
      (hxtP j _ (bidegreeSpan_le_of_subset p ρ N hDJ (hMQ i)) q'.out).1)
  have he : f - h - g ∈ CuspQuotientBidegreeFunctionals p ρ N D := by
    refine hI1 _ ((hf.1.sub hhS.1).sub hgc) ?_ (fun r => ?_) (fun q hq => ?_)
    · show f 1 - h 1 - g 1 = 0
      rw [hf.2.1, hhS.2.1, hgN 1 N.one_mem, sub_zero, sub_zero]
    · have hdg : dy p N g ((bb r : N) : F) = 0 := by
        funext v
        simp only [dy]
        rw [hgN _ (N.mul_mem v.2 (bb r : N).2), hgN _ v.2, sub_zero]
        rfl
      rw [translateDifference_sub_sub, hhb r, hdg, sub_zero]
      exact hfN _
    · rw [translateDifference_sub_sub, hhq q hq, hgdef, difference_sum_extendByZero p N s hs c M' q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩),
        Pi.zero_apply, sub_zero]
      exact hfN _
  have hPg : PP T n g = 0 := by
    rw [hgdef, map_sum]
    exact Finset.sum_eq_zero fun q' _ => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h2 N hNn hNo hN1 _ _ (hM' i), smul_zero]
  have hPf : PP T n f = PP T n h := by
    have : f = (f - h - g) + h + g := by abel
    rw [this, map_add, map_add, h1 N hNn hNo hN1 _ he, hPg, zero_add, add_zero]
  rw [hPf]
  have hR0 : 0 < ((p : ℝ)⁻¹) ^ k := by positivity
  have hR1 : ((p : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1)
  have hC0 : 0 ≤ (∑ i, Cc i * CM i) * (((p : ℝ)⁻¹) ^ k) ^ (t.1 + t.2 + 1) := by positivity
  have hu : ∀ r (v : N), ‖(fun r => ∑ i, c i ((bb r : N) : F) • M' i) r v‖ ≤
      (∑ i, Cc i * CM i) * (((p : ℝ)⁻¹) ^ k) ^ (t.1 + t.2 + 1) := by
    intro r v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, pow_succ]
    have hb1 := hCcb i k ⟨_, hNV (bb r : N).2⟩ (hdiv _ (bb r : N).2)
    have hb2 := hCMb i k ⟨_, hNV v.2⟩ (hdiv _ v.2)
    calc ‖c i ((bb r : N) : F)‖ * ‖M' i v‖ ≤
          (Cc i * ((p : ℝ)⁻¹) ^ k) * (CM i * (((p : ℝ)⁻¹) ^ k) ^ (t.1 + t.2)) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (mul_nonneg (hCc0 i) (by positivity))
      _ = Cc i * CM i * ((((p : ℝ)⁻¹) ^ k) ^ (t.1 + t.2) * ((p : ℝ)⁻¹) ^ k) := by ring
  have hhPol : h ∈ S := (hmemS h).2 (hSSP j (polyDifference_mono p ρ N hDJ hhS))
  have hbd := (norm_fallingFactorial_apply_le p T S (fun g hg => (hmemS _).2 (hGenusOneFiniteness g ((hmemS g).1 hg)).2.1)
    ((p : ℝ) ^ ((k : ℝ) + cN)) (by positivity) (fun g hg C hC y => hNb g ((hmemS g).1 hg) C hC y)
    h hhPol _ hC0 (hhC _ hC0 hu (fun q v => by simpa using hC0)) n).2 y
  have hA : (p : ℝ) ^ ((k : ℝ) + cN) = (((p : ℝ)⁻¹) ^ k)⁻¹ * (p : ℝ) ^ cN := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast, inv_pow, inv_inv]
  rw [hA] at hbd
  exact hbd.trans (step_real _ _ _ n (t.1 + t.2) hR0 hR1 ha0 hK10 hn)
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
