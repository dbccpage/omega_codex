import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Transfer.LevelEstimate

namespace AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_norm_le_of_continuous_top {F : Type} [Group F] [TopologicalSpace F] [CompactSpace F] {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (h : Continuous φ) : ∃ C : ℝ, ∀ v, ‖φ v‖ ≤ C := by
  have hc : Continuous fun y : F => φ ⟨y, trivial⟩ := h.comp (continuous_id.subtype_mk _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun v => hC v trivial⟩

theorem orthogonalWeightOneEigenvectors_of_traceFromLevel (hBAS : BasicProperties₂ p) (hsurfaceSubgroups : OpenSubgroupSurfaceQuotient p) (hLEV : LevelProperties p) (hQ : Q12_Cut p) (hconjStableSpace : StabilityStep p)
    (hTW : ConjugationShiftsByInnerDerivation p) (hTRF : TransferProperties p) (hNRM : NormBoundOnLevel p) (hcharDecomp : FiniteExponentCharacterDecomposition p) : OrthogonalWeightOneEigenvectors p := by
  intro B c T hT h1 hU hg φ hφ κ hκ f hf hk
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hO : IsOpenNormalOverCusps c ⊤ := ⟨inferInstance, by simp, le_top⟩
  have hB := hBAS B c T hT ⊤ hO
  have hφ' := (hB.sub 0).2 _ hφ
  have hκ' := (hB.sub 1).2 _ hκ
  by_cases h0 : κ = 0
  · obtain ⟨l, K, hG⟩ := hQ B c T hT hU ⊤ hO
    refine ⟨l φ, fun v => ?_⟩
    simpa using hG.2.2 1 ![φ] ![κ] f (by simpa using hφ) (by simp [h0]) hf hk v
  obtain ⟨x0, hx0⟩ := Function.ne_iff.1 h0
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous_top p hκ'.1.1
  obtain ⟨C', hC'⟩ := exists_norm_le_of_continuous_top p hφ'.1.1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hC0' : 0 ≤ C' := (norm_nonneg _).trans (hC' 1)
  obtain ⟨C0, hC1, hN⟩ := hNRM B c T hT
  have hη := nn_mem_ew_one hB hφ hκ hf hk
  refine exists_eq_mul_of_approx_mem_line (fun v : (⊤ : Subgroup c.F) => NN p T f v) κ (C0 ^ 3 * C' * C + C0 * C) hx0 fun k hk1 => ?_
  obtain ⟨M, hM, hidx⟩ := (hLEV B c).1 h1 k
  have hBM := hBAS B c T hT M hM.1
  obtain ⟨g, α, β, hS, hg2⟩ := (hsurfaceSubgroups B c).1 M hM.1
  have hg8 : 8 ≤ g := by
    have a1 : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    have a2 : p ^ 3 ≤ p ^ (2 * c.g * k) := Nat.pow_le_pow_right hp.pos (by nlinarith)
    omega
  obtain ⟨l, K, hG, hKs⟩ := hconjStableSpace B c T hT M hM.1 g α β hS hg8 (hQ B c T hT hU M hM.1)
  have hc := fun q => (hTW B c T hT M hM.1 q).1
  obtain ⟨V0, hV0, hi0, hV1⟩ := exists_subgroup_index_le_conj_sub_mem hcharDecomp hM.1.1 hBM k hM.2.1 hM.2.2 (fun q => hc q 1) hG.1 hG.2.1 hKs
  obtain ⟨hn0, hn1⟩ := ne_zero_and_norm_mul_pow_seven_le_one (p := p) (h := 2 * c.g) (by omega)
    ((Subgroup.relIndex_mul_index hV0).trans hidx) hi0
  obtain ⟨hinv, htr⟩ := hTRF B c k M hM g α β hS
  obtain ⟨t, ht, hte⟩ := htr V0 hV0
  obtain ⟨b, hb, hbn, hbe⟩ := hte κ hκ' C hC
  set P := (p : ℝ) ^ k with hP
  have hP1 : 1 ≤ P := one_le_pow₀ hp1
  have hκM := restriction_mem_ew hB hBM hκ
  obtain ⟨b1, hb1, hn, e⟩ := exists_weightOne_bounded_trace_eq hM.1.1 hBM t hc (hN k M hM) hκM hb hbn hbe
  have hfM : HasBilinearPart p M ![restrictFromTop M φ] ![restrictFromTop M κ] f := ⟨AdjointOperator.ad_pol_le le_top hf.1, hf.2.1, fun u v => by
    simpa [restrictFromTop] using hf.2.2 ⟨u, trivial⟩ ⟨v, trivial⟩⟩
  refine ⟨l (restrictFromTop M φ), fun v => ?_⟩
  set a := l (restrictFromTop M φ) with ha
  have st := norm_nilpotent_sub_mul_le hM.1.1 hBM hS hn0 t hinv (one_le_mul_of_one_le_of_one_le hC1 hP1) (hN k M hM) hG
    (restriction_mem_ew hB hBM hφ) hκM hb1 (fun i => cj_restriction hM.1.1 _ hφ') (fun i => hV1 _ (ht i) _ hb1) e hn
    (fun w => hC' _) hfM hk ⟨(v : c.F) ^ p ^ k, hM.2.2 v⟩
  have hE := map_pow_of_mem_hm ((hB.sub 1).2 _ (Submodule.sub_mem _ hη (Submodule.smul_mem _ a hκ))) v (p ^ k)
  have e2 : NN p T f ((v : c.F) ^ p ^ k) - a * restrictFromTop M κ ⟨(v : c.F) ^ p ^ k, hM.2.2 v⟩ =
      ((p ^ k : ℕ) : ℂ_[p]) * (NN p T f v - a * κ v) := hE
  rw [← ha] at st
  rw [show NN p T f ((⟨(v : c.F) ^ p ^ k, hM.2.2 v⟩ : M) : c.F) = NN p T f ((v : c.F) ^ p ^ k) from rfl, e2,
    norm_mul, Nat.cast_pow, norm_pow, norm_prime_padicComplex₄, inv_pow, ← hP, inv_mul_le_iff₀ (by linarith)] at st
  set x := ‖NN p T f v - a * κ v‖
  set y := ‖((M.relIndex V0 : ℕ) : ℂ_[p])‖
  have hy : 0 ≤ y := norm_nonneg _
  have hP0 : 0 ≤ P := by linarith
  have hC00 : 0 ≤ C0 := by linarith
  have b1 : y * P ^ 6 ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (by norm_num)) hy).trans hn1
  have b2 : y * P ^ 4 ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (by norm_num)) hy).trans hn1
  have c1 : 0 ≤ C0 ^ 3 * C' * C := by positivity
  have c2 : 0 ≤ C0 * C := by positivity
  have c3 : 0 ≤ ‖a‖ * (C0 * C) := by positivity
  calc x * P ≤ y * P ^ 6 * (C0 ^ 3 * C' * C) + y * P ^ 4 * (‖a‖ * (C0 * C)) :=
        (mul_le_mul_of_nonneg_right st hP0).trans (le_of_eq (by ring))
    _ ≤ C0 ^ 3 * C' * C + ‖a‖ * (C0 * C) :=
        add_le_add (mul_le_of_le_one_left c1 b1) (mul_le_of_le_one_left c3 b2)
    _ ≤ _ := by nlinarith [norm_nonneg a, mul_nonneg c1 (norm_nonneg a)]
end
end AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
