import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorDerivativeVanishing.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.ValueAtZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorsTateAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EvaluationOfMinors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.MinorIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Contraction.AugmentationBound

namespace AbsoluteGrothendieck.MagnusFoxCusps.ProjectorDerivativeVanishing

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.MagnusFoxCusps
  MvPowerSeries Matrix Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem firstOrder_minor_bound_at_level (hp2 : p ≠ 2) (g m k : ℕ)
    (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p])
    (hM : isNullColMatrix Th) (y : Fin (g * 2 + m) → ℂ_[p])
    (hrk : ∀ z, isLevelTorsionPoint p k z → zeroCuspCoords p z = z → g + m ≤ Module.finrank ℂ_[p]
      (LinearMap.ker (Matrix.toLin' (seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th)))))
    (hcut : ∀ z, isLevelTorsionPoint p k z → seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) =
        seriesMatrixEval p (zeroCuspCoords p z) (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th))
    (s : Fin (g * 2) → ℂ_[p]) (q : Fin (g * 2) → Fin (g * 2) → ZMod (p ^ k))
    (π : Equiv.Perm (Fin (g * 2))) (hs : ∀ i, s i ≠ 0)
    (hrel : ∀ z, isLevelTorsionPoint p k z → zeroCuspCoords p z = z →
          (∀ c, seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ Pi.single (cu g c) 1 = 0 ∧
            seriesMatrixEval p z (directionalDerivationMatrix p y (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th)) *ᵥ Pi.single (cu g c) 1 = 0) ∧
          ∃ r0 r1 : Fin (g * 2 + m) → ℂ_[p],
            (∀ i, r0 (ab m i) = s i * (∏ l, (1 + z (ab m l)) ^ (q i l).val) * z (ab m (π i))) ∧
            seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ r0 = 0 ∧
            seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ r1 +
              seriesMatrixEval p z (directionalDerivationMatrix p y (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th)) *ᵥ r0 = 0)
    (I J : Finset (Fin (g * 2 + m))) (hI : I.card = g + 1) (hJ : J.card = g + 1) :
    ‖minorEpsCoeff (g + 1) (1 - senMatrixConstTerm p Th) (-firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 k) Th y) I J‖ ≤
      (∑ i, ‖y i‖) * ((p : ℝ) ^ (((g * 2 + m : ℕ) : ℝ) + 2 - k) * (max 1 (matrixSupNorm Th)) ^ (g + 1)) *
        ((p : ℝ)⁻¹) ^ ((g + 1) * k) := by
  classical
  have hr0 : 0 < torsionPointRadius p k := torsionRadius_pos (p := p) k
  obtain ⟨A, hAdef⟩ : ∃ A, A = oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th := ⟨_, rfl⟩
  rw [← hAdef] at hrk hcut hrel
  have hAm : ∀ i j, A i j ∈ tateAlgebraEqualRadius ℂ_[p] (g * 2 + m) (torsionPointRadius p k) := by
    rw [hAdef]; exact co_A_mem p hp2 k Th hM
  have hev0 := oneSubSenMatrixAtZero_holds p (g * 2 + m) (g * 2 + m) (sharpRootEpsilonSubOne p hp2 k) Th y
  rw [← hAdef] at hev0
  have htor : ∀ z : Fin (g * 2 + m) → ℂ_[p], isLevelTorsionPoint p k z → ∀ l, ‖z l‖ ≤ torsionPointRadius p k :=
    fun z hz l => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k (z l) (hz l)
  have hrk' : ∀ z, isLevelTorsionPoint p k z → zeroCuspCoords p z = z → g * 2 + m - g ≤ Module.finrank ℂ_[p]
      (LinearMap.ker (Matrix.toLin' (seriesMatrixEval p z A))) := fun z hz hcz => by
    have := hrk z hz hcz
    omega
  have hΦm : ∀ J2 : Finset (Fin (g * 2 + m)),
      sortedMinor (g + 1) A I J2 ∈ tateAlgebraEqualRadius ℂ_[p] (g * 2 + m) (torsionPointRadius p k) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p k) (sortedMinor (g + 1) A I J2) ≤
        (max 1 (matrixSupNorm Th)) ^ (g + 1) := by
    intro J2; rw [hAdef]; exact minorsTateGaussBound_holds p hp2 (g * 2 + m) (g * 2 + m) (g + 1) k Th hM I J2
  have hΦ0 : ∀ J2, ∀ z, isLevelTorsionPoint p k z → evalCpPowerSeries p z (sortedMinor (g + 1) A I J2) = 0 := by
    intro J2 z hz
    rw [(evalCommutesWithMinors_holds p (g * 2 + m) (g * 2 + m) (g + 1) k A hAm z hz y I J2).1, hcut z hz]
    exact minor_eq_zero_of_ker_rank ℂ_[p] (g * 2 + m) g _ (hrk' _ (zeroCuspCoords_tors p hz) (zeroCuspCoords_idem p z)) I J2
  have hc := fun (J2 : Finset (Fin (g * 2 + m))) (i : Fin (g * 2 + m)) =>
    division_at_torsion_points p (g * 2 + m) k (sortedMinor (g + 1) A I J2) (hΦm J2).1 (hΦ0 J2) i
  choose c hcb hcv using hc
  obtain ⟨yJ, hyJ⟩ : ∃ yJ : Finset (Fin (g * 2 + m)) → (Fin (g * 2 + m) → ZMod (p ^ k)) → ℂ_[p],
      yJ = fun J2 a' => ∑ i, y i * c J2 i a' := ⟨_, rfl⟩
  have hevD : ∀ J2, ∀ z, isLevelTorsionPoint p k z →
      evalCpPowerSeries p z (directionalDerivation p y (sortedMinor (g + 1) A I J2)) =
        ∑ a', yJ J2 a' * ∏ l, (1 + z l) ^ (a' l).val := by
    intro J2 z hz
    rw [evalCpPowerSeries_directionalDerivation p hr0 (htor z hz) y (hΦm J2).1]
    have h1 : ∀ i, y i * evalCpPowerSeries p z (invariantDerivationPadicComplex p i (sortedMinor (g + 1) A I J2)) =
        ∑ a', y i * (c J2 i a' * ∏ l, (1 + z l) ^ (a' l).val) := fun i => by
      rw [hcv J2 i z hz, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hyJ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hδz : ∀ J2 z, isLevelTorsionPoint p k z →
      minorEpsCoeff (g + 1) (seriesMatrixEval p z A) (seriesMatrixEval p z (directionalDerivationMatrix p y A)) I J2 =
        ∑ a', yJ J2 a' * ∏ l, (1 + z l) ^ (a' l).val := by
    intro J2 z hz
    rw [← (evalCommutesWithMinors_holds p (g * 2 + m) (g * 2 + m) (g + 1) k A hAm z hz y I J2).2, hevD J2 z hz]
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = ∑ i, ‖y i‖ := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (p : ℝ) ^ (((g * 2 + m : ℕ) : ℝ) + 2 - (k : ℝ)) *
      (max 1 (matrixSupNorm Th)) ^ (g + 1) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by
    rw [hBc]
    have : 0 ≤ max 1 (matrixSupNorm Th) := zero_le_one.trans (le_max_left _ _)
    positivity
  have hcB : ∀ J2 i a', ‖c J2 i a'‖ ≤ Bc := by
    intro J2 i a'
    refine (hcb J2 i a').trans ?_
    rw [hBc]
    gcongr
    exact (hΦm J2).2
  have hyB : ∀ J2 a', ‖yJ J2 a'‖ ≤ Y * Bc := by
    intro J2 a'
    rw [hyJ]
    refine (norm_sum_le _ _).trans ?_
    rw [hYdef, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hcB J2 i a') (norm_nonneg _)
  have hcol : ∀ z, isLevelTorsionPoint p k z → zeroCuspCoords p z = z → ∀ J2 : Finset (Fin (g * 2 + m)),
      J2.card = g + 1 → ∀ c0 : Fin m, cu g c0 ∈ J2 →
      minorEpsCoeff (g + 1) (seriesMatrixEval p z A) (seriesMatrixEval p z (directionalDerivationMatrix p y A)) I J2 = 0 :=
    fun z hz hcz J2 hJ2 c0 hc0 => delta_col g _ _ (cu g c0) (hrk' z hz hcz)
      ((hrel z hz hcz).1 c0).1 ((hrel z hz hcz).1 c0).2 I J2 hI hJ2 hc0
  obtain ⟨yK, hyK⟩ : ∃ yK : Finset (Fin (g * 2)) → (Fin (g * 2) → ZMod (p ^ k)) → ℂ_[p],
      yK = fun J0 b => cuspExponentFiberSum p (yJ (J0.map (handleVarEmbedding m))) b := ⟨_, rfl⟩
  have hyKB : ∀ J0 b, ‖yK J0 b‖ ≤ Y * Bc := fun J0 b => by
    rw [hyK]
    exact cuspExponentFiberSum_le p _ (mul_nonneg hY0 hBc0) (hyB _) b
  have hδK : ∀ (J0 : Finset (Fin (g * 2))) z, isLevelTorsionPoint p k z → zeroCuspCoords p z = z →
      minorEpsCoeff (g + 1) (seriesMatrixEval p z A) (seriesMatrixEval p z (directionalDerivationMatrix p y A)) I
        (J0.map (handleVarEmbedding m)) = groupRingEvalAtRoots p (yK J0) (fun i => 1 + z (ab m i)) := by
    intro J0 z hz hcz
    rw [hδz _ z hz, Finset.sum_congr rfl fun a' _ => by rw [prod_one_add_pow_eq_prod_handle_of_zeroCuspCoords p hcz a'],
      cuspExponentFiberSum_ev p, hyK]
    rfl
  have hKrel : ∀ J' : Finset (Fin (g * 2)), J'.card + 1 = g + 1 → ∀ ζ : Fin (g * 2) → ℂ_[p],
      (∀ l, ζ l ^ (p ^ k) = 1) →
      ∑ i ∈ Finset.univ \ J', (insertionSign J' i : ℂ_[p]) * contractionCoeffAtRoots p s q π i ζ *
        groupRingEvalAtRoots p (yK (insert i J')) ζ = 0 := by
    intro J' hJ' ζ hζ
    have hzt : isLevelTorsionPoint p k (extendTorsionPoint p m ζ) := extendTorsionPoint_tors p hζ
    have hzc : zeroCuspCoords p (extendTorsionPoint p m ζ) = extendTorsionPoint p m ζ := extendTorsionPoint_cut p ζ
    obtain ⟨r0, r1, hr0, hr1, hr2⟩ := (hrel _ hzt hzc).2
    have hJR : (J'.map (handleVarEmbedding m)).card = g := by rw [Finset.card_map]; omega
    have hmain := (firstOrder_minor_identity_of_ker_rank ℂ_[p] (g * 2 + m) g _ _ r0 r1 (hrk' _ hzt hzc) hr1 hr2 I
      (J'.map (handleVarEmbedding m)) hI hJR).1
    have hζz : (fun i => 1 + extendTorsionPoint p m ζ (ab m i)) = ζ := by
      funext i; rw [extendTorsionPoint_ab]; ring
    have hsub : (Finset.univ \ J').map (handleVarEmbedding m) ⊆ (J'.map (handleVarEmbedding m))ᶜ := by
      intro j hj
      rw [Finset.mem_map] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      rw [Finset.mem_compl, Finset.mem_map']
      simpa using hi
    have hzero : ∀ j ∈ (J'.map (handleVarEmbedding m))ᶜ, j ∉ (Finset.univ \ J').map (handleVarEmbedding m) →
        insertionSign (J'.map (handleVarEmbedding m)) j * r0 j *
          minorEpsCoeff (g + 1) (seriesMatrixEval p (extendTorsionPoint p m ζ) A)
            (seriesMatrixEval p (extendTorsionPoint p m ζ) (directionalDerivationMatrix p y A)) I (insert j (J'.map (handleVarEmbedding m))) = 0 := by
      intro j hj1 hj2
      induction j using Fin.addCases with
      | left i =>
        exfalso
        apply hj2
        rw [Finset.mem_compl, show (Fin.castAdd m i : Fin (g * 2 + m)) = handleVarEmbedding m i from rfl,
          Finset.mem_map'] at hj1
        rw [show (Fin.castAdd m i : Fin (g * 2 + m)) = handleVarEmbedding m i from rfl, Finset.mem_map']
        simpa using hj1
      | right c0 =>
        have hnot : Fin.natAdd (g * 2) c0 ∉ J'.map (handleVarEmbedding m) := Finset.mem_compl.1 hj1
        have hcard : (insert (Fin.natAdd (g * 2) c0) (J'.map (handleVarEmbedding m))).card = g + 1 := by
          rw [Finset.card_insert_of_notMem hnot, hJR]
        rw [hcol _ hzt hzc _ hcard c0 (Finset.mem_insert_self _ _), mul_zero]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_map] at hmain
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hmain
    rw [← Finset.map_insert, hδK (insert i J') _ hzt hzc, hζz, handleVarEmbedding_apply, sgn_ab, hr0 i]
    simp only [contractionCoeffAtRoots, extendTorsionPoint_ab, add_sub_cancel]
  have hε : ∀ (J' : Finset (Fin (g * 2))) (i : Fin (g * 2)), i ∉ J' →
      (insertionSign J' i : ℂ_[p]) ≠ 0 := fun J' i _ => by
    unfold insertionSign
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [← hev0.1, ← hev0.2]
  by_cases hJc : ∃ c0 : Fin m, cu g c0 ∈ J
  · obtain ⟨c0, hc0⟩ := hJc
    rw [hcol 0 (isLevelTorsionPoint_zero₂ p) (zeroCuspCoords_zero p) J hJ c0 hc0, norm_zero]
    have : 0 ≤ max 1 (matrixSupNorm Th) := zero_le_one.trans (le_max_left _ _)
    positivity
  · push_neg at hJc
    obtain ⟨J0, hyp189⟩ : ∃ J0 : Finset (Fin (g * 2)), J0 = Finset.univ.filter (fun i => ab m i ∈ J) :=
      ⟨_, rfl⟩
    have hJ0 : J0.map (handleVarEmbedding m) = J := by
      ext j
      induction j using Fin.addCases with
      | left i =>
        rw [show (Fin.castAdd m i : Fin (g * 2 + m)) = handleVarEmbedding m i from rfl, Finset.mem_map', hyp189]
        simp [handleVarEmbedding_apply]
      | right c0 =>
        simp only [Finset.mem_map, handleVarEmbedding_apply]
        constructor
        · rintro ⟨i, -, hi⟩
          exact absurd hi (ab_index_ne_cusp_index i c0)
        · intro h
          exact absurd h (hJc c0)
    have hJ0c : J0.card = g + 1 := by rw [← Finset.card_map (handleVarEmbedding m), hJ0, hJ]
    have hK := augmentationBoundAtTorsionPoints_holds (p := p) (g * 2) k (g + 1) yK (Y * Bc) s q π (fun J' i => (insertionSign J' i : ℂ_[p]))
      hs hε hyKB hKrel J0 hJ0c
    rw [← hJ0, hδK J0 0 (isLevelTorsionPoint_zero₂ p) (zeroCuspCoords_zero p)]
    simp only [groupRingEvalAtRoots, Pi.zero_apply, add_zero, one_pow, Finset.prod_const_one, mul_one]
    rw [← hYdef, ← hBc]
    exact hK

end

end AbsoluteGrothendieck.MagnusFoxCusps.ProjectorDerivativeVanishing
