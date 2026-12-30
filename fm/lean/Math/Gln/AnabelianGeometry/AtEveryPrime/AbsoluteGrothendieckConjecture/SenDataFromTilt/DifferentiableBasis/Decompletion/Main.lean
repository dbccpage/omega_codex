import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.MatrixNearOne

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem decompletionProductFamily_of_two_le_atEveryPrime (hp3 : 2 ≤ p) : decompletionProductFamilyAtEveryPrime p := by
  intro _hDii hT23 I _ H H' V g0 l F0 F0' d Q b ep _hH hV hH' hH'H hnorm hg0 hl hlev hF0 hF0'
    hFF' hF'F hyp154 _hF0'le hfix hD hQ hcard hb hep0 hep8 hdet
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨hspan, hind⟩ := fixedBasisBoundedCoords_holds p H' Q d b ep hH' hnorm hQ hcard
    (fun i => ⟨(hb i).1, (hb i).2.1⟩) hep0 hdet
  have hbfix : ∀ i, isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (b i) := fun i => (hb i).2.1
  have hd : 0 < d := by
    obtain ⟨q, ⟨hq, -⟩, -⟩ := hQ.2 1 (one_mem _)
    rw [← hcard]; exact Finset.card_pos.mpr ⟨q, hq⟩
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hg0H : g0 ∈ H := hH'H hg0
  have hVbd : ∀ σ ∈ H, ∀ i j, ‖V σ i j‖ ≤ 1 := fun σ hσ => (hV.1 σ hσ).2
  have hVg0 : isNullColMatrix (V g0) := (hV.1 g0 hg0H).1
  let fg : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom (baseGaloisGroup p) ℂ_[p] g0
  have hfg : ∀ x, ‖fg x‖ = ‖x‖ := fun x => norm_baseGaloisGroup_smul p g0 x
  have hg0F0 : isNullColMatrix (fun i k => g0 • F0 i k) := isRectCzeroMatrix_map fg hfg hF0
  set D := tsumMatrixMul F0' (tsumMatrixMul (V g0) (fun i k => g0 • F0 i k)) with hDdef
  have hDm : isNullColMatrix D := isMat_mul hF0' (isMat_mul hVg0 hg0F0)
  have hDfix := smul_twisted_conj_entry_eq hV hH'H hg0 hF0 hF0' hFF' hF'F hfix
  have hg0b : ∀ i, isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (g0 • b i) := by
    intro i
    refine fix_intro p (fun τ hτ => ?_)
    have hc : g0⁻¹ * τ * g0 ∈ H' ⊓ cyclotomicCharKer p := Subgroup.mem_inf.mpr
      ⟨H'.mul_mem (H'.mul_mem (H'.inv_mem hg0) (Subgroup.mem_inf.mp hτ).1) hg0,
        HH0_conj g0 τ (Subgroup.mem_inf.mp hτ).2⟩
    have h1 : (g0⁻¹ * τ * g0) • b i = b i := smul_eq_of_isFixedBySubgroup p (hbfix i) hc
    calc τ • g0 • b i = g0 • (g0⁻¹ * τ * g0) • b i := by
          rw [baseGaloisGroup_smul_smul, baseGaloisGroup_smul_smul]; congr 1; group
      _ = g0 • b i := by rw [h1]
  have hyfix : ∀ i k' k, isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (g0 • b i * D k' k) := by
    intro i k' k
    refine fix_intro p (fun τ hτ => ?_)
    rw [baseGaloisGroup_smul_mul, smul_eq_of_isFixedBySubgroup p (hg0b i) hτ, hDfix τ hτ k' k]
  let M : (Fin d × I) → (Fin d × I) → ℂ_[p] := fun j' j =>
    fixedBasisCoord hspan (g0 • b j.1 * D j'.2 j.2) j'.1
  have hMKI : ∀ j' j, M j' j ∈ cyclotomicTowerClosure p := fun j' j =>
    ((fixedBasisCoord_spec hspan (hyfix j.1 j'.2 j.2)).1 j'.1).1
  have hMrel : ∀ (j : Fin d × I) (k' : I),
      g0 • b j.1 * D k' j.2 = ∑ i', M (i', k') j * b i' := fun j k' =>
    (fixedBasisCoord_spec hspan (hyfix j.1 k' j.2)).2
  have hDle : ∀ k' k, ‖D k' k - infiniteIdentityMatrix k' k‖ ≤ (p : ℝ) ^ (ep - 1) := by
    intro k' k
    have h := norm_entry_le_matrixSupNorm (isMat_add hDm (isMat_neg isMat_one)) k' k
    rw [← sub_eq_add_neg] at h
    exact h.trans hD
  have hpe : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (ep - 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  have hMn1 : ∀ j' j, ‖M j' j - infiniteIdentityMatrix j' j‖ ≤ (p : ℝ) ^ (2 * ep - 1) := by
    intro j' j
    let c : Fin d → ℂ_[p] := fun i' => if i' = j.1 ∧ j'.2 = j.2 then 1 else 0
    have hcKI : ∀ i', c i' ∈ cyclotomicTowerClosure p := by
      intro i'
      refine fix_intro p (fun σ _ => ?_)
      show σ • (if i' = j.1 ∧ j'.2 = j.2 then (1 : ℂ_[p]) else 0) =
        (if i' = j.1 ∧ j'.2 = j.2 then (1 : ℂ_[p]) else 0)
      split_ifs
      · exact baseGaloisGroup_smul_one σ
      · exact baseGaloisGroup_smul_zero_padicComplex σ
    have hcl := fixedBasisCoord_close hspan hind hbfix (hyfix j.1 j'.2 j.2) c hcKI j'.1
    have hone : (infiniteIdentityMatrix : (Fin d × I) → (Fin d × I) → ℂ_[p]) j' j = c j'.1 := by
      unfold infiniteIdentityMatrix
      by_cases h : j' = j
      · subst h; simp [c]
      · rw [if_neg h]
        have : ¬ (j'.1 = j.1 ∧ j'.2 = j.2) := fun h' => h (Prod.ext h'.1 h'.2)
        simp only [c, if_neg this]
    rw [hone]
    refine hcl.trans ?_
    have hsum : ∑ i, c i * b i = if j'.2 = j.2 then b j.1 else 0 := by
      by_cases hk : j'.2 = j.2
      · simp [c, hk]
      · simp [c, hk]
    rw [hsum]
    have he : ‖g0 • b j.1 * D j'.2 j.2 - (if j'.2 = j.2 then b j.1 else 0)‖ ≤
        (p : ℝ) ^ (ep - 1) := by
      have e : g0 • b j.1 * D j'.2 j.2 - (if j'.2 = j.2 then b j.1 else 0) =
          g0 • b j.1 * (D j'.2 j.2 - infiniteIdentityMatrix j'.2 j.2) +
            (if j'.2 = j.2 then g0 • b j.1 - b j.1 else 0) := by
        unfold infiniteIdentityMatrix
        by_cases hk : j'.2 = j.2
        · simp [hk]; ring
        · simp [hk]
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_baseGaloisGroup_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb j.1).1).trans (hDle _ _)
      · split_ifs
        · exact (hb j.1).2.2.trans hpe
        · rw [norm_zero]; positivity
    calc (p : ℝ) ^ ep * ‖g0 • b j.1 * D j'.2 j.2 - (if j'.2 = j.2 then b j.1 else 0)‖
        ≤ (p : ℝ) ^ ep * (p : ℝ) ^ (ep - 1) := by gcongr
      _ = (p : ℝ) ^ (2 * ep - 1) := by rw [← Real.rpow_add hp0]; ring_nf
  have hp2e : (p : ℝ) ^ (2 * ep - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)
  have hMbd : ∀ j' j, ‖M j' j‖ ≤ 1 := by
    intro j' j
    have h := IsUltrametricDist.norm_add_le_max (M j' j - infiniteIdentityMatrix j' j) (infiniteIdentityMatrix j' j)
    rw [sub_add_cancel] at h
    refine h.trans (max_le ((hMn1 j' j).trans hp2e) ?_)
    unfold infiniteIdentityMatrix; split_ifs <;> simp
  have hMcol : ∀ j, Tendsto (fun j' => M j' j) cofinite (𝓝 0) := by
    intro j
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hDc := hDm.2 j.2
    have hS : {k' | ¬ ‖D k' j.2‖ < ε / (p : ℝ) ^ ep}.Finite := by
      simpa only [dist_zero_right] using
        eventually_cofinite.1 (Metric.tendsto_nhds.1 hDc _ (div_pos hε (by positivity)))
    rw [eventually_cofinite]
    refine ((Set.finite_univ (α := Fin d)).prod hS).subset ?_
    rintro ⟨i', k'⟩ hik
    refine ⟨Set.mem_univ _, ?_⟩
    intro hlt
    apply hik
    rw [dist_zero_right]
    have h1 := ((fixedBasisCoord_spec hspan (hyfix j.1 k' j.2)).1 i').2
    have h2 : ‖g0 • b j.1 * D k' j.2‖ ≤ ‖D k' j.2‖ := by
      rw [norm_mul, norm_baseGaloisGroup_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb j.1).1
    calc ‖M (i', k') j‖ ≤ (p : ℝ) ^ ep * ‖g0 • b j.1 * D k' j.2‖ := h1
      _ ≤ (p : ℝ) ^ ep * ‖D k' j.2‖ := by gcongr
      _ < (p : ℝ) ^ ep * (ε / (p : ℝ) ^ ep) := by gcongr
      _ = ε := by field_simp
  have hM : isNullColMatrix M := ⟨⟨1, hMbd⟩, hMcol⟩
  have hMn : matrixSupNorm (M - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (2 * ep - 1) :=
    matrixSupNorm_le_of_forall_le (by positivity) (fun j' j => by rw [Pi.sub_apply, Pi.sub_apply]; exact hMn1 j' j)
  obtain ⟨X, Y, hX, hXn, hXKI, hY, hYn, hYKl, hrel⟩ :=
    exists_decompletion_matrix_near_one_atEveryPrime hp3 hT23 g0 l hl hlev ep hep0 hep8 M hMKI hM hMn
  let P : I → (Fin d × I) → ℂ_[p] := fun i j => b j.1 * F0 i j.2
  have hPbd : ∀ i j, ‖P i j‖ ≤ 1 := fun i j => by
    show ‖b j.1 * F0 i j.2‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ (hb j.1).1 (norm_nonneg _) (hyp154 i j.2)
  have hPR : isRectCzeroMatrix P := ⟨⟨1, hPbd⟩, fun j => by
    have h2 := (hF0.2 j.2).const_mul (b j.1)
    rw [mul_zero] at h2
    exact h2⟩
  set A1 : (Fin d × I) → (Fin d × I) → ℂ_[p] := infiniteIdentityMatrix + X with hA1
  have hA1R : isRectCzeroMatrix A1 := isMat_add isMat_one hX
  have hfv : ∀ j i, decompletionFrameVec p b F0 X j i = rectMatrixMul P A1 i j := by
    intro j i
    unfold decompletionFrameVec rectMatrixMul
    refine tsum_congr (fun j' => ?_)
    simp only [P, hA1, Pi.add_apply]; ring
  have hMR : isRectCzeroMatrix M := hM
  have hYR : isRectCzeroMatrix Y := hY
  have hW : tsumMatrixMul (V g0) (fun i k => g0 • F0 i k) = tsumMatrixMul F0 D := by
    rw [hDdef, ← tsumMatrixMul_assoc hF0 hF0' (isMat_mul hVg0 hg0F0), hFF', infiniteIdentityMatrix_tsumMatrixMul]
  have hLD : rectMatrixMul (V g0) (fun i j => g0 • P i j) = rectMatrixMul P M := by
    funext i j
    have hf : Summable (fun q => P i q * M q j) := summable_mul_of_isRectCzeroMatrix hPbd hMR i j
    calc rectMatrixMul (V g0) (fun i j => g0 • P i j) i j
        = g0 • b j.1 * tsumMatrixMul (V g0) (fun i k => g0 • F0 i k) i j.2 := by
          unfold rectMatrixMul tsumMatrixMul
          rw [← (summable_entry_mul_of_isNullColMatrix hVg0 hg0F0 i j.2).tsum_mul_left]
          refine tsum_congr (fun m => ?_)
          show V g0 i m * g0 • (b j.1 * F0 m j.2) = _
          rw [baseGaloisGroup_smul_mul]; ring
      _ = g0 • b j.1 * tsumMatrixMul F0 D i j.2 := by rw [hW]
      _ = ∑' k', F0 i k' * (g0 • b j.1 * D k' j.2) := by
          unfold tsumMatrixMul
          rw [← (summable_entry_mul_of_isNullColMatrix hF0 hDm i j.2).tsum_mul_left]
          exact tsum_congr (fun k' => by ring)
      _ = ∑' k', ∑ i', P i (i', k') * M (i', k') j := by
          refine tsum_congr (fun k' => ?_)
          rw [hMrel j k', Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i' _ => by simp only [P]; ring)
      _ = ∑ i', ∑' k', P i (i', k') * M (i', k') j :=
          Summable.tsum_finsetSum (fun i' _ => hf.prod_factor i')
      _ = ∑' q, P i q * M q j := by
          rw [hf.tsum_prod' (fun i' => hf.prod_factor i'), tsum_fintype]
      _ = rectMatrixMul P M i j := rfl
  suffices k : (∀ j, semilinearMatrixAction p V g0 (decompletionFrameVec p b F0 X j) = fun i => ∑' j', Y j' j * decompletionFrameVec p b F0 X j' i) ∧
      ∀ τ ∈ H' ⊓ cyclotomicCharKer p, ∀ j, semilinearMatrixAction p V τ (decompletionFrameVec p b F0 X j) = decompletionFrameVec p b F0 X j by
    obtain ⟨hgb, hgc⟩ := frame_bd hF0 hyp154 (fun i => (hb i).1) hX fun j j' => (norm_entry_le_matrixSupNorm hX j j').trans (hXn.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Fact.out : p.Prime).one_le) (by norm_num)))
    obtain ⟨Z, z1, z2, z3, z4⟩ := AbsoluteGrothendieck.Q2.se_of_atEveryPrime.1 I d H V g0 l _ Y hV (hH'H hg0) (by omega) hlev hgb hgc hY hYn hYKl k.1
    exact ⟨X, Z, hX, hXn, z1, z2, z3, z4, k.2⟩
  refine ⟨?_, ?_⟩
  · intro j
    funext i
    have hvec : semilinearMatrixAction p V g0 (decompletionFrameVec p b F0 X j) i =
        rectMatrixMul (V g0) (fun m j => g0 • rectMatrixMul P A1 m j) i j := by
      show ∑' m, V g0 i m * g0 • decompletionFrameVec p b F0 X j m = _
      unfold rectMatrixMul
      exact tsum_congr (fun m => by rw [hfv]; rfl)
    have hmap : (fun m j => g0 • rectMatrixMul P A1 m j) =
        rectMatrixMul (fun i j => g0 • P i j) (fun i j => g0 • A1 i j) := by
      funext m j'; exact map_rectMatrixMul fg hfg hPbd hA1R m j'
    have hg0P : isRectCzeroMatrix (fun i j => g0 • P i j) := isRectCzeroMatrix_map fg hfg hPR
    have hg0A1 : isRectCzeroMatrix (fun i j => g0 • A1 i j) := isRectCzeroMatrix_map fg hfg hA1R
    have hrel' : rectMatrixMul M (fun i j => g0 • A1 i j) = rectMatrixMul A1 Y := hrel.symm
    rw [hvec, hmap, ← rectMatrixMul_assoc (hVbd g0 hg0H) hg0P hg0A1, hLD,
      rectMatrixMul_assoc hPbd hMR hg0A1, hrel', ← rectMatrixMul_assoc hPbd hA1R hYR]
    show ∑' j', rectMatrixMul P A1 i j' * Y j' j = _
    exact tsum_congr (fun j' => by rw [← hfv, mul_comm])
  · intro τ hτ j
    funext i
    have hτH : τ ∈ H := hH'H (Subgroup.mem_inf.mp hτ).1
    have hVτ : isNullColMatrix (V τ) := (hV.1 τ hτH).1
    let fτ : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom (baseGaloisGroup p) ℂ_[p] τ
    have hfτ : ∀ x, ‖fτ x‖ = ‖x‖ := fun x => norm_baseGaloisGroup_smul p τ x
    have hτF0 : isNullColMatrix (fun i k => τ • F0 i k) := isRectCzeroMatrix_map fτ hfτ hF0
    have hτP : isRectCzeroMatrix (fun i j => τ • P i j) := isRectCzeroMatrix_map fτ hfτ hPR
    have hτA1R : isRectCzeroMatrix (fun i j => τ • A1 i j) := isRectCzeroMatrix_map fτ hfτ hA1R
    have hvec : semilinearMatrixAction p V τ (decompletionFrameVec p b F0 X j) i =
        rectMatrixMul (V τ) (fun m j => τ • rectMatrixMul P A1 m j) i j := by
      show ∑' m, V τ i m * τ • decompletionFrameVec p b F0 X j m = _
      unfold rectMatrixMul
      exact tsum_congr (fun m => by rw [hfv]; rfl)
    have hmap : (fun m j => τ • rectMatrixMul P A1 m j) =
        rectMatrixMul (fun i j => τ • P i j) (fun i j => τ • A1 i j) := by
      funext m j'; exact map_rectMatrixMul fτ hfτ hPbd hA1R m j'
    have hVτP : rectMatrixMul (V τ) (fun i j => τ • P i j) = P := by
      funext a c
      have hfx := congrFun (congrFun (hfix τ hτ) a) c.2
      show ∑' m, V τ a m * τ • (b c.1 * F0 m c.2) = b c.1 * F0 a c.2
      rw [← hfx]
      unfold tsumMatrixMul
      rw [← (summable_entry_mul_of_isNullColMatrix hVτ hτF0 a c.2).tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      rw [baseGaloisGroup_smul_mul, smul_eq_of_isFixedBySubgroup p (hbfix c.1) hτ]; ring
    have hτA1 : (fun i j => τ • A1 i j) = A1 := by
      funext a c
      show τ • ((infiniteIdentityMatrix : (Fin d × I) → (Fin d × I) → ℂ_[p]) a c + X a c) =
        (infiniteIdentityMatrix : (Fin d × I) → (Fin d × I) → ℂ_[p]) a c + X a c
      rw [baseGaloisGroup_smul_add, smul_one', smul_eq_of_isFixedBySubgroup p (hXKI a c) (Subgroup.mem_inf.mp hτ).2]
    rw [hvec, hmap, ← rectMatrixMul_assoc (hVbd τ hτH) hτP hτA1R, hVτP, hτA1, hfv]

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
