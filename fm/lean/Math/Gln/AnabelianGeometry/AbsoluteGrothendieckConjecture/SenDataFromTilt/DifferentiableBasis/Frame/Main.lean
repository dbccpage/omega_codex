import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.ColumnMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem czeroCombination_c0 {I J : Type} {c : J → ℂ_[p]} (hc : Tendsto c cofinite (𝓝 0))
    {g : J → I → ℂ_[p]} (hg1 : ∀ j i, ‖g j i‖ ≤ 1) (hg0 : ∀ j, Tendsto (g j) cofinite (𝓝 0)) :
    Tendsto (fun i => ∑' j, c j * g j i) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ j, ‖c j‖ ≤ C := by
    obtain ⟨C, hC0, hC⟩ := c0_bdd (p := p) (v := c) hc
    exact ⟨C, hC0, hC⟩
  have hC1 : 0 < C + 1 := by linarith
  have hF : {j | ¬ ‖c j‖ < ε / 2}.Finite := by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 hc _ (half_pos hε))
  have hG : ∀ j, {i | ¬ ‖g j i‖ < ε / (2 * (C + 1))}.Finite := fun j => by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 (hg0 j) _ (div_pos hε (by positivity)))
  rw [eventually_cofinite]
  refine (hF.biUnion fun j _ => hG j).subset ?_
  intro i hi
  have hi' : ε ≤ ‖∑' j, c j * g j i‖ := by simpa using hi
  by_contra hcon
  have hle : ‖∑' j, c j * g j i‖ ≤ ε / 2 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le fun j => ?_
    rw [norm_mul]
    by_cases hj : ‖c j‖ < ε / 2
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hg1 j i)).trans hj.le
    · have hgi : ‖g j i‖ < ε / (2 * (C + 1)) := by
        by_contra h'
        exact hcon (Set.mem_biUnion (x := j) hj h')
      calc ‖c j‖ * ‖g j i‖ ≤ (C + 1) * (ε / (2 * (C + 1))) :=
            mul_le_mul (by linarith [hC j]) hgi.le (norm_nonneg _) hC1.le
        _ = ε / 2 := by field_simp
  linarith [half_lt_self hε]

theorem decompletionFrameVec_le {I : Type} {d : ℕ} {b : Fin d → ℂ_[p]} {F0 : I → I → ℂ_[p]}
    {X : (Fin d × I) → (Fin d × I) → ℂ_[p]} (hb : ∀ i, ‖b i‖ ≤ 1) (hF0 : ∀ i k, ‖F0 i k‖ ≤ 1)
    (hX : isNullColMatrix X) (hXn : matrixSupNorm X ≤ 1) (j : Fin d × I) (i : I) :
    ‖decompletionFrameVec p b F0 X j i‖ ≤ 1 := by
  classical
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one (fun j' => ?_)
  rw [norm_mul, norm_mul]
  have h1 : ‖infiniteIdentityMatrix j' j + X j' j‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · unfold infiniteIdentityMatrix; split_ifs <;> simp
    · exact (norm_entry_le_matrixSupNorm hX j' j).trans hXn
  calc ‖infiniteIdentityMatrix j' j + X j' j‖ * (‖b j'.1‖ * ‖F0 i j'.2‖) ≤ 1 * (1 * 1) := by
        gcongr
        · exact hb _
        · exact hF0 _ _
    _ = 1 := by ring

theorem decompletionFrameVec_c0 {I : Type} {d : ℕ} {b : Fin d → ℂ_[p]} {F0 : I → I → ℂ_[p]}
    {X : (Fin d × I) → (Fin d × I) → ℂ_[p]} (hb : ∀ i, ‖b i‖ ≤ 1) (hF0m : isNullColMatrix F0)
    (hF0 : ∀ i k, ‖F0 i k‖ ≤ 1) (hX : isNullColMatrix X) (j : Fin d × I) :
    Tendsto (decompletionFrameVec p b F0 X j) cofinite (𝓝 0) := by
  have hcol : Tendsto (fun j' => (infiniteIdentityMatrix j' j + X j' j) * b j'.1) cofinite (𝓝 0) := by
    have h1 : Tendsto (fun j' => infiniteIdentityMatrix j' j + X j' j) cofinite (𝓝 0) := by
      have := (isMat_add isMat_one hX).2 j
      simpa using this
    rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j' => ?_) h1
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have := czeroCombination_c0 (p := p) hcol (g := fun j' i => F0 i j'.2) (fun j' i => hF0 i j'.2)
    (fun j' => hF0m.2 j'.2)
  refine this.congr (fun i => ?_)
  unfold decompletionFrameVec
  exact tsum_congr (fun j' => by ring)

theorem existsDifferentiableBasis_of_frame (hF0 : existsIntegralFixedBasis p) (hLin : decompletionProductFamily p) (hFr : frameColumnsInvertible p)
    (hExt : frameUniformDerivative p) : existsDifferentiableBasis p := by
  intro hT1C hDii hT23 I _ H H' V g0 l Bt Bt'' d Q b ep hH hV hH' hH'H hnorm hg0 hl hg0l hTr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨F0, F0', hF0m, hF0'm, h1, h2, hF0b, hF0'b, hfix, hD⟩ :=
    hF0 hT1C I H H' V g0 Bt Bt'' d Q b ep hH hV hH' hH'H hg0 hTr
  obtain ⟨-, -, -, -, -, -, -, -, hReps, hcard, hb, hep0, hep1, hdet⟩ := hTr
  set ep' := max ep (1 / 16 : ℝ) with hep'
  have hep'0 : 0 ≤ ep' := le_max_of_le_left hep0
  have hep'1 : ep' < 1 / 8 := max_lt hep1 (by norm_num)
  have hdet' : (p : ℝ) ^ (-ep') ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j)).det‖ :=
    (Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg (le_max_left _ _))).trans hdet
  have hD' : matrixSupNorm (tsumMatrixMul F0' (tsumMatrixMul (V g0) (fun i k => g0 • F0 i k)) - infiniteIdentityMatrix) ≤
      (p : ℝ) ^ (ep' - 1) :=
    hD.trans (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith [le_max_right ep (1/16 : ℝ)]))
  obtain ⟨X, Y, hX, hXn, hY, hYn, hYK, hrel, hτ⟩ := hLin hDii hT23 I H H' V g0 l F0 F0' d Q b ep'
    hH hV hH' hH'H hnorm hg0 hl hg0l hF0m hF0'm h1 h2 hF0b hF0'b hfix hD' hReps hcard hb hep'0
    hep'1 hdet'
  have hd : 0 < d := by
    obtain ⟨q, ⟨hq, -⟩, -⟩ := hReps.2 1 (one_mem _)
    rw [← hcard]; exact Finset.card_pos.mpr ⟨q, hq⟩
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i => (hb i).1
  obtain ⟨i0, F', hFm, hF'm, hFF', hF'F, hF'n⟩ :=
    hFr I d Q b ep' F0 F0' X hd hF0m hF0'm h1 h2 hF0b hF0'b hX hXn hb1 hep'0 hep'1 hdet'
  obtain ⟨H'', Θ, hH''o, hH''H', hΘ, hΘb, hlim⟩ :=
    hExt I H H' V g0 l d b F0 X Y hH hV hH' hH'H hg0 hl hg0l hF0m hF0b hb1 hX hXn hY hYn hYK
      hrel hτ
  have hXn1 : matrixSupNorm X ≤ 1 :=
    hXn.trans (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by norm_num))
  set g := decompletionFrameVec p b F0 X with hg
  have hgle : ∀ j i, ‖g j i‖ ≤ 1 := fun j i => decompletionFrameVec_le hb1 hF0b hX hXn1 j i
  have hg0c : ∀ j, Tendsto (g j) cofinite (𝓝 0) := fun j =>
    decompletionFrameVec_c0 hb1 hF0m hF0b hX j
  set G : I → I → ℂ_[p] := fun i k => ∑' j', Θ j' (i0, k) * g j' i with hGdef
  have hlp : (0 : ℝ) ≤ (p : ℝ) ^ ((l : ℝ) + 1) := by positivity
  have hGb : ∀ i k, ‖G i k‖ ≤ (p : ℝ) ^ ((l : ℝ) + 1) := by
    intro i k
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hlp (fun j' => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hgle j' i)).trans (hΘb j' _)
  have hGm : isNullColMatrix G := by
    refine ⟨⟨_, hGb⟩, fun k => ?_⟩
    exact czeroCombination_c0 (p := p) (hΘ.2 (i0, k)) hgle hg0c
  refine ⟨H'', fun i k => g (i0, k) i, F', G, hH''H', ⟨hH''o, hFm, hF'm, hGm, hFF', hF'F, ?_, ?_⟩,
    ?_, hF'n⟩
  · intro σ hσ hχ
    funext i k
    have := congrFun (hτ σ ⟨hH''H' hσ, hχ⟩ (i0, k)) i
    exact this
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlim (ε / 2) (half_pos hε)] with σ hσ
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (matrixSupNorm_nonneg _)]
    refine lt_of_le_of_lt (matrixSupNorm_le_of_forall_le (half_pos hε).le (fun i k => ?_)) (half_lt_self hε)
    exact hσ (i0, k) i
  · refine (matrixSupNorm_le_of_forall_le hlp hGb).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
