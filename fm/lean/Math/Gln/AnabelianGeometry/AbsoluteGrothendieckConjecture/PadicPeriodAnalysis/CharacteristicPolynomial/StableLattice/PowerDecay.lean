import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Assembly.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

theorem operatorIterateDecay_thm : operatorIterateDecay := by
  intro p C' _ _ g G _ _ act d B x la' hp hla r hr ⟨s, hs, K, hK⟩
  have hr0 : 0 < r := admissible_radius_pos hr hp
  have hrh : ∀ _ : Fin g, 0 < r := fun _ => hr0
  have hL0 : 0 < ‖la'‖ := lt_trans (by exact_mod_cast hp) hla
  have hshC : ∀ (a : C') w, w ∈ idempotentBundleSections (B.e r) r →
      shiftedConnection B x ((MvPowerSeries.C a : MvPowerSeries (Fin g) C') • w) =
        (MvPowerSeries.C a : MvPowerSeries (Fin g) C') • shiftedConnection B x w := by
    intro a w hw
    unfold shiftedConnection
    rw [B.nabla_leibniz r hr _ (C_mem_tateAlgebraEqualRadius₂ a) w hw, MvPowerSeries.c_eq_algebraMap, Derivation.map_algebraMap,
      zero_smul, zero_add, smul_sub, smul_comm]
  have hshS : ∀ w, w ∈ idempotentBundleSections (B.e r) r → shiftedConnection B x w ∈ idempotentBundleSections (B.e r) r := fun w hw =>
    idempotentBundleSections_sub_mem (B.connectionMem r hr w hw) (idempotentBundleSections_C_smul_mem _ hw)
  have hshk : ∀ k w, w ∈ idempotentBundleSections (B.e r) r → (shiftedConnection B x)^[k] w ∈ idempotentBundleSections (B.e r) r := by
    intro k; induction k with
    | zero => intro w hw; exact hw
    | succ k ih => intro w hw; rw [Function.iterate_succ_apply']; exact hshS _ (ih w hw)
  have hUk : ∀ k w, w ∈ idempotentBundleSections (B.e r) r → (normalizedShiftedConnection B x la')^[k] w =
      (MvPowerSeries.C (la'⁻¹ ^ k) : MvPowerSeries (Fin g) C') • (shiftedConnection B x)^[k] w := by
    intro k; induction k with
    | zero => intro w hw; simp
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply', ih w hw, Function.iterate_succ_apply']
      unfold normalizedShiftedConnection
      rw [hshC _ _ (hshk k w hw), smul_smul, ← map_mul, pow_succ, mul_comm (la'⁻¹ ^ k)]
  have hcol : ∀ j, (fun l => B.e r l j) ∈ idempotentBundleSections (B.e r) r := by
    intro j
    refine ⟨fun l => B.e_mem r hr l j, ?_⟩
    funext l
    have := congrFun (congrFun (B.e_idem r hr) l) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  set s' := max s 0 with hs'
  have hgrow : ∀ w ∈ idempotentBundleSections (B.e r) r, ∀ k,
      vectorGaussNorm r ((shiftedConnection B x)^[k] w) ≤ |K| * s' ^ k * vectorGaussNorm r w := by
    intro w hw k
    have hV0 : 0 ≤ vectorGaussNorm r w := Real.iSup_nonneg fun i => polyradiusGaussNorm_nonneg _ _
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [hs', max_eq_left hs0]
      refine (hK w hw k).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hs0 _)) hV0
    · have hV : vectorGaussNorm r w = 0 := by
        by_contra hne
        have hVp : 0 < vectorGaussNorm r w := lt_of_le_of_ne hV0 (Ne.symm hne)
        have h0 := hK w hw 0
        have h1 := hK w hw 1
        simp only [pow_zero, mul_one, pow_one, Function.iterate_zero_apply, Function.iterate_one] at h0 h1
        have hK1 : 1 ≤ K := by
          by_contra hc; push_neg at hc; nlinarith
        have h2 : 0 ≤ vectorGaussNorm r (shiftedConnection B x w) := Real.iSup_nonneg fun i => polyradiusGaussNorm_nonneg _ _
        nlinarith
      rw [hV, mul_zero]
      have := hK w hw k
      rw [hV, mul_zero] at this
      exact this
  set t := s' / ‖la'‖ with ht
  have ht0 : 0 ≤ t := div_nonneg (le_max_right _ _) hL0.le
  have ht1 : t < 1 := by
    rw [ht, div_lt_one hL0]; exact max_lt hs (lt_of_le_of_lt (Nat.cast_nonneg p) hla)
  set V := ∑ j, vectorGaussNorm r (fun l => B.e r l j) with hV
  have hVj : ∀ j, vectorGaussNorm r (fun l => B.e r l j) ≤ V := fun j =>
    Finset.single_le_sum (f := fun j => vectorGaussNorm r (fun l => B.e r l j))
      (fun j _ => Real.iSup_nonneg fun i => polyradiusGaussNorm_nonneg _ _) (Finset.mem_univ j)
  have hVn : 0 ≤ V := Finset.sum_nonneg fun j _ => Real.iSup_nonneg fun i => polyradiusGaussNorm_nonneg _ _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (|K| * V + 1)) ht1
  refine ⟨N, fun j i => ?_⟩
  have hw := hcol j
  rw [hUk _ _ hw]
  have hmem := (hshk (N + 1) _ hw).1 i
  change polyradiusGaussNorm (fun _ : Fin g => r) (MvPowerSeries.C (la'⁻¹ ^ (N + 1)) * (shiftedConnection B x)^[N + 1] _ i) ≤ 1
  rw [polyradiusGaussNorm_mul hrh (C_mem_tateAlgebraEqualRadius₂ _) hmem, polyradiusGaussNorm_C, norm_pow, norm_inv]
  have hle : polyradiusGaussNorm (fun _ : Fin g => r) ((shiftedConnection B x)^[N + 1] (fun l => B.e r l j) i) ≤
      vectorGaussNorm r ((shiftedConnection B x)^[N + 1] (fun l => B.e r l j)) :=
    le_ciSup (f := fun i => polyradiusGaussNorm (fun _ : Fin g => r) ((shiftedConnection B x)^[N + 1] (fun l => B.e r l j) i))
      (Set.finite_range _).bddAbove i
  have hg := (hgrow _ hw (N + 1))
  have key : ‖la'‖⁻¹ ^ (N + 1) * (|K| * s' ^ (N + 1) * V) = |K| * V * t ^ (N + 1) := by
    rw [ht, div_pow, inv_pow]; ring
  have htN : t ^ (N + 1) ≤ t ^ N := pow_le_pow_of_le_one ht0 ht1.le (Nat.le_succ N)
  calc ‖la'‖⁻¹ ^ (N + 1) * polyradiusGaussNorm (fun _ : Fin g => r) ((shiftedConnection B x)^[N + 1] (fun l => B.e r l j) i)
      ≤ ‖la'‖⁻¹ ^ (N + 1) * (|K| * s' ^ (N + 1) * V) := by
        gcongr
        refine hle.trans (hg.trans ?_)
        gcongr
        exact hVj j
    _ = |K| * V * t ^ (N + 1) := key
    _ ≤ (|K| * V + 1) * (1 / (|K| * V + 1)) := by
        have : |K| * V * t ^ (N + 1) ≤ (|K| * V + 1) * t ^ N := by
          have h1 : 0 ≤ |K| * V := mul_nonneg (abs_nonneg K) hVn
          nlinarith [pow_nonneg ht0 N, pow_nonneg ht0 (N + 1)]
        refine this.trans ?_
        exact mul_le_mul_of_nonneg_left hN.le (by positivity)
    _ = 1 := by field_simp

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
