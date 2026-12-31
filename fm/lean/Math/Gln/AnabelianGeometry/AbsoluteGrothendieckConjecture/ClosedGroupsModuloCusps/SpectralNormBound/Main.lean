import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SpectralNormBound.RingToFractions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SpectralNormBound.LatticeConstants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries Matrix

theorem bd_of (p : ℕ) [Fact p.Prime] : Bd_Of p := by
  intro H CC _ _ _ _ _ io h k β r XX la hio hl h0 hG ⟨c, hc, hcb⟩ hX
  refine ⟨fun n => (exists_norm_common_to_sublattices hio hl h0 hG n).imp fun _ h => h.1, ?_⟩
  have hβ := beta_add_of_lin io hl
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have a0 : 0 < r 0 := by simpa [pr] using (hG 0 0).1
  obtain ⟨B, hB0, hB⟩ := bd_lip hio hl
  have h1 : ∀ a : Fin h → ℤ_[p], ‖a‖ ≤ 1 := fun a =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => PadicInt.norm_le_one _
  obtain ⟨δ, hδ, hsep⟩ := bd_delta hio hl XX hX
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (x := δ / (2 * p * B + 1)) (by positivity) (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨T, Ξ, hT, hT', hΞ⟩ := bd_lat p h j
  obtain ⟨q0, χ, hq0, hχ1, hχ2, -⟩ := DiscClassDeformation.FiniteOrderTranslations.exists_orthogonal_quotient_addChars T Ξ hΞ CC
  have hq : 0 < ‖(q0 : CC)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hq0)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ y ∈ XX, ‖y‖ ≤ Y :=
    ⟨∑ y ∈ XX, ‖y‖, fun y hy => Finset.single_le_sum (f := fun y => ‖y‖) (fun _ _ => norm_nonneg _) hy⟩
  set u : (Fin h → ℤ_[p]) → Fin h → ℤ_[p] := fun a => (p : ℤ_[p]) ^ j • a with hu
  have hz : ‖io (GaussFieldAbelConverse.zc p ((p : ℤ_[p]) ^ j))‖ = ((p : ℝ)⁻¹) ^ j := by
    rw [hio, De.norm_zc_eq_norm, norm_pow, PadicInt.norm_p]
  have hl' : DiscClassDeformation.Lin io fun i a => β i (u a) := fun i a => by
    simp only [hu, bd_smul hl]
    rw [hl i a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hβ' := beta_add_of_lin io hl'
  have h0' : (fun i a => β i (u a)) 0 ≠ 0 := fun e => h0 (funext fun a => by
    have e1 : β 0 (u a) = 0 := congrFun e a
    rw [hu, bd_smul hl, mul_eq_zero] at e1
    refine e1.resolve_left (norm_pos_iff.1 ?_)
    rw [hz]; positivity)
  have hG' : GenericAtAllScales (fun i a => β i (u a)) r := fun t i => ⟨(hG t i).1, (hG t i).2.1, fun a => (hG t i).2.2 _⟩
  have hB1 : ∀ a, ‖β 0 a‖ ≤ B := fun a => (hB a).trans (mul_le_of_le_one_right hB0 (h1 a))
  obtain ⟨n1, hn1⟩ := exists_level_pderiv_norm_bound hio hl h0 hG hB1
  obtain ⟨n2, hn2⟩ := exists_level_pderiv_norm_bound hio hl' h0' hG' (B := ((p : ℝ)⁻¹) ^ j * B) fun a => by
    rw [hu, bd_smul hl, norm_mul, hz]
    exact mul_le_mul_of_nonneg_left (hB1 a) (by positivity)
  obtain ⟨n3, hn3⟩ := pow_unbounded_of_one_lt (expConvergenceRadius p / (r 0 * c * ((p : ℝ)⁻¹) ^ j)) hp
  obtain ⟨C0, hC⟩ := bd_ring H k (max (2 * p * B) (max (la / r 0) Y)) δ ‖(q0 : CC)‖⁻¹ hδ (inv_pos.2 hq)
  refine ⟨C0, max n1 (max n2 n3), fun n hn ν hν A q ε x a x0 K hA he hK i => ?_⟩
  simp only [max_le_iff] at hn
  have hr0 : ∀ i, 0 < pr p n r i := fun i => (hG n i).1
  have hr : ∀ i, 0 ≤ pr p n r i := fun i => (hr0 i).le
  obtain ⟨ν', hν1, hν2⟩ := exists_norm_common_to_sublattices hio hl h0 hG n
  have huq := multiplicativeSpectralNorm_unique hr hβ hν1 hν
  let R := characterSumSubring₂ hr hβ ⊤
  have hCm : ∀ y : CC, (C y : PS 1 CC) ∈ R := C_mem_characterSumFunctions₂ (additiveForm_apply_zero hβ) (Set.mem_univ _)
  have hXl := gaussLe_X (CC := CC) hr 0
  have hXm : (X 0 : PS 1 CC) ∈ R := ⟨_, DLe_of_Le_of_zero_mem (additiveForm_apply_zero hβ) (Set.mem_univ _) hXl⟩
  have hXn : ν (X 0) = (p : ℝ) ^ n * r 0 := by
    rw [multiplicativeSpectralNorm_eq_gaussNorm hio hl (hG n) hν _ hXl.1, polyradiusGaussNorm_X hr0]; simp [pr]
  have hsm : ∀ a, pr p n r 0 * ‖β 0 a‖ < expConvergenceRadius p → a ∈ T := fun a ha => hT' a (by
    by_contra hh
    rw [div_lt_iff₀ (by positivity)] at hn3
    have h2 : (p : ℝ) ^ n3 ≤ (p : ℝ) ^ n := pow_le_pow_right₀ hp.le hn.2.2
    have h3 : c * ((p : ℝ)⁻¹) ^ j ≤ ‖β 0 a‖ := (mul_le_mul_of_nonneg_left (not_le.1 hh).le hc.le).trans (hcb a)
    have h4 : (p : ℝ) ^ n3 * (r 0 * (c * ((p : ℝ)⁻¹) ^ j)) ≤ (p : ℝ) ^ n * (r 0 * ‖β 0 a‖) := by gcongr
    simp only [pr, zpow_natCast] at ha
    linarith)
  classical
  have key := hC R (fun f => ν f)
    { toFun := fun f => ⟨pderiv (R := CC) 0 f.1, pderiv_mem_holomorphic_plane hβ hr0 f.2⟩, map_zero' := Subtype.ext (map_zero _),
      map_add' := fun f g => Subtype.ext (map_add _ _ _) } CC ((C : CC →+* PS 1 CC).codRestrict R hCm) ⟨X 0, hXm⟩
    ((characterSumSubring₂ hr hβ' ⊤).comap R.subtype) _ Ξ (fun ξ => ⟨br β ξ, bracket_mem_characterSumFunctions (Set.mem_univ _)⟩) (β 0)
    (2 * p * (((p : ℝ)⁻¹) ^ j * B)) (fun i l => ⟨A i l, (hA i l).1⟩) q (fun t i => ⟨ε t i, (he t).2.2.1 i⟩) x
    (fun t => ⟨a t, (he t).2.1⟩) x0 K
    ⟨fun f g => ((hν.1 _ f.2).2 _ g.2).1, fun f g => ((hν.1 _ f.2).2 _ g.2).2, fun f => (hν.1 _ f.2).1,
      fun f => ⟨fun e => Subtype.ext (eq_zero_of_multiplicativeSpectralNorm_eq_zero hr0 hν _ f.2 e), fun e => by
        subst e; simpa using seriesNorm_C_eq_norm hio hl (hG n) hν 0⟩⟩
    (fun f g => Subtype.ext ?_) (fun f => ?_) (fun y => seriesNorm_C_eq_norm hio hl (hG n) hν y)
    (fun e => by
      have e1 : (X 0 : PS 1 CC) = 0 := congrArg Subtype.val e
      have e2 := seriesNorm_C_eq_norm hio hl (hG n) hν 0
      rw [map_zero, ← e1, hXn, norm_zero] at e2
      exact absurd e2 (by positivity))
    (fun i l => ?_) (fun t => (hY _ (he t).1).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (fun t i => Subtype.ext ?_) (fun w hw => pderiv_mem_holomorphic_plane hβ' hr0 hw)
    (fun y => C_mem_characterSumFunctions₂ (β := fun i a => β i (u a)) (additiveForm_apply_zero (β := fun i a => β i (u a)) hβ') (Set.mem_univ _) y)
    (fun ξ => Subtype.ext (pderiv_expSeries 0 fun i => β i ξ)) (fun ξ => (multiplicativeSpectralNorm_bracket hr0 hβ hν ξ).le) ?_
    (fun i l hne ξ => hsep _ (he i).1 _ (he l).1 hne ξ) (fun w hw => ?_) (fun f => ?_) (fun w hw ξ hξ => ?_)
    (fun i => by simpa using hK i) i
  · simpa using key
  · simp [Derivation.leibniz]; ring
  · exact (hn1 n hn.1 ν hν _ f.2 (pderiv_mem_holomorphic_plane hβ hr0 f.2)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν.1 _ f.2).1)
  · refine (hA i l).2.trans ?_
    show _ ≤ _ * ν (X 0)
    rw [hXn]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity))
    field_simp
  · simpa [euler_one_zero_eq_X_mul_pderiv, Matrix.mulVec, dotProduct] using (he t).2.2.2 i
  · rw [lt_div_iff₀ (by positivity)] at hj
    have : 0 < ((p : ℝ)⁻¹) ^ j := by positivity
    linarith
  · have := hn2 n hn.2.1 ν' (hν2 u) w.1 hw (pderiv_mem_holomorphic_plane hβ' hr0 hw)
    rwa [← huq _ w.2, ← huq _ (pderiv_mem_holomorphic_plane hβ hr0 w.2)] at this
  · obtain ⟨w, hw, e⟩ := bd_dec hβ hr u hβ' Ξ (fun a => by
      obtain ⟨ξ, ⟨h2, h3⟩, -⟩ := hΞ a
      obtain ⟨a', h4⟩ := (hT _).1 h3
      exact ⟨ξ, h2, a', by simp [hu, h4]⟩) f.2
    exact ⟨fun ξ => ⟨w ξ, bd_sub128 hβ hr u (hw ξ)⟩, fun ξ _ => hw ξ, Subtype.ext (by simpa using e)⟩
  · have := bd_cmp128 hio hl (hG n) hν u T (fun a => (hT _).2 ⟨a, rfl⟩) hsm Ξ hΞ χ hχ1 hχ2 (fun ξ => (w ξ).1) hw ξ hξ
    rw [le_inv_mul_iff₀ hq]
    simpa using this

end AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
