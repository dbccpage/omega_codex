import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.SeriesAverages
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {N n : ℕ} {KD Y L Bd : ℝ} {F : W.Pt i → ℂ}
variable (E : Env W c i e₂ N KD)
include E

theorem sum_apply_len {ν : (B.P →₀ ℕ) → ℂ} (f : (B.P →₀ ℕ) → W.Pt i → ℂ) (L : ℝ)
    (hL : ∀ μ : B.P →₀ ℕ, L < len μ → ν μ = 0) (z : W.Pt i) :
    (∑ᶠ μ, ν μ • f μ) z = ∑ᶠ μ, ν μ * f μ z := by
  have hf := ((E.hM _ E.hB).2.1 L).2
  rw [finsum_eq_sum_of_support_subset (fun μ => ν μ • f μ) (s := hf.toFinset) (fun μ hμ => by
      rw [Set.Finite.coe_toFinset]
      by_contra h
      exact hμ (by simp [hL μ (not_le.1 h)])),
    finsum_eq_sum_of_support_subset (fun μ => ν μ * f μ z) (s := hf.toFinset) (fun μ hμ => by
      rw [Set.Finite.coe_toFinset]
      by_contra h
      exact hμ (by simp [hL μ (not_le.1 h)]))]
  simp [Finset.sum_apply]

theorem Env.unif {Y : ℝ} : ∃ K : ℝ, ∀ (a : B.P → ℂ) (k : ℕ), k ≤ N → IsShiftedTame W c i k a → Sup Y a →
    ∀ p, ‖a p‖ ≤ K := by
  obtain ⟨b, hb⟩ := E.bd
  refine ⟨∑ p ∈ below E.hM E.hB Y, |b p|, fun a k hk ha hs p => ?_⟩
  by_cases hp : p ∈ below E.hM E.hB Y
  · exact ((hb a (tame_of_isShiftedTame E.hM E.hW (isShiftedTame_mono ha hk) E.hι) p).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun q => |b q|) (fun q _ => abs_nonneg _) hp)
  · rw [hs p (not_below E.hM E.hB hp), norm_zero]
    exact Finset.sum_nonneg fun q _ => abs_nonneg _

theorem sup_finite {a : B.P → ℂ} (h : Sup Y a) : (Function.support a).Finite :=
  (finite_setOf_nm_le E.hM E.hB Y).subset fun p hp => by
    by_contra hh
    exact hp (h p (not_le.1 hh))

theorem v0_series {a : B.P → ℂ} (h : Sup Y a) (z : W.Pt i) :
    HasSum (fun μ : B.P →₀ ℕ => mono a μ * MvPowerSeries.coeff μ (V0 W c i e₂) z)
      (GaussianExponential (lz W c i e₂ z) a) ∧
    Summable fun μ : B.P →₀ ℕ => ‖mono a μ * MvPowerSeries.coeff μ (V0 W c i e₂) z‖ := by
  have H := E.h31 _ E.hB (lz W c i e₂ z) a (sup_finite E h)
  simp only [ArtinGalois.LabelledConfigurationBounds.V0, quadraticExpSeries_eval]
  exact H

theorem intV_eq_integral_gaussianExponential {U : Type} [MeasurableSpace U] {m : Measure U} {G : U → ℂ} {a : U → B.P → ℂ}
    (hG : Integrable G m) (ha : ∀ p, Measurable fun u => a u p) (hn : n ≤ N)
    (ht : ∀ u, IsShiftedTame W c i n (a u)) (hs : ∀ u, Sup Y (a u))
    (hL : ∀ μ : B.P →₀ ℕ, L < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) (z : W.Pt i) :
    coefficientwiseIntegralV W c i e₂ m G a z = ∫ u, G u * GaussianExponential (lz W c i e₂ z) (a u) ∂m := by
  obtain ⟨K, hK⟩ := E.unif (Y := Y)
  rw [coefficientwiseIntegralV, sum_apply_len E _ L hL,
    eval_series E.hM E.hB hG ha hs (fun u => hK _ n hn (ht u) (hs u))
      (fun μ => MvPowerSeries.coeff μ (V0 W c i e₂) z) ?_ hL]
  · exact integral_congr_ae (ae_of_all _ fun u => by simp only [(v0_series E (hs u) z).1.tsum_eq])
  · intro b hb
    have H := E.h31 _ E.hB (lz W c i e₂ z) b hb
    simp only [ArtinGalois.LabelledConfigurationBounds.V0, quadraticExpSeries_eval]
    exact H.2

theorem part_data {U : Type} [MeasurableSpace U] {m : Measure U} {G : U → ℂ} {a : U → B.P → ℂ}
    (ha : ∀ p, Measurable fun u => a u p)
    (hL : ∀ μ : B.P →₀ ℕ, L < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) (hY : L ≤ Y) :
    (∀ p, Measurable fun u => part 0 Y (a u) p) ∧
    (∀ μ : B.P →₀ ℕ, ∫ u, G u * mono (part 0 Y (a u)) μ ∂m = ∫ u, G u * mono (a u) μ ∂m) := by
  refine ⟨fun p => ?_, fun μ => ?_⟩
  · simp only [part]
    split_ifs
    · exact ha p
    · exact measurable_const
  · rcases le_or_gt (len μ : ℝ) Y with h | h
    · simp only [fun u => mono_part_of_le E.hM E.hB (a u) h]
    · rw [hL μ (hY.trans_lt h)]
      simp only [fun u => mono_part E.hM E.hB Y (a u) μ]
      split_ifs
      · exact hL μ (hY.trans_lt h)
      · simp

theorem rep_intV {U : Type} [MeasurableSpace U] {m : Measure U} [SFinite m] {G : U → ℂ}
    {a : U → B.P → ℂ} (hG : Integrable G m) (ha : ∀ p, Measurable fun u => a u p) (hn : n ≤ N)
    (ht : ∀ u, IsShiftedTame W c i n (a u))
    (hL : ∀ μ : B.P →₀ ℕ, L < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) (hY : L ≤ Y) :
    Rep W c i e₂ n Y L (∫ u, ‖G u‖ ∂m) (coefficientwiseIntegralV W c i e₂ m G a) := by
  obtain ⟨hm, he⟩ := part_data E ha hL hY
  have ht' := fun u => isShiftedTame_part E.hM E.hW (ht u) Y
  have hs : ∀ u, Sup Y (part 0 Y (a u)) := fun u => sup_part Y _
  have hL' : ∀ μ : B.P →₀ ℕ, L < len μ → ∫ u, G u * mono (part 0 Y (a u)) μ ∂m = 0 := fun μ hμ => by
    rw [he μ, hL μ hμ]
  refine ⟨U, _, m, G, fun u => part 0 Y (a u), inferInstance, hG, hm, ht', hs, hL', le_rfl, fun z => ?_⟩
  rw [← intV_eq_integral_gaussianExponential E hG hm hn ht' hs hL' z]
  simp only [coefficientwiseIntegralV, he]

theorem rep_inv {U : Type} [MeasurableSpace U] {m : Measure U} [SFinite m] {G : U → ℂ}
    {a : U → B.P → ℂ} (hG : Integrable G m) (ha : ∀ p, Measurable fun u => a u p) (hn : n ≤ N)
    (ht : ∀ u, IsShiftedTame W c i n (a u))
    (hL : ∀ μ : B.P →₀ ℕ, L < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) (hY : L ≤ Y) (hL1 : 1 ≤ L) :
    Rep W c i e₂ n Y L (KD * ∫ u, ‖G u‖ ∂m) fun z => ∑ᶠ μ : B.P →₀ ℕ,
      (∫ u, G u * mono (a u) μ ∂m) * MvPowerSeries.coeff μ (ArtinGalois.A9.V0i W c i e₂) z := by
  obtain ⟨hm, he⟩ := part_data E ha hL hY
  have hM := E.hM
  have hB := E.hB
  set b := fun u => part 0 Y (a u) with hb
  have ht' : ∀ u, IsShiftedTame W c i n (b u) := fun u => isShiftedTame_part hM E.hW (ht u) Y
  have hs : ∀ u, Sup Y (b u) := fun u => sup_part Y _
  have hLb : ∀ μ : B.P →₀ ℕ, L < len μ → ∫ u, G u * mono (b u) μ ∂m = 0 := fun μ hμ => by
    rw [he μ, hL μ hμ]
  obtain ⟨K, hK0⟩ := E.unif (Y := Y)
  have hK : ∀ u p, ‖b u p‖ ≤ K := fun u => hK0 _ n hn (ht' u) (hs u)
  have hpm : Measurable fun u => exp (pr (b u) (b u)) := by
    simp only [fun u => dataPairing_eq_sum hM hB (hs u) (b u)]
    exact Complex.continuous_exp.measurable.comp
      (Finset.measurable_sum _ fun p _ => (hm p).mul (hm _))
  have hpb : ∀ u, ‖exp (pr (b u) (b u))‖ ≤ KD := fun u => E.norm_exp_dataPairing_le_of_tame (ht' u) hn (ht' u) hn
  have hG' := hG.mul_bdd hpm.aestronglyMeasurable (ae_of_all _ hpb)
  refine ⟨U, _, m, fun u => G u * exp (pr (b u) (b u)), fun u => -b u, inferInstance, hG',
    fun p => (hm p).neg, fun u => isShiftedTame_neg (ht' u), fun u p hp => by simp [hs u p hp],
    fun μ hμ => ?_, ?_, fun z => ?_⟩
  · let Gen : ℝ → Set (U → ℂ) := fun x => {f | ∃ κ : B.P →₀ ℕ,
      x ≤ Real.log (len κ) ∧ f = fun u => mono (b u) κ}
    have hg : Grd Gen := by
      refine ⟨⟨0, by simp [len], by funext u; simp [mono]⟩, ?_⟩
      rintro x y _ _ ⟨κ, hx, rfl⟩ ⟨κ', hy, rfl⟩
      refine ⟨κ + κ', ?_, funext fun u => by simp only [Pi.mul_apply, mono_add hM hB]⟩
      rw [len_add hM hB, Nat.cast_mul, Real.log_mul (ne_of_gt (one_pos.trans_le (one_le_len hM hB _)))
        (ne_of_gt (one_pos.trans_le (one_le_len hM hB _)))]
      linarith
    have sb : ∀ p, (fun u => b u p) ∈ Spn Gen (Real.log (nm p)) := fun p =>
      Submodule.subset_span ⟨Finsupp.single p 1, by simp [len], funext fun u => by simp [mono]⟩
    have hf := hg.mono_mem hM hB (fun u => -b u) (fun p => Real.log (nm p))
      (fun p => Submodule.neg_mem _ (sb p)) μ
    rw [log_len hM hB] at hf
    have hl : ∀ p, (fun u => b u p * b u (bar p)) ∈ Spn Gen 0 := fun p => by
      refine Submodule.subset_span ⟨Finsupp.single p 1 + Finsupp.single (bar p) 1,
        Real.log_nonneg (one_le_len hM hB _), funext fun u => ?_⟩
      rw [mono_add hM hB]
      simp [mono]
    set bb : B.P → ℝ := fun p => if (nm p : ℝ) ≤ Y then K * K else 0 with hbb
    have key := hg.vanish hM hB hG (Λ := Real.log L) (x := Real.log (len μ))
      (Real.log_lt_log (by positivity) hμ) ?_ hf (measurable_mono (fun p => (hm p).neg) μ)
      (C := ‖mono (fun _ : B.P => (K : ℂ)) μ‖)
      (fun u => norm_mono_le (b := fun _ => K) (fun p => by simpa using hK u p) μ)
      (fun u p => b u p * b u (bar p)) (fun p => (hm p).mul (hm _)) hl bb
      (fun u p => by
        simp only [hbb]
        split_ifs with h
        · rw [norm_mul]
          exact mul_le_mul (hK u p) (hK u _) (norm_nonneg _) ((norm_nonneg _).trans (hK u p))
        · simp [hs u p (not_le.1 h)])
      (summable_of_hasFiniteSupport ((finite_setOf_nm_le hM hB Y).subset fun p hp => by
        by_contra h
        exact hp (by simp [hbb, show ¬ (nm p : ℝ) ≤ Y from h])))
    · rw [← key]
      exact integral_congr_ae (ae_of_all _ fun u => by simp only [pr]; ring)
    · rintro y hy _ ⟨κ, hκ, rfl⟩
      refine ⟨hG.mul_bdd (measurable_mono hm κ).aestronglyMeasurable
        (ae_of_all _ fun u => norm_mono_le (b := fun _ => K) (hK u) κ), hLb κ ?_⟩
      by_contra h
      linarith [Real.log_le_log (one_pos.trans_le (one_le_len hM hB κ)) (not_lt.1 h)]
  · rw [← integral_const_mul]
    refine integral_mono hG'.norm (hG.norm.const_mul KD) fun u => ?_
    rw [norm_mul, mul_comm KD]
    exact mul_le_mul_of_nonneg_left (hpb u) (norm_nonneg _)
  · dsimp only
    simp only [← he]
    rw [eval_series hM hB hG hm hs hK (fun μ => MvPowerSeries.coeff μ (ArtinGalois.A9.V0i W c i e₂) z)
      (fun d hd => (inv_eval hM E.h31 hB (fun p z => W.x i p z.2 - β W c i e₂ p z) z d hd).2) hLb]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have := (inv_eval hM E.h31 hB (fun p z => W.x i p z.2 - β W c i e₂ p z) z (b u)
      (sup_finite E (hs u))).1.tsum_eq
    simp only [ArtinGalois.A9.V0i]
    rw [this, exp_neg_tsum_add_half_pairing (fun p => W.x i p z.2 - β W c i e₂ p z) (b u), ← mul_assoc]
    rfl

theorem rep_mean {K : ℝ} (hK : 0 ≤ K) (h72 : ∀ (U : Type) [MeasurableSpace U] (m : Measure U) (G : U → ℂ)
      (a : U → B.P → ℂ), Integrable G m → (∀ p, Measurable fun u => a u p) →
      (∀ u, ArtinGalois.A6.Tame W c i N (a u)) →
      (∀ μ, W.X i ^ (c.A - 1) < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) →
      ‖W.E i (coefficientwiseIntegralV W c i e₂ m G a)‖ ≤ K * ∫ u, ‖G u‖ ∂m)
    (h : Rep W c i e₂ n Y L Bd F) (hn : n ≤ N) (hL : L ≤ W.X i ^ (c.A - 1)) :
    ‖W.E i F‖ ≤ K * Bd := by
  obtain ⟨U, _, m, G, a, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : F = coefficientwiseIntegralV W c i e₂ m G a := funext fun z => by
    rw [intV_eq_integral_gaussianExponential E h1 h2 hn h3 h4 h5 z, h7 z]
  rw [e]
  exact (h72 U m G a h1 h2 (fun u => tame_of_isShiftedTame E.hM E.hW (isShiftedTame_mono (h3 u) hn) E.hι)
    (fun μ hμ => h5 μ (hL.trans_lt hμ))).trans (mul_le_mul_of_nonneg_left h6 hK)

theorem rep_moment {K : ℝ} (hK : 0 ≤ K) (h72 : ∀ (U : Type) [MeasurableSpace U] (m : Measure U) (G : U → ℂ)
      (a : U → B.P → ℂ), Integrable G m → (∀ p, Measurable fun u => a u p) →
      (∀ u, ArtinGalois.A6.Tame W c i N (a u)) →
      (∀ μ, W.X i ^ (c.A - 1) < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) →
      ‖W.E i (coefficientwiseIntegralV W c i e₂ m G a)‖ ≤ K * ∫ u, ‖G u‖ ∂m)
    (h : Rep W c i e₂ n Y L Bd F) (hL : 1 ≤ L) (k : ℕ) (hk : k * n + k * n ≤ N)
    (hX : L ^ k * L ^ k ≤ W.X i ^ (c.A - 1)) :
    ArtinGalois.A9.MassWeightedMean W i (fun z => ‖F z‖ ^ (2 * k)) ≤ K * (KD * ((KD * Bd) ^ (2 * k))) := by
  have := rep_mean E hK h72 (rep_sq E h hL k hk) hk hX
  refine le_trans ?_ (this.trans_eq (by rw [two_mul k, pow_add, mul_assoc KD]))
  have e : W.E i (fun z => ((‖F z‖ ^ (2 * k) : ℝ) : ℂ)) = ((ArtinGalois.A9.MassWeightedMean W i fun z => ‖F z‖ ^ (2 * k) : ℝ) : ℂ) := by
    simp [TowerWithFamilies.E, ArtinGalois.A9.MassWeightedMean]
  rw [e, Complex.norm_real]
  exact le_abs_self _

end ArtinGaloisProofs.CutoffMomentBound
