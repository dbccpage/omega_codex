import Gln.GaussianModel.FiniteCovers.GenericPrime.CellTests.DigitRemoval
import Gln.GaussianModel.FiniteCovers.GenericPrime.CellTests.StrengthContinuity
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Cells.ShortCells

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Isolation Probes Set Real Filter Topology MeasureTheory
open Integers (placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z}

namespace IsMark
variable {c : Comb} {m : Mark P} {R R' ε ε' : ℝ} (h : IsMark c R ε m)
include h

theorem mono (r : R ≤ R') (e : ε ≤ ε') : IsMark c R' ε' m :=
  { h with cheap := fun i => (h.cheap i).imp fun _ k => ⟨k.1.trans e, fun t => (k.2 t).imp_right (·.trans r)⟩ }

theorem step (i s) : NearBoundedHeightSubbundle R (4 * ε / toleranceBound c.b) (cellwise (P.K c.w) (c.tooth i) (m.y · (threshold c.b s))) := by
  obtain ⟨y, d, H⟩ := h.cheap i
  have δ := tolerance_pos₂ (b := c.b) (by exact_mod_cast c.b_pos)
  have F := c.fibred_tooth P i (w := c.w) (by simp)
  have I := integrates_dist (cellFlag (P.K c.w) (c.tooth i) m.y) y
  obtain ⟨t, mem, l⟩ := exists_le_setAverage (s := Icc (threshold c.b s) (threshold c.b s + toleranceBound c.b / 4)) (by simpa) (by simp) I.integrable.integrableOn
  have e (z) : m.y z (threshold c.b s) = m.y z t := (h.bar z ▸ bar_lawSupportedIn_grid c.b (m.y z)).step_eq <| forall_mem_image.2 fun k _ =>
    ⟨fun a => mem.2.trans (by
      unfold threshold at a ⊢
      have : ((s : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast show ((s : ℕ) : ℝ) < k by nlinarith
      nlinarith), mem.1.trans⟩
  refine ⟨(y t).1, (H t).1, (H t).2, ?_⟩
  simp only [e]
  rw [← F.val_cellFlag m.cellIn, ← Jets.corank_mul_dist]
  refine (mul_le_of_le_one_left dist_nonneg (by simp [cork])).trans (l.trans ?_)
  rw [setAverage_eq, volume_real_Icc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul, inv_div, div_mul_eq_mul_div]
  gcongr
  exact (setIntegral_le_integral I.integrable (.of_forall fun _ => dist_nonneg)).trans (I.eq.trans_le d)

theorem lean {k : Fin c.J → Mark P} {i} (e : k i = c.free) (t) :
    |c.lean c.w (c.marking k t) i m - pair ((c.marking k t).on c.w (c.tooth i)) (cellFlag _ _ m.y)| ≤ 2 * c.b * toleranceBound c.b := by
  have F := c.fibred_tooth P i (w := c.w) (by simp)
  have p := c.mass_tooth_pos (Z := Z) i
  have q : cellFlag (P.K c.w) (c.tooth i) (fun z => Isolation.bar c.b (m.y z)) = Isolation.bar c.b (cellFlag _ _ m.y) := F.cellFlag_comp m.cellIn _
  have a := ((c.marking k t).on_lawSupportedIn_Icc c.w (c.tooth i)).mean_mem
  rw [(c.free_tooth e le_rfl).mean_on p, F.rk_jets_top p, Comb.marking_ψ, c.mass_profile] at a
  have l (z) (a : c.tooth i z ≠ 0) := abs_le.1 (h.mean (Comb.profile_ne (Comb.mem_of_tooth a)))
  simp only [Comb.lean, ← q, h.bar, sub_sub_cancel_left, abs_neg, abs_mul, F.mean_cellFlag m.cellIn]
  exact mul_le_mul (abs_le.2 ⟨by linarith [a.1], by linarith [a.2, c.b_pos]⟩)
    (abs_le.2 ⟨le_meanOver F.profile p (m.stepwise.comp _) (.of_forall fun z a => (l z a).1),
      meanOver_le F.profile p (m.stepwise.comp _) (.of_forall fun z a => (l z a).2)⟩) (abs_nonneg _) (by positivity)

end IsMark

variable (P) in
theorem strength_le_add_of_isTest [Linear Z] (d : HasNoDiffusionPart P.energy P.ι) (rate : HasRate P.D P.θ) {η : ℝ} (e : 0 < η) :
    ∀ᶠ b in atTop, ∀ c : Comb, c.b = b → ∃ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∃ ε' > 0, ∀ R, ∀ ρ > 0, ∀ᶠ p in cofinite,
      ∀ (T : Finset Nat.Primes) (A : Set Z) (x y : ℝ) (m m' : Mark P), ∑ q ∈ T, log q / q ≤ ε →
        ρ ≤ (placesOver P.D p).real {v | P.θ (p, v) ∈ A} → y ≤ 1 → IsMark c R ε' m → IsMark c R ε' m' →
          (∀ i, ∃ τ, IsTest c i p T A h (b * toleranceBound b) ε x y m m' τ) → c.strength m ≤ c.strength m' + η := by
  obtain ⟨C₁, passes⟩ := passes_test rate
  obtain ⟨C₂, own⟩ := pair_onFibre_le_pair_marking_add P
  obtain ⟨C₃, probe⟩ := (Cheapness.eventually_strip_isTestProfile_of_energy d).exists
  filter_upwards [eventually_ge_atTop 4, (((tendsto_mul_tolerance (i := 2) (by simp)).const_mul (30 * C₁ + 16 : ℝ)).add
    (tendsto_const_div_atTop_nhds_zero_nat (2 * C₂ + 6 : ℝ))).eventually_le_const (show _ < η by simpa)]
  rintro _ four total c rfl
  have b := c.b_pos
  have b4 : (4 : ℝ) ≤ c.b := mod_cast four
  have δ := tolerance_pos₂ (b := c.b) (by omega)
  have δ1 : c.b * toleranceBound c.b ≤ 1 := by simpa using c.pow_mul_tol_le (i := 1) (j := 0) (by simp)
  have ℓ := c.ℓ_pos
  have inv {x : ℝ} (p : 0 < x) : ∀ᶠ Q : ℝ in atTop, Q⁻¹ ≤ x := tendsto_inv_atTop_zero.eventually_le_const p
  have small {x : ℝ} (p : 0 < x) : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ x := nhdsWithin_le_nhds (eventually_le_nhds p)
  obtain ⟨H, B⟩ : ∃ H, c.Bounded H := Eventually.exists (f := atTop) <| by
    filter_upwards [eventually_ge_atTop (2 * c.b + 2 : ℝ), eventually_ge_atTop (c.J : ℝ), inv ℓ,
      eventually_all.2 fun i => (inv (c.h_pos i)).and (eventually_ge_atTop (c.h i)),
      eventually_all.2 fun i => eventually_ge_atTop (exp |c.ξ i|)] with Q using .mk
  have H0 := B.pos
  obtain ⟨ε, ε0, light, fine⟩ := (eventually_mem_nhdsWithin.and ((small (show 0 < (c.b : ℝ)⁻¹ / H by positivity)).and
    (eventually_all.2 fun i => small (mul_pos δ (Strength.mass_pos (c := c) i))))).exists
  refine ⟨ε, ε0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, small one_pos, small (inv_pos.2 (pow_pos H0 C₃)), small (div_pos δ H0),
    eventually_all.2 fun i => small (mul_pos (pow_pos δ 2) (c.h_pos i))] with h (h0 : 0 < h) h1 h2 h3 h4
  obtain ⟨Q, HQ, q1, q2⟩ := ((eventually_ge_atTop H).and ((inv h0).and (inv (mul_pos h0 ℓ)))).exists
  have Q0 := H0.trans_le HQ
  have B' := B.mono HQ
  refine ⟨min (Q⁻¹ ^ 10) (Q⁻¹ ^ 10 * toleranceBound c.b / (4 * H)), by positivity, fun R ρ ρ0 => ?_⟩
  have R1 : max R 1 ≤ H * max R 1 := le_mul_of_one_le_left (by positivity) (by linarith [B.large])
  have far : Tendsto (fun p : Nat.Primes => log p) cofinite atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite))
  filter_upwards [P.eventually_good, (far.atTop_mul_const ρ0).eventually_gt_atTop (6 * (H * max R 1 * Q ^ C₂)),
    eventually_all.2 fun i => (tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ (c.ξ i) far)).eventually_ge_atTop (H * max R 1 * Q ^ C₁)]
    with p good large high T A x y m m' few likely y1 M M' tests
  have key := c.strength_sub_le 1 m m' le_rfl (κ := (15 * C₁ + 4) * (c.b ^ 2 * toleranceBound c.b) + (C₂ + 3) / c.b) fun i t => by
    obtain ⟨τ, I⟩ := tests i
    have free := c.interpolatedMark_self (i := i) 1 m m'
    have two (j) : c.interpolatedMark 1 m m' i j ≠ c.free → c.interpolatedMark 1 m m' i j ∈ ({m, m'} : Set _) := by unfold Comb.interpolatedMark; split_ifs <;> simp
    generalize c.interpolatedMark 1 m m' i = k at *
    have S : c.IsBoundedMarkedComb k t Q (H * max R 1) h (c.ξ i + log p) := by
      refine ⟨B', ⟨.univ, by simp, le_trans (by gcongr; simpa using B.J) ((le_div_iff₀ H0).1 h3)⟩, ⟨h0, h1⟩, q2,
        probe _ (by linarith [B.large]) (tolerance_le_half c.two_le) ⟨B.ℓ, c.ℓ_le⟩ ⟨h0, h2⟩, (le_max_right ..).trans R1, ?_⟩
      rw [Comb.poly_eq le_rfl]
      refine (NearBoundedHeightSubbundle.finsetInf (R := max R 1) (ε := Q⁻¹ ^ 10 / H) fun j _ => ?_).mono (by gcongr; simpa using B.J)
        (le_trans (by gcongr; simpa using B.J) (mul_div_cancel₀ _ H0.ne').le)
      by_cases e : k j = c.free
      · simp only [e, Comb.free_apply, (c.fibred_tooth P j (w := c.w) (by simp)).cellwise_const, top_sup_eq]
        exact .of_isBundle_of_height_le (Class.top _) (Degrees.ht_top.trans_le (by positivity)) (by positivity)
      have : IsMark c R (Q⁻¹ ^ 10 * toleranceBound c.b / (4 * H)) (k j) := by
        obtain e | (e : _ = _) := two j e <;> rw [e]
        exacts [M.mono le_rfl (min_le_right ..), M'.mono le_rfl (min_le_right ..)]
      exact (this.step j _).mono (le_max_left ..) (le_of_eq (by field_simp))
    have a := passes I S (high i) two ⟨by positivity, δ1⟩ y1 ((fine i).trans (mul_le_of_le_one_right δ.le (c.mass_le_one i))) (fun j => (B.h j).2) ⟨H0.le, HQ⟩
    have a' := own I S ⟨⟨by push_cast; linarith [c.mass_le_one i], by simpa using B'.b⟩, by nlinarith, ⟨B'.ℓ, c.ℓ_le⟩, ⟨q1, h4 i⟩, (B'.h i).2, B'.ξ i⟩ free
      (M.mono ((le_max_left ..).trans R1) (min_le_left ..)) (M'.mono ((le_max_left ..).trans R1) (min_le_left ..)) good
      (large.trans_le (mul_le_mul_of_nonneg_left likely (log_natCast_nonneg _))) (fine i)
    have w := mul_le_mul_of_nonneg_left c.w_le (show 0 ≤ C₁ * (5 * c.b * toleranceBound c.b) by positivity)
    linear_combination a + a' + le_of_abs_le (M.lean free t) + neg_le_of_abs_le (M'.lean free t) + w + 3 * (le_div_iff₀ H0).1 (few.trans light) +
      4 * le_mul_of_one_le_left (mul_pos b δ).le (by linarith : (1 : ℝ) ≤ c.b)
  linear_combination key + total

end FiniteCoverTheory.Generic
