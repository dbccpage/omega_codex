import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ScaleDataExist
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Norms
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.SlowlyGrowingDepths
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.DegreeOnePrimes.ChebyshevBound

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
theorem pickK (b : Base) (K : Type) [Field K] [NumberField K] {X : ℕ → ℕ} {t : ℕ → ℝ} {Z : ℕ → Finset Nat.Primes} (C : ℝ) (T : Tendsto t b.U atTop)
    (h : ∀ᶠ j in (b.U : Filter ℕ), t j ≤ X j ∧ U.PrimesInRange (X j) (2 * X j) (Z j) ∧ X j ≤ C * Real.log (X j) * (Z j).card) :
    ∃ᶠ v in U.mo b (cF K) (fun j => 4 * X j / t j) Z, ∀ᶠ j in (b.U : Filter ℕ), (v j).p ∈ Z j ∧ (Nonempty (𝓞 K →+* ZMod (v j).p.1) → Nat.card (v j).k = (v j).p.1) := by
  refine frequently_inf_principal.2 (((cone_selection b (cF K) (fun j => max 1 (4 * X j / t j))
    (fun j => {v | v.p ∈ Z j ∧ (Nonempty (𝓞 K →+* ZMod v.p.1) → Nat.card v.k = v.p.1)}) (fun _ => le_max_left _ _) fun C' => ?_).filter_mono
    (most_anti 1 ((T.eventually_gt_atTop 0).mono fun j p => ⟨by positivity, by simp⟩))).mono fun v a => ⟨a.mono fun _ a => a.1, a⟩)
  obtain ⟨q₀, u⟩ := eventually_atTop.1 (MumfordTateTateForms.LU.unr K)
  have d : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  filter_upwards [h, T.eventually_gt_atTop 0, T.eventually_ge_atTop q₀, T.eventually_ge_atTop (4 * Module.finrank ℚ K * |C| * |C'|)] with j h p q g
  choose I h₁ h₂ h₃ h₄ using fun p : Z j => MumfordTateTateForms.LU.above K _ p.1.2
  let f : Z j → Plc K := fun p => ⟨p.1, I p, h₁ p, h₂ p, u _ ((Nat.cast_le.1 (q.trans h.1)).trans (h.2.1 _ p.2).1) p.1.2 _ (h₁ p)⟩
  refine ⟨Finset.univ.image f, fun v m => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 m; exact ⟨p.2, h₄ p⟩
  have x0 : (0 : ℝ) < X j := p.trans_le h.1
  have w : Real.log (X j) * (Z j).card ≤ Module.finrank ℚ K * ∑ v ∈ Finset.univ.image f, v.wt := by
    rw [Finset.sum_image fun _ _ _ _ e => Subtype.ext (congrArg Plc.p e), ← Fintype.card_coe, mul_comm, ← nsmul_eq_mul, Finset.mul_sum]
    refine Finset.card_nsmul_le_sum _ _ _ fun p _ => ?_
    rw [Plc.wt, mul_div_cancel₀ _ d.ne']
    exact Real.log_le_log x0 (Nat.cast_le.2 ((h.2.1 _ p.2).1.trans (h₃ p)))
  have s0 := Finset.sum_nonneg (s := Finset.univ.image f) fun v _ => v.wt_nonneg
  have w' := h.2.2.trans ((mul_assoc _ _ _).trans_le (mul_le_mul (le_abs_self C) w (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)))
  rw [max_eq_right ((one_le_div p).2 (by linarith [h.1])), ← mul_div_assoc, div_le_iff₀ p]
  linarith [mul_le_mul_of_nonneg_left g s0, mul_le_mul (le_abs_self C') w' x0.le (abs_nonneg _)]

theorem parts_lemma85 : ScaleDataExist := by
  intro k ℛ 𝒞 _ _ _ _ A 𝕂 c V _ ne D E
  have u := fun i (a : 0 < i) b => (c.sc_Q 0 (r := 0) (i := i) b (mul_pos a c.E_pos)).lt
  have p4 := (c.sc_top (i := 4) (by omega)).eventually_gt_atTop 0
  obtain ⟨s, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds (c.b.U.map fun j => Real.log (c.sc 4 j) / c.lg j) (le_principal_iff.2 (show ∀ᶠ j in c.UU, _ ∈ Set.Icc (0 : ℝ) 1 by
    filter_upwards [u 4 (by omega) (by omega), c.tendsto_logScale_atTop₃.eventually_gt_atTop 0, p4] with j u o p
    exact ⟨div_nonneg (Real.log_natCast_nonneg _) o.le, (div_le_one o).2 (Real.log_le_log (Nat.cast_pos.2 p) (Nat.cast_le.2 (by simpa using u.le)))⟩))
  replace t : Tendsto (fun j => Real.log (c.sc 4 j) / c.lg j) c.UU (𝓝 s) := t
  have p2 := (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0
  refine ⟨{ ne := ne, E3 := E, e := ⟨fun j _ => max 1 (c.sc 2 j), fun _ _ => lt_max_of_lt_left one_pos, card V * 2, ?_⟩
            e_eq := p2.mono fun j p _ => max_eq_right p, s2 := s, s2_eq := ?_, deg := D }, t, fun M h => ?_⟩
  · filter_upwards [p2, u 2 (by omega) (by omega), c.eventually_logScale_le₂, c.H₀_ge, c.τ_pos] with j p u l H o
    have o' : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 o
    rw [card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, max_eq_right p, Nat.cast_pow, Real.log_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((Real.log_le_log (Nat.cast_pos.2 p) (Nat.cast_le.2 (by simpa using u.le))).trans l).trans (by nlinarith)) (Nat.cast_nonneg _)
  · refine Tendsto.congr_dist t (squeeze_zero' (g := fun j => (c.lg j)⁻¹ + 3 * c.C * (Real.log (c.lg j) / c.lg j)) (.of_forall fun _ => dist_nonneg) ?_ (by
      simpa using (c.tendsto_logScale_atTop₃.inv_tendsto_atTop.add (((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp c.tendsto_logScale_atTop₃).const_mul (3 * c.C : ℝ)))))
    filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.τ_top.eventually_ge_atTop 2, (c.τ_sc (3 * c.C) (i := 4) (by omega)).lt] with j l p a
    have p' : (2 : ℝ) ≤ c.τ j := by exact_mod_cast p
    have o : 0 < c.lg j := by linarith [l.1]
    have a2 : (2 : ℝ) ≤ c.a₀ j := by exact_mod_cast p.trans (Nat.le_self_pow (by have := c.C_pos; omega) _)
    have a3 : (c.a₀ j : ℝ) ≤ c.sc 4 j := Nat.cast_le.2 a.le
    have n := abs_le.1 (U.abs_sub_log_div_le_one a2 a3)
    have e : Real.log (c.a₀ j) ≤ 3 * c.C * Real.log (c.lg j) := by
      rw [Rc.a₀, Nat.cast_pow, Real.log_pow]; push_cast
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) l.1) (by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at n
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos o, ← mul_div_assoc, ← one_div, ← add_div]
    have := Real.log_natCast_nonneg (c.a₀ j)
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [n.2], by linarith [n.1]⟩) o.le
  · refine ge_of_tendsto (by simpa using (t.const_mul (2 * M : ℝ)).add (c.tendsto_logScale_atTop₃.inv_tendsto_atTop.const_mul (M * Real.log 2)) :
      Tendsto (fun j => 2 * M * (Real.log (c.sc 4 j) / c.lg j) + M * Real.log 2 * (c.lg j)⁻¹) c.UU _) ?_
    filter_upwards [h, c.κ_le, c.κ_pos, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0, c.Q_top.eventually_gt_atTop 0, p4] with j h l z o q p
    have z' := pow_pos z (4 * c.E)
    have a : c.κ j ^ (4 * c.E) ≤ c.sc 4 j := (Nat.le_div_iff_mul_le z').2 (by rwa [← pow_add, ← add_mul])
    have b : c.Q₀ j < c.κ j ^ (4 * c.E) * (c.sc 4 j + 1) := Nat.lt_mul_div_succ _ z'
    have d : c.Q j ≤ (c.sc 4 j ^ 2 * 2) ^ M := h.trans (Nat.pow_le_pow_left (by nlinarith) _)
    have e := Real.log_le_log (Nat.cast_pos.2 q) (Nat.cast_le.2 d)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Real.log_mul (by positivity) (by norm_num), Nat.cast_pow, Real.log_pow] at e
    rw [← mul_div_assoc, ← div_eq_mul_inv, ← add_div, one_le_div o]
    push_cast at e
    unfold Rc.lg; linarith

end TranscendenceDegreeOne.E
