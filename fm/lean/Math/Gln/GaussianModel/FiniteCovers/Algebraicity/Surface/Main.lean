import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.CoverSquare
import Gln.GaussianModel.FiniteCovers.AmbientClosure
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.LawInCovers

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Surf
open GaussianFoundations GaussianFoundations.Motives MeasureTheory Set Filter Topology Real

variable {Z Z' : Flow} {L : Lin} [World L] [Sheaves L] [Places L] (S : Stage L Z) (q : Onto Z Z')

theorem isShortUnimodal_indicator {ξ ι : ℝ} (l : ι ≤ 1 / 2) : SlidingFunctions.IsShortUnimodal ((Ioo ξ (ξ + ι)).indicator fun _ => 1) := by
  have mem x : (Ioo ξ (ξ + ι)).indicator (fun _ => (1 : ℝ)) x ∈ Icc 0 1 := by unfold indicator; split <;> simp
  refine ⟨mem, isOpen_Ioo.lowerSemicontinuous_indicator zero_le_one, fun r => OrdConnected.convex ⟨fun x i y j z m => ⟨trivial, ?_⟩⟩,
    ξ, support_indicator_subset.trans (Ioo_subset_Ioo_right (by linarith))⟩
  obtain n | p := le_or_gt r 0
  · exact n.trans (mem z).1
  rw [indicator_of_mem (ordConnected_Ioo.out (mem_of_indicator_ne_zero (p.trans_le i.2).ne') (mem_of_indicator_ne_zero (p.trans_le j.2).ne') m)]
  exact i.2.trans (mem x).2

instance [Finite Z'.ker] (lie) : Gentle ((S.ground.old S.E).curve q lie) := by
  have curves := S.ground.curves S.E
  obtain ⟨χ, tint, -, values⟩ := curves.exists_auxiliaryFunction q lie (isClopen_colour {1}).1 (isClopen_colour {1}).2 subset_rfl
  obtain ⟨c, k⟩ := curves.energy_le q lie tint
  have n : (0 : ℝ) < Nat.card Z'.ker := Nat.cast_pos.2 Nat.card_pos
  refine ⟨|c| * (2 * |genus (⊥ : IntermediateField ℚ Qbar)| + 1) * exp 1 * Nat.card Z'.ker, fun σ ξ h h0 ι ⟨i0, i1⟩ => ?_⟩
  have : Subsingleton (GalQ ⧸ (⊥ : IntermediateField ℚ Qbar).fixingSubgroup) := QuotientGroup.subsingleton_iff.2 IntermediateField.fixingSubgroup_bot
  have e := (ENNReal.le_tsum ((1 : GalQ) : GalQ ⧸ _)).trans (@k ⊥ _ isGalois_bot _ (isShortUnimodal_indicator (ξ := ξ) i1))
  rw [Trace.part, show (fun z => ((S.ground.old S.E).galois z : GalQ ⧸ (⊥ : IntermediateField ℚ Qbar).fixingSubgroup)) ⁻¹' {↑(1 : GalQ)} = univ from
    eq_univ_of_forall fun _ => Subsingleton.elim _ _, indicator_univ, integral_indicator_const _ measurableSet_Ioo, volume_real_Ioo_of_le (by linarith),
    add_sub_cancel_left, smul_eq_mul, mul_one,
    show (fun z => χ (q z) * (Ioo ξ (ξ + ι)).indicator (fun _ => 1) (Z.pos z)) = bar 1 ξ (ξ + ι) {1} ∘ q from funext fun z => by
      have v := values (q z)
      simp only [mem_preimage, show colour (Z'.phase (q z)) = colour (q z) from colour_coe (colour (q z))] at v
      by_cases m : colour (q z) ∈ ({1} : Set Z'.ker)
      · simp only [v.1 m, Function.comp, bar_apply, m, q.pos_hom]; simp [indicator]
      · simp only [v.2 m, Function.comp, bar_apply, m]; simp,
    ← (S.ground.old S.E).energy_curve q lie (isOpen_bar zero_le_one)] at e
  generalize genus (⊥ : IntermediateField ℚ Qbar) = g at e ⊢
  generalize (S.ground.old S.E).curve q lie = C at e ⊢
  have l0 : 0 ≤ log ι⁻¹ := log_nonneg ((one_le_inv₀ i0).2 (by linarith))
  have lg : |g + log ι⁻¹| ≤ (2 * |g| + 1) * log (2 / ι) := (abs_add_le ..).trans <| by
    rw [abs_of_nonneg l0, div_eq_mul_inv, log_mul two_ne_zero (by positivity)]; nlinarith [log_two_gt_d9, abs_nonneg g]
  have int : |∫ x, exp x * (Ioo ξ (ξ + ι)).indicator (fun _ => 1) x| ≤ exp 1 * exp ξ * ι := by
    simp only [← indicator_mul_right _ exp, mul_one, integral_indicator measurableSet_Ioo]
    simpa [i0.le] using norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo ξ (ξ + ι)) (f := exp) (C := exp 1 * exp ξ) (by simp)
      fun x m => by rw [← exp_add]; simp; linarith [m.2]
  have l1 := (abs_nonneg _).trans lg
  replace e := ENNReal.toReal_le_of_le_ofReal (b := |c| * ((2 * |g| + 1) * log (2 / ι)) * (exp 1 * exp ξ * ι)) (by positivity)
    (e.trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by rw [abs_mul, abs_mul]; gcongr))))
  have s : bar h ξ (ξ + ι) {σ} = h • Z'.shift σ (bar 1 ξ (ξ + ι) {1}) := by simp [shift_bar, smul_bar, Z'.mem_ker.1 σ.2]
  rw [mass_strip h0.le (by linarith), s, C.energy_const_smul ((isOpen_bar zero_le_one).shift _) h0, C.energy_shift (isOpen_bar zero_le_one),
    Flow.exp, Z'.mem_ker.1 σ.2, exp_zero, ENNReal.ofReal_one, one_mul, ENNReal.toReal_ofReal_mul _ _ (sq_nonneg h), add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left e (sq_nonneg h)).trans_eq (by field_simp)

theorem lie_of_finite [Finite Z'.ker] : Z'.Lie := by
  refine ⟨Z'.pos ⁻¹' Iio 1 ∩ colour ⁻¹' {1}, ((isOpen_Iio.preimage Z'.continuous_pos).inter (isClopen_colour _).2).mem_nhds (by simp),
    fun H s => (Subgroup.eq_bot_iff_forall _).2 fun z m => ?_⟩
  have le {z} (m : z ∈ H) : Z'.pos z ≤ 0 := not_lt.1 fun p => by
    obtain ⟨n, l⟩ := Archimedean.arch 1 p
    exact lt_irrefl _ (lt_of_lt_of_le (show Z'.pos (z ^ n) < 1 from (s (H.pow_mem m n)).1) (by simpa using l))
  rw [← Z'.real_mul_phase z, le_antisymm (le m) (by simpa using le (H.inv_mem m)), show Z'.phase z = 1 from congrArg Subtype.val (s m).2]; simp

theorem _root_.FiniteCoverTheory.Stage.exists_square [Fintype Z'.ker] :
    ∃ K : Av.Cells S.Θ.primes Z'.ker, (∀ᶠ p : Nat.Primes in cofinite, colour (q (S.T.cls p)) = 1 → K.Split p) ∧ Nonempty (Av.Square K) := by
  have := S.ground.large; have := S.saturated
  obtain ⟨N, b, -⟩ := S.ground.belongsTo S.E q lie_of_finite
  refine (Surf.exists_square b S.spread).imp fun K h => ⟨?_, h.2⟩
  filter_upwards [((S.ground.old S.E).curve q lie_of_finite).eventually_good] with p good one
  refine h.1 ▸ ⟨p.2, good, (SlidingFunctions.Curves.ae_isConj S.T q (((S.ground.old S.E).good_iff q _ p).1 good)).mono fun v c => ?_⟩
  rw [Tower.frob_curve]
  have := colour.map_isConj c
  rw [one, isConj_one_right] at this
  exact congrArg Subtype.val this

end FiniteCoverTheory.DivisibilityMarkings.Surf
