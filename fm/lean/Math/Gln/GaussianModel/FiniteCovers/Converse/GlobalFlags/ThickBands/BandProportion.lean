import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.ThickBands.Deficiency

noncomputable section
namespace FiniteCoverTheory.Converse.Thick
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Filter MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass comass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Scene L Z) {w : ℕ} {θ H h a b c ε ξ : ℝ} {X : L.Sub Unit}

def toLine (Z : Flow) : Onto Z .line where
  hom := ⟨Flow.line.realHom.comp Z.posHom, Flow.line.continuous_real.comp Z.continuous_pos⟩
  surjective z := ⟨Z.real (Flow.line.pos z), Z.pos_real _⟩
  pos_hom _ := rfl

theorem bar_comp : bar .line h a b ∘ toLine Z = bar Z h a b := rfl

theorem bar_apply (z) : bar Z h a b z = if a < Z.pos z ∧ Z.pos z < b then h else 0 := by simp [constIndicatorProfile, indicator]

theorem comass_bar (l : a ≤ b) : comass (bar Z h a b) = h * (exp b - exp a) := by
  have := integral_map (μ := volume) Z.measurable_pos.aemeasurable (f := (Ioo a b).indicator fun x => exp x * h)
    (Measurable.indicator (by fun_prop) measurableSet_Ioo).aestronglyMeasurable
  rw [Z.measurePreserving_pos.map_eq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le l,
    intervalIntegral.integral_mul_const, integral_exp, mul_comm] at this
  simp [this, comass, bar_apply, indicator, Flow.exp]

theorem slopes_bar (p : 0 ≤ h) (l : a ≤ b) (m : h * (b - a) < w) (x : Bdl X) (k : X ≤ S.c.kernel w (bar Z h a b)) : h * (exp b - exp a) * rk X ≤ ht X := by
  obtain ⟨C, -, e, -⟩ := S.curve (toLine Z) Flow.line.lie
  rw [← comass_bar (Z := .line) l]
  exact C.slopes_K (w := w) (isOpen_bar p a b) (by rwa [mass_bar l]) x (by rwa [e, bar_comp])

theorem kernel_bar (n : 0 < w) (p : 0 ≤ h) (l : a ≤ b) (k : b ≤ c) :
    S.c.kernel w (bar Z h a c) = S.c.kernel w (bar Z h a b) ⊓ S.c.kernel w (bar Z h b c) := by
  have o a b := (isOpen_bar (Z := Z) p a b).profile
  have x := (S.c.factor w).dist_K_le (o a c) ((o a b).sup (o b c))
  rw [Flow.dist₁, integral_eq_zero_of_ae ((ae_pos_ne Z b).mono fun z e => by
    simp only [Pi.sup_apply, bar_apply, Pi.zero_apply, abs_eq_zero]; grind), S.c.width_factor n, (S.c.factor w).K_sup (o ..) (o ..)] at x
  exact dist_le_zero.1 (nonpos_of_mul_nonpos_right x (mod_cast n))

theorem eventually_jets (p : 0 < h) (e : 0 < ε) (l : ε ≤ 1 / 4) : ∀ᶠ w : ℕ in atTop, ∀ ξ,
    Values.Jets (fun _ : Unit => S.c.kernel w (bar Z h ξ (ξ + ε))) (w * exp ξ) (h * ε / w) (3 * ε) := by
  obtain ⟨C, -, K, -⟩ := S.curve (toLine Z) Flow.line.lie
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop ((C.energy (bar _ h 0 ε)).toReal / (ε ^ 2 * h)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (h / ε)] with w n big big' ξ
  have w0 : (0 : ℝ) < w := mod_cast n
  have m : mass (bar .line (h / w) (ξ + log w) (ξ + log w + ε)) = h * ε / w := by rw [mass_bar (by linarith)]; ring
  have x : exp (ξ + log w) = w * exp ξ := by rw [exp_add, exp_log w0, mul_comm]
  have P : (C.rescale w n).IsLocalizedTestProfile (ξ + log w) ε fun _ : Unit => bar .line (h / w) (ξ + log w) (ξ + log w + ε) := by
    refine ⟨⟨fun _ => isOpen_bar (by positivity) .., fun _ => C.energy_band _ _ (by positivity), fun _ _ => rfl⟩, l, by simp only [Fintype.sum_unique, m]; positivity,
      fun {_ z} k => ?_, fun _ z => ?_, ?_⟩
    · rw [bar_apply] at k; split_ifs at k with c; exacts [⟨c.1.le, c.2.le⟩, k.false.elim]
    · rw [bar_apply]; split_ifs; exacts [(div_le_comm₀ e w0).1 big', e.le]
    · have := C.energy_smul (Flow.line.real (ξ + log w)) (isOpen_bar p.le 0 ε) (inv_pos.2 w0)
      rw [show (fun z => (w : ℝ)⁻¹ * bar .line h 0 ε (z * (Flow.line.real (ξ + log w))⁻¹)) = bar .line (h / w) (ξ + log w) (ξ + log w + ε) by
        ext z; simp only [bar_apply, Flow.pos_mul, Flow.pos_inv, Flow.pos_real]; grind] at this
      simp only [Fintype.sum_unique, m, Curve.rescale_energy]
      grw [this, Flow.exp_real, ENNReal.toReal_ofReal_mul _ _ (by positivity), (div_le_iff₀ (by positivity)).1 big]
      apply le_of_eq; field_simp
  have J := P.jets Nat.one_pos
  have s : swell w (bar .line (h / w) (ξ + log w) (ξ + log w + ε)) = bar .line h ξ (ξ + ε) := by
    ext z; simp only [swell_apply, bar_apply, Flow.pos_mul, Flow.pos_real]; grind
  simpa only [Fintype.sum_unique, m, x, Curve.rescale_K, s, K, bar_comp, mul_one, Nat.cast_one, one_mul, div_one] using J

variable {S} in
theorem ht_inf_bar (n : 0 < w) (p : 0 < h) (e : 0 < ε) (l : ε ≤ 1 / 4) (t : 0 ≤ θ) (s : S.IsThinBoundedSubbundle w θ H X)
    (J : ∀ ξ, Values.Jets (fun _ : Unit => S.c.kernel w (bar Z h ξ (ξ + ε))) (w * exp ξ) (h * ε / w) (3 * ε)) (ξ) (k : ℕ) :
    Bdl (X ⊓ S.c.kernel w (bar Z h ξ (ξ + k * ε))) ∧ ht (X ⊓ S.c.kernel w (bar Z h ξ (ξ + k * ε))) +
      exp ξ / 4 * lack S w (rk X + θ) X (bar Z h ξ (ξ + k * ε)) ≤ H + (rk X + θ + 6 * ε) * (h * (exp (ξ + k * ε) - exp ξ)) := by
  have w0 : (0 : ℝ) < w := mod_cast n
  have r := rk_nonneg X
  induction k with
  | zero =>
    rw [show bar Z h ξ (ξ + (0 : ℕ) * ε) = 0 by ext; simp [constIndicatorProfile]]
    simpa [lack, GaussianFoundations.Curve.kernel, exc] using ⟨s.isBundle₂, s.ht_le⟩
  | succ k ih =>
    rw [Nat.cast_succ, add_one_mul, ← add_assoc]
    have low : ξ ≤ ξ + k * ε := le_add_of_nonneg_right (by positivity)
    generalize ξ + k * ε = b at *
    have m : mass (bar Z h b (b + ε)) = h * ε := by rw [mass_bar (by linarith)]; ring
    have d := (lack_nonneg n t s _ (isOpen_bar p.le b (b + ε)).profile).trans (lack_anti (inf_le_left (b := S.c.kernel w (bar Z h ξ b))))
    have add : lack S w (rk X + θ) X (bar Z h ξ (b + ε)) =
        lack S w (rk X + θ) X (bar Z h ξ b) + lack S w (rk X + θ) (X ⊓ S.c.kernel w (bar Z h ξ b)) (bar Z h b (b + ε)) := by
      unfold lack
      rw [kernel_bar S n p.le low (by linarith), m, mass_bar low, mass_bar (by linarith), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc]; ring
    rw [add, kernel_bar S n p.le low (le_add_of_nonneg_right e.le), ← inf_assoc]
    generalize X ⊓ S.c.kernel w (bar Z h ξ b) = Y at *
    have bK := (J b).bdl ()
    refine ⟨Bdl.inf ih.1 bK, ?_⟩
    have sub := ht_sup_add_inf ih.1 bK
    have sl := (J b).slopes () (Bdl.sup ih.1 bK) le_sup_right
    have hK := (J b).ht_le
    have rK := (J b).sum_eq
    rw [Fintype.sum_unique] at hK rK
    rw [eq_div_iff w0.ne'] at rK
    rw [show (1 + 3 * ε) * (w * exp b) * (h * ε / w) = (1 + 3 * ε) * (h * ε * exp b) by field_simp] at hK
    have c : w * (1 - rk (Y ⊔ S.c.kernel w (bar Z h b (b + ε)))) = (1 - (rk X + θ)) * (h * ε) + lack S w (rk X + θ) Y (bar Z h b (b + ε)) := by
      rw [lack, m, exc]; linarith
    rw [mul_comm (w : ℝ), ← mul_assoc, mul_assoc _ (w : ℝ), c] at sl
    have x : exp ξ / 4 ≤ (1 - 3 * ε) * exp b := by grw [l, low]; linarith
    have y : ε * exp b ≤ exp (b + ε) - exp b := by grw [exp_add, ← add_one_le_exp ε]; linarith
    have z : 0 ≤ ε * (rk X + θ) * (h * ε * exp b) := by positivity
    linarith [ih.2, mul_le_mul_of_nonneg_right x d, mul_le_mul_of_nonneg_left y (show 0 ≤ (rk X + θ + 6 * ε) * h by positivity)]

structure Wide (w : ℕ) (θ h : ℝ) : Prop where
  error_pos : 0 < θ
  pos : 0 < h
  lt : h < w
  lack_le {ξ η X} : θ ≤ η → S.IsThinBoundedSubbundle w η (η * (h * exp ξ)) X → lack S w (rk X + η) X (bar Z h ξ (ξ + 1)) ≤ 20 * η * h

theorem eventually_wide (t : 0 < θ) (p : 0 < h) : ∀ᶠ w in atTop, Wide S w θ h := by
  obtain ⟨k, k0, small⟩ := exists_nat_pos_inv_lt (show 0 < min (1 / 4) (θ / 7) by positivity)
  obtain ⟨l, l'⟩ := le_min_iff.1 small.le
  have e : 0 < (k : ℝ)⁻¹ := by positivity
  have one : k * (k : ℝ)⁻¹ = 1 := by field_simp
  generalize (k : ℝ)⁻¹ = ε at *
  filter_upwards [eventually_gt_atTop 0, eventually_jets S p e l, tendsto_natCast_atTop_atTop.eventually_ge_atTop (h / ε),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop h] with w n J big lt
  have w0 : (0 : ℝ) < w := mod_cast n
  refine ⟨t, p, lt, fun {ξ η X} le s => ?_⟩
  obtain ⟨b, a⟩ := ht_inf_bar n p e l (t.le.trans le) s J ξ k
  rw [one] at a b
  have c := slopes_bar S p.le (by linarith) (by simpa) b inf_le_right
  have m : mass (bar Z h ξ (ξ + 1)) = h := by simp [mass_bar]
  have d : exc X (S.c.kernel w (bar Z h ξ (ξ + 1))) ≤ ε := le_of_mul_le_mul_left (by
    grw [FiniteCoverTheory.exc_le_jetCorank, mul_corank_kernel_eq_mass S n (isOpen_bar p.le ..).profile (by linarith), m]; exact (div_le_iff₀ e).1 big) w0
  rw [excess_eq_rank_sub_rank_inf₂] at d
  have x : 0 ≤ exp (ξ + 1) - exp ξ := by simp
  have y : exp (ξ + 1) - exp ξ ≤ 2 * exp ξ := by grw [exp_add, exp_one_lt_three]; linarith
  refine le_of_mul_le_mul_left ?_ (exp_pos ξ)
  linarith [mul_le_mul_of_nonneg_left d (mul_nonneg p.le x), mul_le_mul_of_nonneg_left (show 7 * ε ≤ η by linarith) (mul_nonneg p.le x),
    mul_le_mul_of_nonneg_left y (mul_nonneg p.le (t.le.trans le))]

end FiniteCoverTheory.Converse.Thick
