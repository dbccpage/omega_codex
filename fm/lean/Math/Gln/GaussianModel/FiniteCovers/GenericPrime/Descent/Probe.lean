import Gln.GaussianModel.FiniteCovers.IsolatedValues.RepresentationMarks
import Gln.GaussianModel.FiniteCovers.Cells.Energy
import Gln.GaussianModel.FiniteCovers.Probes.CostsPrice
import Gln.GaussianModel.FiniteCovers.Probes.LeadingTerm
import Gln.GaussianModel.FiniteCovers.Probes.Average

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives Isolation MeasureTheory Filter Probes Real
open Set hiding pair_comm
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z}

theorem homogeneous (P : Plane L Z) : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃x : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η Q R : ℝ⦄ ⦃g : L.SubspaceFlag⦄, M.Probed (x ^ 7) β ξ η Q R →
    R * Q ^ C ≤ exp ξ → 100 ≤ x → mass M.ψ + 1 ≤ x → η ≤ (x ^ 12 : ℝ)⁻¹ → g.In P.ConstW → IsNormal g → ‖g‖ ≤ x →
      ∀ᶠ y in P.c.generic, |pair (M.on (x ^ 7) β) (g.map (jet _)) - pair (M.avg y) g| ≤ (4 * C + 2) / x ^ 3 := by
  obtain ⟨C, h⟩ := P.leading
  refine ⟨C, fun M x β ξ η Q R g p high big m small c normal l => ?_⟩
  have x1 : (1 : ℝ) ≤ x := mod_cast (by omega : 1 ≤ x)
  obtain ⟨g, rfl, c, normal, l⟩ : ∃ g' : L.SubspaceFlag, (x : ℝ) • g' = g ∧ g'.In P.ConstW ∧ IsNormal g' ∧ ‖g'‖ ≤ 1 :=
    ⟨(x : ℝ)⁻¹ • g, by rw [Flag.smul_smul _ (by positivity) (by positivity), mul_inv_cancel₀ (by positivity), Flag.one_smul], c.smul isLat_constW _,
      normal.smul _, by rw [Flag.norm_smul _ (by positivity)]; exact inv_mul_le_one_of_le₀ l (by positivity)⟩
  have lead (i) := h p high (W := fun k => if k = 0 then ⊥ else if k = 1 then g (threshold x i) else ⊤) (n := 2)
    (monotone_nat_of_le_succ fun k => by rcases k with _ | _ | k <;> simp) rfl rfl fun _ => by split_ifs; exacts [isLat_constW.bot, c _, isLat_constW.top]
  filter_upwards [eventually_all.2 lead, M.law_avg, M.mean_avg] with y lead law mean
  set V := M.on (x ^ 7) β
  have F := P.fibred (w := x ^ 7) p.free.profile (by linarith [p.free.width, mass_nonneg M.profile.profile])
  have t0 := (tolerance_pos₂ (b := x) (by omega)).le
  have d := normal.d2_bar_le l big
  have nV : ‖V‖ ≤ x := (M.norm_on_le ..).trans (by linarith)
  have nA : ‖M.avg y‖ ≤ x := (congrArg (fun μ => √(∫ x, x ^ 2 ∂μ)) (law.trans (p.free.law_on p.probe.pos).symm)).trans_le nV
  have a := (abs_pair_sub_le (bar x g) g (M.avg y)).trans (mul_le_mul d nA (Flag.norm_nonneg _) t0)
  have b := (abs_pair_sub_le _ _ V).trans (mul_le_mul (F.d2_cellFlag_le (.const fun t => (c.comp isLat_constW (barFun_score x) t).2)
    (.const fun t => (c t).2) t0 (.of_forall fun _ _ => d)) nV (Flag.norm_nonneg _) t0)
  rw [F.cellFlag_const, F.cellFlag_const, ← bar] at b
  have e : |pair V ((bar x g).map (jet _)) - pair (M.avg y) (bar x g)| ≤ 2 * x * (C * (x ^ 7 * (x ^ 12 : ℝ)⁻¹ + x ^ 2 / x ^ 7)) := by
    rw [map_bar, pair_bar, pair_bar, mean, p.free.mean_on p.probe.pos, sub_sub_sub_cancel_right, ← mul_sub, ← Finset.expect_sub_distrib, abs_mul,
      abs_of_pos (by positivity)]
    gcongr
    refine (Finset.abs_expect_le ..).trans (Finset.expect_le ⟨⟨0, by positivity⟩, by simp⟩ fun i _ => ?_)
    refine le_trans (by simp [Finset.sum_range_succ]) ((lead i).trans ?_)
    have := mass_nonneg M.profile.profile
    push_cast; gcongr; linarith
  rw [Flag.map_smul, pair_smul_right _ _ x.cast_nonneg, pair_smul_right _ _ x.cast_nonneg, ← mul_sub, abs_mul, Nat.abs_cast]
  calc _ ≤ x * (2 * x * (C * (x ^ 7 * (x ^ 12 : ℝ)⁻¹ + x ^ 2 / x ^ 7)) + 2 * (toleranceBound x * x)) := by 
        gcongr; simp only [abs_le, pair_comm V, pair_comm (M.avg y)] at a b e ⊢; constructor <;> linarith
    _ ≤ x * (2 * x * (C * (x ^ 7 * (x ^ 12 : ℝ)⁻¹ + x ^ 2 / x ^ 7)) + 2 * ((x ^ 5 : ℝ)⁻¹ * x)) := by rw [toleranceBound]; gcongr; norm_num
    _ = _ := by field_simp; ring

variable (Z) in
theorem exists_bump : ∃ d : ℕ, ∀ x ≥ (2 : ℝ), ∀ z₀ : Z, ∃ χ : Z → ℝ, (∀ z, χ z ∈ Icc 0 1) ∧ (∀ y z, |χ y - χ z| ≤ 2 * x * dist y z) ∧
    (∀ z, χ z ≠ 0 → dist (Z.phase z) (Z.phase z₀) ≤ x⁻¹) ∧
      ∀ h > 0, ∀ ℓ > 0, ∀ ξ, IsOpenProfile (χ * strip h ξ ℓ) ∧ h * ℓ / x ^ d ≤ mass (χ * strip h ξ ℓ) := by
  obtain ⟨d, vol⟩ := Linear.le_volume_colours Z
  refine ⟨2 * d + 1, fun x l z₀ => ?_⟩
  let χ z := max (1 - x * dist (Z.phase z) (Z.phase z₀)) 0
  have mem (z) : χ z ∈ Icc 0 1 := ⟨le_max_right .., max_le (sub_le_self _ (by positivity)) zero_le_one⟩
  refine ⟨χ, mem, fun y z => (abs_max_sub_max_le_abs ..).trans ?_, fun z h => ?_, fun h p ℓ q ξ => ?_⟩
  · rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
    gcongr
    · linarith
    refine (abs_dist_sub_le ..).trans ?_
    rw [Linear.dist_eq, Linear.dist_eq y, Z.pos_phase, Z.pos_phase]
    simp [Flow.phase, Linear.π_real]
  · rw [← one_div, le_div_iff₀' (by positivity)]; grind
  have s := Cheapness.open_strip (Z := Z) p ξ ℓ
  have o : IsOpenProfile (χ * strip h ξ ℓ) := by
    refine Cells.isOpenProfile_of_le (a := ξ) (b := ξ + ℓ) ?_ (fun z => mul_nonneg (mem z).1 (s.nonneg z)) p.le fun z =>
      (mul_le_of_le_one_left (s.nonneg z) (mem z).2).trans (Cells.slab_mono p.le (preimage_mono Ioo_subset_Icc_self) z)
    convert Cells.lowerSemicontinuous_indicator₂ (α := fun z => χ z * h) (U := Z.pos ⁻¹' Ioo ξ (ξ + ℓ)) (Continuous.lowerSemicontinuous (by fun_prop))
      (fun z => mul_nonneg (mem z).1 p.le) (isOpen_Ioo.preimage (by fun_prop)) using 1
    ext z; simp [constIndicatorProfile, indicator]
  have m : MeasurableSet {z | Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ dist (Z.phase z) (Z.phase z₀) < (x ^ 2)⁻¹} :=
    ((isOpen_Ioo.preimage (by fun_prop)).and (isOpen_lt (by fun_prop) continuous_const)).measurableSet
  have v := vol z₀ (x ^ 2)⁻¹ (by positivity) (by gcongr; nlinarith) (Ioo ξ (ξ + ℓ)) measurableSet_Ioo
  have k := mul_meas_ge_le_integral_of_nonneg (.of_forall o.nonneg) o.profile.integrable (h / 2)
  replace v := ENNReal.toReal_mono (o.profile.integrable.measure_ge_lt_top (half_pos p)).ne (v.trans (measure_mono fun z ⟨a, b⟩ => by
    have : x * dist (Z.phase z) (Z.phase z₀) ≤ 2⁻¹ := by grw [b]; field_simp; exact l
    simp only [mem_ofPred_eq, Pi.mul_apply, Cheapness.strip_apply, a, ite_true]
    nlinarith [show _ ≤ χ z from le_max_left ..]))
  rw [ENNReal.toReal_mul, Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal q.le, ENNReal.toReal_ofReal (by positivity)] at v
  refine ⟨o, le_trans ?_ k⟩
  calc _ = h / x * ((x ^ 2)⁻¹ ^ d * ℓ) := by rw [inv_pow]; field_simp; ring
    _ ≤ _ := by gcongr; exact v

theorem exists_cellFlag_bound_near_colour (S : Scene P) : ∃ C : ℕ, ∀ᶠ x : ℕ in atTop, ∀ z₀ ξ, ∃ β η b ε, P.IsTestProfile β ξ η ∧ η ∈ Ioc 0 (x ^ 12 : ℝ)⁻¹ ∧ 0 < b ∧
    b * η + ε ≤ (x ^ 10 : ℝ)⁻¹ ∧ (x ^ C : ℝ)⁻¹ ≤ mass β ∧ β ≤ strip (η / x) ξ (x : ℝ)⁻¹ ∧ (∀ u, variation β u ≤ x * dist u 1) ∧
      (∀ z, β z ≠ 0 → dist (Z.phase z) (Z.phase z₀) ≤ (x : ℝ)⁻¹) ∧ ∀ n ≤ x, ∀ Φ : Z → L.SubspaceFlag, (∀ z, (Φ z).In P.ConstW) → (∀ z, ‖Φ z‖ ≤ x) →
        P.TruncatedHeightBoundPrice (x ^ 7) β b ε (cellFlag (P.K _) β fun z => Φ (S.round n z)) := by
  obtain ⟨d, bump⟩ := exists_bump Z
  obtain ⟨C₁, p₁, restrict⟩ := P.price_cellFlag_bound_restrict_probe
  obtain ⟨C₂, cheap, probe, p₂⟩ := (S.isBoundedTestFunction_comp_round.and (S.eventually_strip_isTestProfile.and (eventually_ge_atTop 4))).exists
  obtain ⟨C₃, p₃, energy⟩ := S.noDiffusion.strip_le
  refine ⟨(14 + d) * 2 * C₂ + (14 + d) * 2 + d, (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * C₁ + 4 * C₃ + 2)).mono fun x big z₀ ξ => ?_⟩
  have x2 : (2 : ℝ) ≤ x := by linarith
  have x1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨χ, mem, lip, supp, k⟩ := bump x x2 z₀
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ (14 + d) := ⟨_, rfl⟩
  have pw (i) (l : i ≤ 14 + d) : (x : ℝ) ^ i ≤ y := hy ▸ pow_le_pow_right₀ x1 l
  have xy : x ≤ y := by simpa using pw 1 (by omega)
  have y1 : 1 ≤ y := by linarith
  have yy : y ≤ y ^ 2 := le_self_pow₀ y1 two_ne_zero
  set η := (y ^ 2)⁻¹ with hη
  set h := ((y ^ 2) ^ C₂)⁻¹ with hh
  have h0 : 0 < h := by positivity
  have η0 : 0 < η := by positivity
  have ηx : η ≤ (x : ℝ)⁻¹ := inv_anti₀ (by positivity) (xy.trans yy)
  have η2 : η ≤ 1 / 2 := ηx.trans (by rw [one_div]; gcongr)
  have h8 : h ≤ ((y ^ 2) ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (y1.trans yy) p₂)
  have hx : h ≤ η / x := h8.trans (by grw [xy, hη]; field_simp; exact one_le_pow₀ y1)
  have hη' : h ≤ η := hx.trans (div_le_self η0.le x1)
  obtain ⟨o, m⟩ := k h h0 η η0 ξ
  have s := Cheapness.open_strip (Z := Z) h0 ξ η
  have le : χ * strip h ξ η ≤ strip h ξ η := fun z => mul_le_of_le_one_left (s.nonneg z) (mem z).2
  have le' {h' ℓ} (a : h ≤ h') (b : η ≤ ℓ) : χ * strip h ξ η ≤ strip h' ξ ℓ := le.trans fun z => by simp only [Cheapness.strip_apply]; grind
  have en {α : Z → ℝ} (o : IsOpenProfile α) (l : α ≤ strip h ξ η) (m : h * η / x ^ d ≤ mass α) : P.energy (χ * strip h ξ η) ≤ .ofReal (η * comass α) := by
    refine (energy χ h ξ η (2 * x) h0 ⟨η0, by linarith⟩ (by linarith) mem lip).trans (ENNReal.ofReal_le_ofReal ?_)
    have c : exp ξ * mass α ≤ comass α := by
      rw [mass, ← integral_const_mul]
      refine integral_mono (o.profile.integrable.const_mul _) ((Cheapness.integrable_strip (ξ := ξ) (ℓ := η) h0).mono'
        (Z.continuous_exp.aestronglyMeasurable.mul o.profile.integrable.1) (.of_forall fun z =>
          (abs_of_nonneg (mul_nonneg (exp_pos _).le (o.nonneg z))).trans_le (mul_le_mul_of_nonneg_left (l z) (exp_pos _).le))) fun z => ?_
      have a := l z
      rw [Cheapness.strip_apply] at a
      split_ifs at a with i
      exacts [mul_le_mul_of_nonneg_right (exp_le_exp.2 i.1.le) (o.nonneg z), by simp [a.antisymm (o.nonneg z)]]
    grw [← c, ← m, log_le_self (by positivity)]
    calc _ = h * exp ξ * (4 * C₃ * x * h) := by field_simp; ring
      _ ≤ h * exp ξ * (y * y * ((y ^ 2) ^ 4)⁻¹) := by gcongr; linarith
      _ = η * (exp ξ * (h * η / y ^ 2)) := by rw [hη]; field_simp
      _ ≤ _ := by grw [← yy, ← pw d (by omega)]
  have m0 : 0 < mass (χ * strip h ξ η) := lt_of_lt_of_le (by positivity) m
  refine ⟨_, η, y, _, ⟨o, m0, η2, le' hη' le_rfl, en o le m⟩, ⟨η0, inv_anti₀ (by positivity) ((pw 12 (by omega)).trans yy)⟩, by linarith, ?_,
    le_trans (le_of_eq ?_) m, le' hx ηx, fun u => ?_, fun z n => supp z (left_ne_zero_of_mul n), fun n l Φ c norm =>
      have t : CellIn P.IsSubspaceOfW fun z => Φ (S.round n z) := ⟨(S.isRounding n).stepwise.comp Φ, fun _ t => (c _ t).2⟩
      restrict (η := η) (pow_pos (mod_cast x1) 7) (probe ξ (x2.trans (xy.trans yy)) η2 ⟨le_rfl, le_rfl⟩ ⟨h0, le_rfl⟩) o le m0 (en s le_rfl ?_) (by linarith) t
        ((cheap Φ ξ c (x2.trans (xy.trans yy)) (.inr ((Nat.cast_le.2 l).trans (xy.trans yy)))).truncatedHeightBoundPrice_cellFlag (σ := x ^ 2) t
          (fun z => pow_le_pow_left₀ (Flag.norm_nonneg _) (norm _) 2) (by push_cast; exact ⟨one_le_pow₀ x1, (pw 7 (by omega)).trans yy⟩) ⟨h0, le_rfl⟩ ⟨le_rfl, η2⟩ y1)⟩
  · rw [Cheapness.mass_strip η0]
    grw [← m]
    calc _ = y⁻¹ + C₁ * (x ^ 2 + 3) / x ^ 14 := by simp only [hη, hy]; field_simp; ring
      _ ≤ (x ^ 14 : ℝ)⁻¹ + C₁ * (x ^ 2 + 3) / x ^ 14 := by grw [← pw 14 (by omega)]
      _ ≤ _ := by
        have : (x : ℝ) ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ x1 (by norm_num)
        field_simp; nlinarith [one_le_pow₀ (n := 2) x1]
  · simp only [hh, hη, hy, pow_add _ _ d, pow_add _ (_ * C₂), pow_mul]; field_simp
  · refine ((variation_mul s mem lip u).trans (add_le_add (variation_strip h0.le _ _ u) le_rfl)).trans ?_
    have a : h * η ≤ 1 / 2 * (1 / 2) := mul_le_mul (hη'.trans η2) η2 η0.le (by norm_num)
    have b : h * 4 + 2 * x * (h * η) ≤ x := by linarith [mul_le_mul_of_nonneg_left a x.cast_nonneg]
    rw [Cheapness.mass_strip η0]; linarith [mul_le_mul_of_nonneg_right b (dist_nonneg (x := u) (y := 1))]
  · rw [Cheapness.mass_strip η0]; exact div_le_self (by positivity) (one_le_pow₀ x1)

end FiniteCoverTheory.Generic.Descent
