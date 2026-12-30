import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.PolynomialRootPath
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.BoundTransfer

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology

variable {r : ℕ} {s : Setting r} {σ ρ : Stability s.D} {β δ S : ℝ}

def IsPath (τ : unitInterval → Stability s.D) : Prop := ∀ t, ∀ ε > 0, ∀ᶠ u in 𝓝 t, (τ t).Turns (τ u).toSlicing id ε

theorem exists_path (R : Roots) (l : ℕ) : ∀ ε > 0, ∃ δ > 0, ∀ z : CentralCharge r, dist z (charge r 1) < δ → Admissible z → ∀ K > 0,
    ∃ w : unitInterval → CentralCharge r, Continuous w ∧ (∀ t, Admissible (w t) ∧ dist (w t) (charge r (R.poly l t)) < ε) ∧ ∃ K' > 0, ∃ C ≥ 0, ∃ C' ≥ 0,
      ∀ (s : Setting r) (σ : Stability s.D), Good σ z K → ∃ τ, IsPath τ ∧ (∀ t, Good (τ t) (w t) K') ∧ Transfer σ (τ 1) C' ∧
        (∀ t X, (τ t).mass X ≤ C * σ.mass X ∧ σ.mass X ≤ C * (τ t).mass X) ∧
          ∀ k ≤ l, ∀ X, ‖charge r (R.poly k 0) (s.χ X)‖ ≤ 16 ^ l * (τ 0).mass X + ε * ‖s.χ X‖ := by
  have near {s : Setting r} {σ : Stability s.D} {z w K ε} (g : Good σ z K) (l : dist z w < ε) (X) : ‖w (s.χ X)‖ ≤ σ.mass X + ε * ‖s.χ X‖ :=
    (norm_le_insert' _ (z (s.χ X))).trans (add_le_add (g.Z X ▸ σ.norm_Z_le X) ((w - z).le_of_opNorm_le (dist_eq_norm' z w ▸ l.le) _))
  induction l with
  | zero =>
    exact fun ε pos => ⟨ε, pos, fun z d a K K0 => ⟨fun _ => z, continuous_const, fun _ => ⟨a, d⟩, K, K0, 1, zero_le_one, 1, zero_le_one, fun s σ g =>
      ⟨fun _ => σ, fun _ _ p => .of_forall fun _ => (Turns.refl _).mono p.le, fun _ => g, .refl σ, by simp, by simpa [Roots.poly] using near g d⟩⟩⟩
  | succ l ih =>
  intro ε pos
  have cγ := R.continuous l
  obtain ⟨ε', pos', tube⟩ := Metric.eventually_nhds_iff.1 <| (isCompact_univ (X := unitInterval)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ × ℝ × CentralCharge r))
    (P := fun x t => dist (step x.1 (R.γ l t + (t * x.2.1 : ℝ)) (charge r (R.poly l t) + x.2.2)) (charge r (R.poly (l + 1) t)) < ε ∧
      R.γ l t + (t * x.2.1 : ℝ) ≠ 0 ∧ x.1 * ((R.γ l 1).re + x.2.1) < 1) fun t _ =>
    (((continuous_step (by fun_prop) (by fun_prop) ((R.continuous_centralCharge l).snd'.add continuous_fst.snd.snd)).dist
      (R.continuous_centralCharge _).snd').continuousAt.eventually_lt_const (by simpa [R.succ])).and <|
        (ContinuousAt.eventually_ne (by fun_prop) (by simpa using R.ne l t)).and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  obtain ⟨δ, δ0, ih⟩ := ih (min ε ε') (lt_min pos pos')
  refine ⟨δ, δ0, fun z d a K K0 => ?_⟩
  obtain ⟨w, cw, hw, K₁, K0, C₁, C0, C₂, C2, ih⟩ := ih z d a K K0
  obtain ⟨η, n, small⟩ := exists_narrow r K₁ pos'
  obtain ⟨q, close⟩ := exists_rat_near (R.γ l 1).re pos'
  obtain ⟨γ, cγ, γ0, γ1, im, hγ⟩ : ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = -.I ∧ γ 1 = (q : ℝ) ∧ (∀ t, (γ t).im ≤ 0) ∧
      ∀ t, dist (step η (γ t) (w t)) (charge r (R.poly (l + 1) t)) < ε ∧ γ t ≠ 0 ∧ (η * q : ℝ) < 1 :=
    ⟨fun t => R.γ l t + (t * (q - (R.γ l 1).re) : ℝ), by fun_prop, by simp [R.zero], Complex.ext (by simp) (by simp [R.one]), by simp [R.im], fun t => by
      simpa only [add_sub_cancel] using tube (y := (η, q - (R.γ l 1).re, w t - charge r (R.poly l t))) (by
        rw [dist_zero_right]
        exact max_lt ((abs_of_pos (Rat.cast_pos.2 n.1)).trans_lt small) (max_lt ((abs_sub_comm ..).trans_lt close)
          ((dist_eq_norm ..).symm.trans_lt (lt_min_iff.1 (hw t).2).2))) t trivial⟩
  obtain ⟨g, g0, lo⟩ := isCompact_univ.exists_forall_le' (f := fun t => ‖γ t‖ ^ 2) (a := 0) (by fun_prop) fun t _ => by have := (hγ t).2.1; positivity
  obtain ⟨G, G0, hi⟩ := (isCompact_range cγ).isBounded.exists_pos_norm_le
  obtain ⟨K₂, K2, C₃, C3, μ, φ, lt, next⟩ := exists_step (isCompact_range cw) (forall_mem_range.2 fun t => (hw t).1) n K0 g0 G0
  obtain ⟨C₄, C4, transfer⟩ := exists_transfer n (q := q) (by simpa [γ1] using (hγ 1).2.1) (mod_cast (hγ 1).2.2) C3.le
  refine ⟨_, continuous_step continuous_const cγ cw, fun t => ⟨(hw t).1.step η (hγ t).2.1 (im t), (hγ t).1⟩, K₂, K2, C₁ * C₃, by positivity, C₂ * C₄,
    by positivity, fun s σ good => ?_⟩
  obtain ⟨τ, path, good, tr, mass, sep⟩ := ih s σ good
  choose ρ good' st off mass' using fun t => next s (τ t) _ ⟨t, rfl⟩ (good t) (γ t) (lo t trivial) (hi _ ⟨t, rfl⟩) (im t)
  refine ⟨ρ, fun t ζ ζ0 => ?_, good', tr.trans (transfer s _ _ _ (good 1) (γ1 ▸ st 1) (fun X => (mass' 1 X).1) fun X => (mass' 1 X).2.1) C2 C4,
    fun t X => ⟨by grw [(mass' t X).1, (mass t X).1]; linarith, by grw [(mass t X).2, (mass' t X).2.1]; linarith⟩, fun k le X => ?_⟩
  · have b : max (φ + π / 2) 0 < π := max_lt (by angles) pi_pos
    have c₁ : Tendsto (fun u => |centre μ (γ t) - centre μ (γ u)|) (𝓝 t) (𝓝 0) := Continuous.tendsto' (by unfold centre; fun_prop) _ _ (by simp)
    have c₂ : Tendsto (fun u => ‖step η (γ t) (w t) - step η (γ u) (w u)‖ * K₂) (𝓝 t) (𝓝 0) :=
      ((continuous_const.sub (continuous_step continuous_const cγ cw)).norm.mul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [path t ((π / 2 - φ) / 2) (by angles), c₁.eventually_le_const (u := (π / 2 - φ) / 2) (by angles), c₂.eventually_le_const (half_pos ζ0),
      c₂.eventually_lt_const (Stability.rigidBound_pos (le_max_right ..) b)] with u turns _ _ k
    exact (Stability.rigid (((off t).turns (off u) turns).mono (le_max_of_le_left (by angles))) (fun X => by
      rw [(good' t).Z, (good' u).Z, mul_assoc]
      exact (step η (γ t) (w t) - step η (γ u) (w u)).le_opNorm_of_le ((good' t).bound X)) b (by positivity) k).mono
  obtain le | rfl := Nat.of_le_succ le
  · have : (τ 0).mass X ≤ 16 * (ρ 0).mass X := by simpa [γ0] using (mass' 0 X).2.2
    grw [sep k le, this, min_le_left, pow_succ, mul_assoc]
  · exact (near (good' 0) (hγ 0).1 X).trans (add_le_add (le_mul_of_one_le_left (by simp) (one_le_pow₀ (by simp))) le_rfl)

def Close (σ ρ : Stability s.D) (β : ℝ) : Prop := (∀ X, σ.below (π / 2 - β) X → ρ.below (π / 2) X) ∧ ∀ X, σ.above (π / 2 + β) X → ρ.above (π / 2) X

theorem Close.improve (h : Close σ ρ 1) (m : β ∈ Ioc 0 (1 / 2)) (small : δ < sin β) (near : ∀ X, |σ.proj 0 X - ρ.proj 0 X| ≤ δ * σ.mass X) : Close σ ρ β := by
  have := two_le_pi; have ⟨_, _⟩ := m
  have lo (X) := below_imp_iff.2 h.2 _ (ρ.below_lo (π / 2) X); have hi (X) := below_imp_iff.1 h.1 _ (ρ.above_hi (π / 2) X)
  refine ⟨fun X l => isZero_hi.1 (σ.isZero_of_mass ?_), fun X u => isZero_lo.1 (σ.isZero_of_mass ?_)⟩
  · have w : σ.Between _ _ _ := ⟨hi X, (ρ.isExt (π / 2) X).below₃ (lo X) l⟩
    have a := σ.mass_mul_cos_le (θ := 0) (w := π / 2 - β) w.mono (by angles)
    have b := ρ.proj_nonneg (θ := 0 + π) ⟨(ρ.above_hi (π / 2) X).mono, (h.1 _ (w.2.shift 1)).of_shift⟩
    rw [cos_pi_div_two_sub] at a; rw [ρ.proj_add_pi] at b
    nlinarith only [a, b, small, le_of_abs_le (near (ρ.hi (π / 2) X))]
  · have w : σ.Between _ _ _ := ⟨(ρ.isExt (π / 2) X).above₁ u (hi X), lo X⟩
    have a := σ.mass_mul_cos_le (θ := 0 + π) (w := π / 2 - β) w.mono (by angles)
    have b := ρ.proj_nonneg (θ := 0) ⟨(h.2 _ (w.1.shift (-1))).of_shift, (ρ.below_lo (π / 2) X).mono⟩
    rw [cos_pi_div_two_sub, σ.proj_add_pi] at a
    nlinarith only [a, b, small, neg_le_of_abs_le (near (ρ.lo (π / 2) X))]

theorem IsPath.close {τ : unitInterval → Stability s.D} (path : IsPath τ) (speed : Speed (τ 0) S) (S0 : 0 ≤ S) (m : β ∈ Ioc 0 (1 / 2)) (small : δ < sin β)
    (near : ∀ t X, |(τ 0).proj 0 X - (τ t).proj 0 X| ≤ δ * (τ 0).mass X)
    (drop : ∀ t, ∀ ε > (0 : ℝ), ∃ a : ℚ, |(a : ℝ)| ≤ ε ∧ ∃ b > 0, ∀ X, ((τ t).below (π / 2 + b) X → (τ t).below (π / 2 - b) ((s.T a).obj X)) ∧
      ((τ t).above (π / 2 - b) X → (τ t).above (π / 2 + b) ((s.T (-a)).obj X))) (t) : Close (τ 0) (τ t) β := by
  have ⟨_, _⟩ := m
  refine (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun t => Close (τ 0) (τ t) β) ((IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_) 0 t).mp
    ⟨fun _ l => l.mono, fun _ u => u.mono⟩
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt one_half_pos S
  obtain ⟨a, le, b, b0, drop⟩ := drop t ε pos
  grw [← le] at lt
  have key {u v} (x : (τ t).Turns (τ u).toSlicing id b) (y : (τ t).Turns (τ v).toSlicing id b) (h : Close (τ 0) (τ u) β) : Close (τ 0) (τ v) β :=
    Close.improve ⟨fun X l => ((y.below ((drop _).1 (x.symm.below (h.1 _ (((speed (-a)).below l).mono (by simp; angles)))))).of_iso (s.cancel X)).mono,
      fun X l => ((y.above ((drop _).2 (x.symm.above (h.2 _ ((speed a).above l).mono)))).of_iso (s.cancel X)).mono⟩ m small (near v)
  exact (path t b b0).mono fun u h => propext ⟨key h ((Turns.refl _).mono b0.le), key ((Turns.refl _).mono b0.le) h⟩

end FormsAsCovers.Hall.Angles.Regular
