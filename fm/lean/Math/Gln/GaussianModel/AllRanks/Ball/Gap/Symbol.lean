import Gln.GaussianModel.AllRanks.Ball.Gap.Waves
import Gln.GaussianModel.AllRanks.Ball.Gap.Quadratic

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false

variable {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℚ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousConstSMul ℚ Q]
  [LocallyCompactSpace Q] [T2Space Q] [MeasureSpace Q] [BorelSpace Q] [(volume : Measure Q).IsAddHaarMeasure] [(volume : Measure Q).Regular]
  (M : Motion n Q) {f g b h : C(Q, ℝ)} {σ : Meas Q}

theorem turn_zero_cosChar (θ) (ξ : Dual Q) : turn 0 (cosCharacter θ ξ) = cosCharacter (-θ) ξ := by ext; simp [Real.Angle.cos_add]

theorem IsEven.dens_right (e : IsEven (dens g)) (c : HasCompactSupport g) (σ θ ξ) :
    dens (Gap.conv σ g) (Gap.cosCharacter θ ξ) = dens g (Gap.cosCharacter 0 ξ) * σ (Gap.cosCharacter θ ξ) := by
  rw [apply_eq_conv, conv_dens σ c, turn_zero_cosChar, e.conv, map_smul, apply_eq_conv σ, turn_zero_cosChar]; rfl

theorem IsEven.dens_left (e : IsEven σ) (c : HasCompactSupport g) (θ ξ) : dens (Gap.conv σ g) (Gap.cosCharacter θ ξ) = σ (Gap.cosCharacter 0 ξ) * dens g (Gap.cosCharacter θ ξ) := by
  rw [apply_eq_conv, conv_dens σ c, conv_comm, turn_zero_cosChar, e.conv, map_smul, apply_eq_conv (dens g), turn_zero_cosChar]; rfl

namespace Motion

def lap (g : C(Q, ℝ)) : Meas Q := toMeas (M.Δ g)
theorem lap_apply (m : g ∈ M.D) (f) : M.lap g f = M.Δ g f := (M.within m).choose_spec.toMeas (M.compact m) f
theorem Δ_congr (m : g ∈ M.D) (e : ∀ x ∈ tsupport g, f x = h x) : M.Δ g f = M.Δ g h := (M.within m).choose_spec.apply_eq e
theorem nonneg (m : g ∈ M.D) : 0 ≤ M.Δ g g := (eq_or_ne g 0).elim (fun h => by simp [h]) fun h => (M.pos m h).le

theorem turn_eq (x) (f : C(Q, ℝ)) : turn x f = shift (-x) (scale (-1) f) := by ext; simp [scale, sub_eq_add_neg, add_comm]
theorem turn_mem (x) (m : g ∈ M.D) : turn x g ∈ M.D := turn_eq x g ▸ M.shift_mem _ (M.scale_mem (by simp) m)
theorem Δ_turn (x f) (m : g ∈ M.D) : M.Δ (turn x g) (turn x f) = M.Δ g f := by
  rw [turn_eq, turn_eq, M.Δ_shift _ _ (M.scale_mem (by simp) m), M.Δ_scale _ (by simp) m]

theorem lap_comm (m : g ∈ M.D) (k : b ∈ M.D) : conv (M.lap g) b = conv (M.lap b) g := by
  ext x; rw [conv_apply, conv_apply, M.lap_apply m, M.lap_apply k, ← M.Δ_turn x _ m, turn_turn, M.symm (M.turn_mem x m) k]

theorem conv_mem' (σ : Meas Q) (m : g ∈ M.D) : conv σ g ∈ M.D := by
  obtain ⟨Z, C, k, w⟩ := exists_within σ
  obtain ⟨h, m, e⟩ := M.conv_mem (M.turn_mem 0 m) k w
  convert M.turn_mem 0 m
  ext x; rw [turn_apply, e]; exact congrArg σ (by ext; simp [neg_add_eq_sub])

theorem exists_even {U : Set Q} (u : U ∈ 𝓝 0) : ∃ b ∈ M.D, (∀ x, b (-x) = b x) ∧ (∀ x, 0 ≤ b x) ∧ b 0 = 1 ∧ ∀ x ∉ U, b x = 0 := by
  obtain ⟨g, m, p, -, o, s⟩ := M.bump (isCompact_singleton (x := 0)) (U := U) (by simpa)
  exact ⟨_, M.mul_mem m (M.turn_mem 0 m), by simp [mul_comm], fun x => mul_nonneg (p _) (p _), by simp [o], fun x h => by simp [s x h]⟩

theorem exists_even_pos (ξ : Dual Q) : ∃ b ∈ M.D, (∀ x, b (-x) = b x) ∧ 0 < dens b (cosCharacter 0 ξ) := by
  obtain ⟨b, m, e, p, o, s⟩ := M.exists_even (((cosCharacter 0 ξ).continuous.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simp)))
  exact ⟨b, m, e, dens_pos (x := 0) (M.compact m) (fun y => (em (0 < cosCharacter 0 ξ y)).elim (fun h => mul_nonneg (p y) h.le) fun h => by simp [s y h]) (by simp [o])⟩

theorem exists_one {Z : Set Q} (c : IsCompact Z) : ∃ χ ∈ M.D, (∀ x, 0 ≤ χ x) ∧ ∀ x ∈ Z, χ x = 1 :=
  have ⟨g, m, p, _, o, _⟩ := M.bump c univ_mem
  ⟨g, m, p, o⟩

theorem exists_symbol (ξ : Dual Q) : ∃ q : ℝ, ∀ g ∈ M.D, ∀ θ, M.Δ g (cosCharacter θ ξ) = q * dens g (cosCharacter θ ξ) := by
  obtain ⟨b, k, e, p⟩ := M.exists_even_pos ξ
  have E : IsEven (M.lap b) := fun f => by rw [M.lap_apply k, M.lap_apply k, ← M.Δ_turn 0 f k, show turn 0 b = b by ext; simp [e]]
  refine ⟨M.lap b (cosCharacter 0 ξ) / dens b (cosCharacter 0 ξ), fun g m θ => ?_⟩
  rw [div_mul_eq_mul_div, ← E.dens_left (M.compact m), M.lap_comm k m, (even_dens (M.compact k) e).dens_right (M.compact k), M.lap_apply m,
    mul_div_cancel_left₀ _ p.ne']

def q (ξ : Dual Q) : ℝ := (M.exists_symbol ξ).choose
theorem laplacian_cosChar_eq_symbol_mul (m : g ∈ M.D) (θ ξ) : M.Δ g (cosCharacter θ ξ) = M.q ξ * dens g (cosCharacter θ ξ) := (M.exists_symbol ξ).choose_spec g m θ
theorem Δ_sine (m : g ∈ M.D) (ξ) : M.Δ g (sine ξ) = M.q ξ * dens g (sine ξ) := M.laplacian_cosChar_eq_symbol_mul m _ ξ

theorem mul_character₂ (m : g ∈ M.D) (θ ξ) : g * cosCharacter θ ξ ∈ M.D := by
  obtain ⟨b, k, e, p⟩ := M.exists_even_pos ξ
  obtain ⟨Z, C, c, w⟩ := exists_within (dens b)
  obtain ⟨χ, l, -, o⟩ := M.exists_one ((IsCompact.prod (M.compact m) c).image continuous_sub)
  have := M.mul_mem m (M.conv_mem' (dens (χ * cosCharacter θ ξ)) k)
  rw [dens_comm (g := χ * cosCharacter θ ξ) (M.compact l).mul_right (M.compact k)] at this
  rw [← M.D.smul_mem_iff p.ne', ← mul_smul_comm, ← (even_dens (M.compact k) e).conv]
  refine (congrArg (· ∈ M.D) (ContinuousMap.ext fun x => ?_)).mpr this
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, conv_apply, conv_apply, mul_eq_mul_left_iff, or_iff_not_imp_right]
  exact fun n => w.apply_eq fun y z => by simp [o (x - y) ⟨(x, y), ⟨subset_tsupport _ n, z⟩, rfl⟩]

theorem mul_sine (m : g ∈ M.D) (ξ) : g * sine ξ ∈ M.D := M.mul_character₂ m _ ξ

theorem quartic (m : g ∈ M.D) (k : b ∈ M.D) :
    M.Δ (g * g) (b * b) + 2 * M.Δ (g * b) (g * b) = 2 * M.Δ g (g * b * b) + 2 * M.Δ (g * (g * b)) b := by
  have x := M.cubic (add_mem m k)
  have y := M.cubic (sub_mem m k)
  have z := M.cubic m
  have w := M.cubic k
  rw [show (g + b) ^ 2 = g * g + 2 • (g * b) + b * b by ring, show (g + b) ^ 3 = g ^ 3 + 3 • (g * (g * b)) + 3 • (g * b * b) + b ^ 3 by ring] at x
  rw [show (g - b) ^ 2 = g * g - 2 • (g * b) + b * b by ring, show (g - b) ^ 3 = g ^ 3 - 3 • (g * (g * b)) + 3 • (g * b * b) - b ^ 3 by ring] at y
  rw [sq] at z w
  simp only [map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply] at x y
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at x y
  linarith [M.symm (M.mul_mem m m) (M.mul_mem k k), M.symm (M.mul_mem m (M.mul_mem m k)) k]

theorem laplacian_quartic_identity_cosChar (m : g ∈ M.D) (θ ξ) : M.Δ (g * g) (cosCharacter θ ξ * cosCharacter θ ξ) + 2 * M.Δ (g * cosCharacter θ ξ) (g * cosCharacter θ ξ) =
    2 * M.Δ g (g * (cosCharacter θ ξ * cosCharacter θ ξ)) + 2 * (M.q ξ * dens (g * g) (cosCharacter θ ξ * cosCharacter θ ξ)) := by
  obtain ⟨χ, l, -, o⟩ := M.exists_one (M.compact m)
  have e : g * (χ * cosCharacter θ ξ) = g * cosCharacter θ ξ := by
    ext x; by_cases z : g x = 0
    · simp [z]
    · simp [o x (subset_tsupport _ z)]
  have a := M.mul_mem m m
  have b := M.mul_mem m (M.mul_character₂ m θ ξ)
  have := M.quartic m (M.mul_character₂ l θ ξ)
  rw [e, M.Δ_congr a (h := cosCharacter θ ξ * cosCharacter θ ξ) fun x z => by simp [o x (tsupport_mul_subset_left z)],
    M.Δ_congr b (h := cosCharacter θ ξ) fun x z => by simp [o x (tsupport_mul_subset_left z)], mul_right_comm g, e, M.laplacian_cosChar_eq_symbol_mul b] at this
  rw [this, dens_apply (M.compact a), dens_apply (M.compact b)]
  simp only [mul_assoc, ContinuousMap.mul_apply]

theorem q_zero : M.q 0 = 0 := by
  obtain ⟨g, m, -, -, o, -⟩ := M.exists_even univ_mem
  have := M.laplacian_quartic_identity_cosChar m 0 0
  have e := M.laplacian_cosChar_eq_symbol_mul (M.mul_mem m m) 0 0
  simp only [cosCharacter_zero, mul_one] at this e
  exact mul_right_cancel₀ (dens_pos (f := 1) (x := 0) (M.compact (M.mul_mem m m)) (by simp [mul_self_nonneg]) (by simp [o])).ne' (by linarith)

theorem energy (m : g ∈ M.D) (ξ) : M.Δ (g * cosCharacter 0 ξ) (g * cosCharacter 0 ξ) + M.Δ (g * sine ξ) (g * sine ξ) = M.Δ g g + M.q ξ * dens g g := by
  have a := M.laplacian_quartic_identity_cosChar m 0 ξ
  have b := M.laplacian_quartic_identity_cosChar m (-(Real.pi / 2 : ℝ)) ξ
  have c := M.laplacian_cosChar_eq_symbol_mul (M.mul_mem m m) 0 0
  have d : dens (g * g) 1 = dens g g := by simp [dens_apply (M.compact m), dens_apply (M.compact (M.mul_mem m m))]
  rw [← sine, eq_sub_of_add_eq' (cosChar_sq_add_sine_sq ξ), mul_sub, map_sub, map_sub, map_sub, mul_one, d] at b
  rw [q_zero, cosCharacter_zero] at c
  linarith

theorem isQuad : IsQuad M.q := fun η ξ => by
  obtain ⟨g, m, -, p⟩ := M.exists_even_pos η
  obtain ⟨χ, l, -, o⟩ := M.exists_one (M.compact m)
  obtain ⟨h, k, e⟩ : ∃ h ∈ M.D, ∀ x ∈ tsupport g, h x = (η x).cos := ⟨_, M.mul_character₂ l 0 η, fun x z => by simp [o x z]⟩
  have c := M.mul_character₂ m 0 ξ
  have s := M.mul_sine m ξ
  have d : dens (g + h) (g + h) = dens g (g + (2 : ℝ) • cosCharacter 0 η) + dens h h := by
    rw [dens_apply (M.compact (add_mem m k)), dens_apply (M.compact m), dens_apply (M.compact k),
      ← integral_add (integrable_mul (M.compact m) _) (integrable_mul (M.compact k) _)]
    congr 1; ext x; by_cases z : g x = 0
    · simp [z]
    · simp [e x (subset_tsupport _ z)]; ring
  have a := M.energy (add_mem m k) ξ
  rw [d] at a
  simp only [add_mul, map_add, map_smul, LinearMap.add_apply, smul_eq_mul] at a
  have u := M.Δ_congr c (f := (2 : ℝ) • (h * cosCharacter 0 ξ)) (h := cosCharacter 0 (η + ξ) + cosCharacter 0 (η - ξ)) fun x z => by
    simp [e x (tsupport_mul_subset_left z), sub_eq_add_neg, Real.Angle.cos_add]; ring
  have v := M.Δ_congr s (f := (2 : ℝ) • (h * sine ξ)) (h := sine (η + ξ) - sine (η - ξ)) fun x z => by
    simp [e x (tsupport_mul_subset_left z), sub_eq_add_neg, Real.Angle.sin_add]; ring
  rw [map_smul, map_add, M.laplacian_cosChar_eq_symbol_mul c, M.laplacian_cosChar_eq_symbol_mul c, smul_eq_mul] at u
  rw [map_smul, map_sub, M.Δ_sine s, M.Δ_sine s, smul_eq_mul] at v
  have w (f f') (e : ∀ x, (ξ x).cos * f x + (ξ x).sin * f' x = (η x).cos) : dens (g * cosCharacter 0 ξ) f + dens (g * sine ξ) f' = dens g (cosCharacter 0 η) := by
    rw [dens_apply (M.compact c), dens_apply (M.compact s), dens_apply (M.compact m), ← integral_add (integrable_mul (M.compact c) _) (integrable_mul (M.compact s) _)]
    simp [← e, mul_add, mul_assoc]
  have x := w (cosCharacter 0 (η + ξ)) (sine (η + ξ)) fun x => by simp [← cos_sub]
  have y := w (cosCharacter 0 (η - ξ)) (-sine (η - ξ)) fun x => by simp [← sub_eq_add_neg, ← Real.Angle.cos_add]
  rw [map_neg] at y
  refine mul_right_cancel₀ p.ne' ?_
  linarith [M.Δ_congr m (f := h) (h := cosCharacter 0 η) (by simpa using e), M.laplacian_cosChar_eq_symbol_mul m 0 η, M.energy m ξ, M.energy k ξ, M.symm m k, M.symm c (M.mul_character₂ k 0 ξ), M.symm s (M.mul_sine k ξ),
    congrArg (M.q (η + ξ) * ·) x, congrArg (M.q (η - ξ) * ·) y]

theorem q_nonneg (ξ) : 0 ≤ M.q ξ := by
  obtain ⟨g, m, -, -, o, -⟩ := M.exists_even univ_mem
  by_contra! h
  have p := mul_pos (neg_pos.2 h) (dens_pos (f := g) (x := 0) (M.compact m) (by simp [mul_self_nonneg]) (by simp [o]))
  obtain ⟨k, l⟩ := exists_lt_nsmul p (M.Δ g g)
  have := M.energy m (k • ξ)
  rw [M.isQuad.nsmul] at this
  rw [nsmul_eq_mul] at l
  linarith [M.nonneg (M.mul_character₂ m 0 (k • ξ)), M.nonneg (M.mul_sine m (k • ξ)),
    mul_le_mul_of_nonneg_right (mod_cast Nat.le_self_pow two_ne_zero k : (k : ℝ) ≤ k ^ 2) p.le]

theorem exists_positive {N : Set Q} (c : IsCompact N) : ∃ f ∈ Submodule.span ℝ {f | ∃ θ ξ, M.q ξ ≠ 0 ∧ cosCharacter θ ξ = f}, ∀ x ∈ N, 1 < f x := by
  by_contra n
  obtain ⟨σ, u, a, b⟩ := geometric_hahn_banach_open (s := {f : C(Q, ℝ) | MapsTo f N (Ioi 1)})
    (fun _ f _ g _ _ a b e _ m => convex_Ioi (1 : ℝ) (f m) (g m) a b e) (ContinuousMap.isOpen_setOfPred_mapsTo c isOpen_Ioi)
    (Submodule.span ℝ {f | ∃ θ ξ, M.q ξ ≠ 0 ∧ cosCharacter θ ξ = f}).convex (disjoint_left.2 fun f a b => n ⟨f, b, a⟩)
  have z (θ ξ) (h : M.q ξ ≠ 0) : σ (cosCharacter θ ξ) = 0 := by
    by_contra n
    have := b _ (Submodule.smul_mem _ ((u - 1) / σ (cosCharacter θ ξ)) (Submodule.subset_span ⟨θ, ξ, h, rfl⟩))
    norm_num [n] at this
  have o : σ (cosCharacter 0 0) < 0 := by simpa [cosCharacter_zero] using (a (1 + 1) fun _ _ => by simp).trans_le (b 0 (zero_mem _))
  obtain ⟨g, m, e, p⟩ := M.exists_even_pos 0
  have E := (even_dens (M.compact m) e).dens_right (M.compact m) σ
  have k := M.conv_mem' σ m
  refine (M.pos k fun h => (mul_neg_of_pos_of_neg p o).ne ?_).ne' ?_
  · rw [← E, dens_apply (M.compact k)]; simp [h]
  · rw [← M.lap_apply k, ext_waves (S := M.lap _) (T := 0) fun θ ξ => ?_]; rfl
    rw [M.lap_apply k, M.laplacian_cosChar_eq_symbol_mul k, E]
    by_cases h : M.q ξ = 0 <;> simp [h, z]

theorem mass_le {N : Set Q} (c : IsCompact N) (C) : ∃ A, ∀ g ∈ M.D, 0 ≤ g → tsupport g ⊆ N → Within (M.Δ g) N C → dens g 1 ≤ A := by
  obtain ⟨f, m, p⟩ := M.exists_positive c
  obtain ⟨u, e⟩ : ∃ u, ∀ g ∈ M.D, M.Δ g u = dens g f := by
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ (fun _ _ _ _ ⟨u, a⟩ ⟨v, b⟩ => ⟨u + v, fun g m => by simp [a g m, b g m]⟩)
      (fun c _ _ ⟨u, a⟩ => ⟨c • u, fun g m => by simp [a g m]⟩) m
    rintro _ ⟨θ, ξ, n, rfl⟩
    exact ⟨(M.q ξ)⁻¹ • cosCharacter θ ξ, fun g m => by simp [M.laplacian_cosChar_eq_symbol_mul m, n]⟩
  obtain ⟨A, b⟩ := c.exists_bound_of_continuousOn u.continuous.continuousOn
  refine ⟨|A| * C, fun g m a s w => le_trans ?_ (le_of_abs_le (w.abs_le (f := u) (abs_nonneg A) fun x z => (b x z).trans (le_abs_self A)))⟩
  rw [e g m]
  refine dens_mono (M.compact m) (M.compact m) fun x => ?_
  by_cases z : g x = 0
  · simp [z]
  · exact mul_le_mul_of_nonneg_left (p x (s (subset_tsupport _ z))).le (a x)

end Motion
end Grand.Ball.Gap
