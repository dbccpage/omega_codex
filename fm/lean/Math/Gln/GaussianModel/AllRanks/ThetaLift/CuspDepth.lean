import Gln.GaussianModel.AllRanks.ThetaLift.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal Pointwise
open Real (exp)
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {C : Set (GA n E)} {φ : GA n E → ℂ} {s A : ℝ}

def size (g : GA n E) : ℝ := -detPos g / (finrank ℚ E * n)

theorem degree_pos : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 Module.finrank_pos

theorem detPos_eq (g : GA n E) : detPos g = -(finrank ℚ E * n * size g) := by
  obtain rfl | ne := eq_or_ne n 0
  · simp [Subsingleton.elim g 1]
  · rw [size, mul_div_cancel₀ _ (mul_ne_zero degree_pos.ne' (Nat.cast_ne_zero.2 ne)), neg_neg]

@[fun_prop] theorem continuous_size : Continuous (size (n := n) (E := E)) := by unfold size; fun_prop

variable (n E) in
theorem exists_depth : ∃ (H : GA n E → ℝ) (C : Set (GA n E)), IsCompact C ∧ ∀ g, ∃ γ t, Antitone t ∧ H g = spread t ∧ ∃ c ∈ C, g = global γ * torus E t * c := by
  obtain ⟨C, c, h⟩ := reduction n E
  choose γ t a h using h
  exact ⟨fun g => spread (t g), C, c, fun g => ⟨_, _, a g, rfl, h g⟩⟩

def depth : GA n E → ℝ := (exists_depth n E).choose

variable (n E) in
theorem depth_spec : ∃ C : Set (GA n E), IsCompact C ∧ ∀ g, ∃ γ t, Antitone t ∧ depth g = spread t ∧ ∃ c ∈ C, g = global γ * torus E t * c :=
  (exists_depth n E).choose_spec

theorem depth_nonneg (g : GA n E) : 0 ≤ depth g := by
  obtain ⟨C, -, h⟩ := depth_spec n E
  obtain ⟨_, t, -, e, -⟩ := h g
  exact e ▸ Bounded.spread_nonneg

theorem depth_le (c : IsCompact C) : ∃ B, ∀ t, ∀ c ∈ C, depth (torus E t * c) ≤ spread t + B := by
  obtain ⟨D, d, h⟩ := depth_spec n E
  refine (Bounded.spread_bound (c.mul d.inv)).imp fun B b t x m => ?_
  obtain ⟨γ, u, -, e, y, k, q⟩ := h (torus E t * x)
  exact e ▸ b t u γ _ (Set.mul_mem_mul m (Set.inv_mem_inv.2 k)) (by rw [← mul_assoc, q]; group)

theorem exists_compact_le (c : IsCompact C) : ∃ B, ∀ g ∈ C, depth g + |size g| ≤ B := by
  obtain ⟨A, a⟩ := depth_le c
  obtain ⟨B, b⟩ := c.exists_bound_of_continuousOn continuous_size.continuousOn
  exact ⟨spread (0 : Fin n → ℝ) + A + B, fun g m => add_le_add (by simpa using a 0 g m) (b g m)⟩

variable (n E) in
theorem reduce : ∃ (C : Set (GA n E)) (B : ℝ), IsCompact C ∧ ∀ g, ∃ γ t, (∀ i, |t i - size g| ≤ depth g + B) ∧ ∃ c ∈ C, g = global γ * (torus E t * c) := by
  obtain ⟨C, c, h⟩ := depth_spec n E
  obtain ⟨B, b⟩ := c.exists_bound_of_continuousOn continuous_size.continuousOn
  refine ⟨C, B, c, fun g => ?_⟩
  obtain ⟨γ, t, -, e, x, m, rfl⟩ := h g
  refine ⟨γ, t, fun i => ?_, x, m, mul_assoc ..⟩
  have p : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have := degree_pos (E := E)
  rw [e, show t i - size (global γ * torus E t * x) = (∑ j, (t i - t j)) / n - size x by simp [size]; field_simp; ring]
  refine (abs_sub ..).trans (add_le_add ?_ (b x m))
  rw [abs_div, abs_of_pos p, div_le_iff₀' p]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ => Bounded.abs_le_spread t i j).trans (by simp))

theorem le_exp_add {x K a : ℝ} (h : x ≤ K * exp a) : x ≤ exp (K + a) :=
  h.trans (by rw [Real.exp_add]; gcongr; linarith [Real.add_one_le_exp K])

theorem norm_mul_le_exp {x y : ℂ} {a b c : ℝ} (p : ‖x‖ ≤ exp a) (q : ‖y‖ ≤ exp b) (l : a + b ≤ c) : ‖x * y‖ ≤ exp c := by
  grw [norm_mul, p, q, ← Real.exp_add, l]

theorem bound_of_grows (G : Grows s φ) (left : ∀ γ g, φ (global γ * g) = φ g) (c : IsCompact C) : ∃ K, ∀ g, ∀ c ∈ C, ‖φ (g * c)‖ ≤ exp (K + s * depth g) := by
  obtain ⟨D, d, h⟩ := depth_spec n E
  refine (G _ (d.mul c)).imp fun K b g x m => le_exp_add ?_
  obtain ⟨γ, t, a, e, y, k, rfl⟩ := h g
  rw [e]; simpa only [mul_assoc, left] using b t a _ (Set.mul_mem_mul k m)

def Below (s A : ℝ) (φ : GA n E → ℂ) : Prop := ∃ K, ∀ g, ‖φ g‖ ≤ exp (K + s * depth g + A * size g)

theorem below_of_grows (G : Grows s φ) (left : ∀ γ g, φ (global γ * g) = φ g) : Below s 0 φ := by
  simpa [Below] using bound_of_grows G left (isCompact_singleton (x := 1))

theorem Below.power (b : Below s A φ) (z : ℂ) : Below s (A + finrank ℚ E * n * z.re) fun g => power z g * φ g :=
  Exists.imp (fun K h g => norm_mul_le_exp (norm_power ..).le (h g) (by rw [detPos_eq]; linarith)) b

theorem Below.weight (b : Below s A φ) {η : ℝ → ℂ} (u : ∃ C, ∀ p, ‖η p‖ ≤ C) (c : HasCompactSupport η) (A') : Below s A' fun g => η (detPos g) * φ g := by
  obtain ⟨K, b⟩ := b
  obtain ⟨C, u⟩ := u
  obtain ⟨B, h⟩ := c.bddAbove_image (f := fun p => (A - A') * (-p / (finrank ℚ E * n))) (by fun_prop)
  refine ⟨C + K + B, fun g => ?_⟩
  by_cases z : η (detPos g) = 0
  · simp [z, Real.exp_nonneg]
  · have : (A - A') * size g ≤ B := h ⟨_, subset_tsupport _ z, rfl⟩
    exact norm_mul_le_exp (le_exp_add (K := C) (a := 0) (by simpa using u _)) (b g) (by linarith)

variable [NeZero n]

theorem integrable_detPos {η : ℝ → ℝ} (i : Integrable η) : Integrable (fun g => η (detPos g)) (vol n E) := by
  have m := (continuous_detPos (n := n) (E := E)).measurable
  have : IsFiniteMeasureOnCompacts ((vol n E).map detPos) := ⟨fun K c => by
    obtain ⟨T, h⟩ := c.isBounded.exists_norm_le
    rw [Measure.map_apply m c.measurableSet]; exact lt_of_le_of_lt (measure_mono (t := boundedDeterminantSet₂ n E T) fun g k => h _ k) (vol_slab_lt_top T)⟩
  have : ((vol n E).map detPos).IsAddLeftInvariant := ⟨fun a => Measure.ext_of_lintegral _ fun w h => by
    obtain ⟨x, rfl⟩ : ∃ x : GA n E, detPos x = a := ⟨torus E fun _ => -a / (finrank ℚ E * n), by
      have := degree_pos (E := E); have := NeZero.ne n; simp; field_simp⟩
    rw [lintegral_map h (measurable_const_add _), lintegral_map (by fun_prop) m, lintegral_map h m]
    simpa [add_comm] using lintegral_vol_mul (f := fun g => w (detPos g)) (by simp) x⟩
  refine Integrable.comp_measurable ?_ m
  rw [Measure.isAddLeftInvariant_eq_smul (.map _ _) volume]; exact i.smul_measure_nnreal

variable (n E) in
theorem integrable_size (K : ℝ) : Integrable (fun g => exp (K - |size g|)) (vol n E) := by
  have : Integrable fun p : ℝ => exp (-|p|) := integrable_inv_one_add_sq.const_mul 2 |>.mono' (by fun_prop) <| .of_forall fun p => by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_neg, ← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    linarith [Real.quadratic_le_exp_of_nonneg (abs_nonneg p), abs_nonneg p, sq_abs p]
  simp only [sub_eq_add_neg, Real.exp_add]
  exact (integrable_detPos (this.comp_div (mul_ne_zero (degree_pos (E := E)).ne' (NeZero.ne (n : ℝ)))).comp_neg).const_mul _

end Grand.Edge
