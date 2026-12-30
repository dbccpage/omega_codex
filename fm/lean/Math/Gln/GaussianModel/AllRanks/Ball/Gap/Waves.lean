import Gln.GaussianModel.AllRanks.Ball.Gap.Characters
import Gln.GaussianModel.AllRanks.Ball.Gap.Defs

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory Filter Topology Set
open Real (Angle)

variable {Q : Type*} [AddCommGroup Q] [TopologicalSpace Q]

def cosCharacter (θ : Angle) (ξ : Dual Q) : C(Q, ℝ) := ⟨fun x => (θ + ξ x).cos, by fun_prop⟩
def sine (ξ : Dual Q) : C(Q, ℝ) := cosCharacter (-(Real.pi / 2 : ℝ)) ξ
@[simp] theorem cosCharacter_apply (θ) (ξ : Dual Q) (x) : cosCharacter θ ξ x = (θ + ξ x).cos := rfl
@[simp] theorem sine_apply (ξ : Dual Q) (x) : sine ξ x = (ξ x).sin := by rw [sine, cosCharacter_apply, neg_add_eq_sub, Real.Angle.cos_sub_pi_div_two]
theorem cosCharacter_zero : cosCharacter 0 (0 : Dual Q) = 1 := by ext; simp
theorem cosChar_sq_add_sine_sq (ξ : Dual Q) : cosCharacter 0 ξ * cosCharacter 0 ξ + sine ξ * sine ξ = 1 := by ext; simp [← sq]

theorem cos_sub (a b : Angle) : (a - b).cos = a.cos * b.cos + a.sin * b.sin := by simp [sub_eq_add_neg, Real.Angle.cos_add]

theorem cosCharacter_mul (a b) (ξ η : Dual Q) : cosCharacter a ξ * cosCharacter b η = (2⁻¹ : ℝ) • (cosCharacter (a + b) (ξ + η) + cosCharacter (a - b) (ξ - η)) := by
  ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply, cosCharacter_apply, Dual.add_apply, Dual.sub_apply]
  rw [add_add_add_comm, ← add_sub_add_comm, cos_sub, Real.Angle.cos_add (a + ξ x), smul_eq_mul]; ring

variable (Q) in
def waves : Subalgebra ℝ C(Q, ℝ) := (Submodule.span ℝ {f | ∃ θ ξ, cosCharacter θ ξ = f}).toSubalgebra (Submodule.subset_span ⟨0, 0, cosCharacter_zero⟩) fun f g a b => by
  have := Submodule.mul_mem_mul a b
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨a, ξ, rfl⟩, _, ⟨b, η, rfl⟩, rfl⟩
  simp only [cosCharacter_mul]
  exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span ⟨_, _, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩))

theorem cosCharacter_mem (θ) (ξ : Dual Q) : cosCharacter θ ξ ∈ waves Q := Submodule.subset_span ⟨_, _, rfl⟩

@[elab_as_elim] theorem waves_induction {P : C(Q, ℝ) → Prop} {f} (m : f ∈ waves Q) (w : ∀ θ ξ, P (cosCharacter θ ξ)) (a : ∀ f g, P f → P g → P (f + g))
    (s : ∀ (c : ℝ) f, P f → P (c • f)) : P f :=
  Submodule.span_induction (p := fun f _ => P f) (by rintro _ ⟨θ, ξ, rfl⟩; exact w θ ξ) (by simpa using s 0 _ (w 0 0)) (fun f g _ _ => a f g) (fun c f _ => s c f) m

abbrev Meas (Q : Type*) [TopologicalSpace Q] := C(Q, ℝ) →L[ℝ] ℝ

section
omit [AddCommGroup Q]
variable {σ : C(Q, ℝ) →ₗ[ℝ] ℝ} {Z : Set Q} {C : ℝ} {f g : C(Q, ℝ)}

theorem Within.abs_le (h : Within σ Z C) {a} (p : 0 ≤ a) (b : ∀ x ∈ Z, |f x| ≤ a) : |σ f| ≤ a * C := by
  refine ge_of_tendsto ((continuous_id.mul continuous_const).continuousWithinAt (s := Ioi a)) (eventually_nhdsWithin_of_forall fun t l => ?_)
  have p : 0 < t := p.trans_lt l
  simpa [abs_of_pos p, inv_mul_le_iff₀ p] using h (t⁻¹ • f) fun x m => by simpa [abs_of_pos p, inv_mul_le_iff₀ p] using (b x m).trans (le_of_lt l)

theorem Within.apply_eq (h : Within σ Z C) (e : ∀ x ∈ Z, f x = g x) : σ f = σ g := by
  simpa [sub_eq_zero] using h.abs_le (f := f - g) le_rfl fun x m => by simp [e x m]

theorem Within.continuous (h : Within σ Z C) (c : IsCompact Z) : Continuous σ := by
  refine continuous_of_continuousAt_zero σ (Metric.tendsto_nhds.2 fun ε p => ?_)
  obtain ⟨t, a, b⟩ := exists_pos_mul_lt p C
  filter_upwards [ContinuousMap.eventually_mapsTo (f := (0 : C(Q, ℝ))) c Metric.isOpen_ball fun _ _ => Metric.mem_ball_self (x := 0) a] with f m
  simpa using (h.abs_le a.le fun x z => by simpa using le_of_lt (Metric.mem_ball.1 (m z))).trans_lt (mul_comm t C ▸ b)

open Classical in
def toMeas (σ : C(Q, ℝ) → ℝ) : Meas Q := if h : ∃ τ : Meas Q, ⇑τ = σ then h.choose else 0

theorem Within.toMeas (h : Within σ Z C) (c : IsCompact Z) (f) : toMeas σ f = σ f := by
  have : ∃ τ : Meas Q, ⇑τ = σ := ⟨⟨σ, h.continuous c⟩, rfl⟩
  simp only [Gap.toMeas, this, dite_true, this.choose_spec]

theorem exists_within (σ : Meas Q) : ∃ Z C, IsCompact Z ∧ Within σ.toLinearMap Z C := by
  obtain ⟨⟨Z, ε⟩, ⟨c, p⟩, h⟩ := (nhds_basis_uniformity' (Metric.uniformity_basis_dist_le.compactConvergenceUniformity (α := Q))).mem_iff.1
    (σ.continuous.tendsto 0 (Metric.closedBall_mem_nhds _ one_pos))
  have p : 0 < ε := p
  refine ⟨Z, 1 / ε, c, fun f b => (le_div_iff₀' p).2 ?_⟩
  simpa [abs_of_pos p] using @h (ε • f) fun x m => by simpa [abs_of_pos p, p] using b x m

theorem integrable_mul [MeasureSpace Q] [BorelSpace Q] [IsFiniteMeasureOnCompacts (volume : Measure Q)] (c : HasCompactSupport g) (f : C(Q, ℝ)) :
    Integrable fun x => g x * f x := (g.continuous.mul f.continuous).integrable_of_hasCompactSupport c.mul_right

end

variable [IsTopologicalAddGroup Q] {f g b : C(Q, ℝ)} {σ τ : Meas Q}

@[simp] theorem shift_apply (x y) (f : C(Q, ℝ)) : shift x f y = f (x + y) := rfl
@[simp] theorem shift_zero (f : C(Q, ℝ)) : shift 0 f = f := by ext; simp
theorem shift_cosChar (x θ) (ξ : Dual Q) : shift x (cosCharacter θ ξ) = cosCharacter (θ + ξ x) ξ := by ext; simp [add_assoc]
@[fun_prop] theorem continuous_shift (f : C(Q, ℝ)) : Continuous fun x => shift x f :=
  ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp continuous_add)

def turn (x : Q) (f : C(Q, ℝ)) : C(Q, ℝ) := ⟨fun y => f (x - y), by fun_prop⟩
@[simp] theorem turn_apply (x y) (f : C(Q, ℝ)) : turn x f y = f (x - y) := rfl
@[simp] theorem turn_turn (x) (f : C(Q, ℝ)) : turn x (turn x f) = f := by ext; simp

def IsEven (σ : Meas Q) : Prop := ∀ f, σ (turn 0 f) = σ f

theorem IsEven.apply_cosCharacter (h : IsEven σ) (θ ξ) : σ (cosCharacter θ ξ) = θ.cos * σ (cosCharacter 0 ξ) := by
  have : Gap.cosCharacter θ ξ + turn 0 (Gap.cosCharacter θ ξ) = (2 * θ.cos) • Gap.cosCharacter 0 ξ := by ext; simp [Real.Angle.cos_add]; ring
  have := congrArg σ this
  rw [map_add, h, map_smul, smul_eq_mul] at this; linarith

variable [LocallyCompactSpace Q]

theorem continuous_turn : Continuous fun p : C(Q, ℝ) × Q => turn p.2 p.1 :=
  ContinuousMap.continuous_of_continuous_uncurry _ (show Continuous fun p : (C(Q, ℝ) × Q) × Q => p.1.1 (p.1.2 - p.2) by fun_prop)

def conv (σ : Meas Q) : C(Q, ℝ) →L[ℝ] C(Q, ℝ) where
  toFun := ContinuousMap.curry ⟨_, σ.continuous.comp continuous_turn⟩
  map_add' f g := ContinuousMap.ext fun x => map_add σ (turn x f) (turn x g)
  map_smul' c f := ContinuousMap.ext fun x => map_smul σ c (turn x f)
  cont := map_continuous _

theorem conv_apply (σ : Meas Q) (f x) : conv σ f x = σ (turn x f) := rfl
theorem apply_eq_conv (σ : Meas Q) (f) : σ f = conv σ (turn 0 f) 0 := by simp [conv_apply]

theorem conv_cosChar (σ : Meas Q) (θ ξ) : conv σ (cosCharacter θ ξ) = σ (cosCharacter 0 ξ) • cosCharacter θ ξ + σ (sine ξ) • cosCharacter (θ - (Real.pi / 2 : ℝ)) ξ := by
  ext x
  have : turn x (cosCharacter θ ξ) = (θ + ξ x).cos • cosCharacter 0 ξ + (θ + ξ x).sin • sine ξ := by ext; simp [← add_sub_assoc, cos_sub]
  simp [conv_apply, this, sub_add_eq_add_sub, Real.Angle.cos_sub_pi_div_two, mul_comm]

theorem IsEven.conv (h : IsEven σ) (θ ξ) : conv σ (Gap.cosCharacter θ ξ) = σ (Gap.cosCharacter 0 ξ) • Gap.cosCharacter θ ξ := by
  rw [conv_cosChar, sine, h.apply_cosCharacter (-_)]; simp

theorem compact_conv (σ : Meas Q) (c : HasCompactSupport g) : HasCompactSupport (conv σ g) := by
  obtain ⟨Z, C, k, w⟩ := exists_within σ
  exact .intro ((IsCompact.prod c k).image continuous_add) fun x n => (w.apply_eq (f := turn x g) (g := 0) fun y m =>
    image_eq_zero_of_notMem_tsupport (f := g) fun h => n ⟨(_, _), ⟨h, m⟩, by simp⟩).trans (map_zero _)

section
variable [T2Space Q]

theorem exists_waves (f : C(Q, ℝ)) {Z} (c : IsCompact Z) {ε : ℝ} (p : 0 < ε) : ∃ g ∈ waves Q, ∀ x ∈ Z, |g x - f x| < ε := by
  refine ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints (fun x y n => ?_) f c p
  obtain ⟨ξ, e⟩ := exists_dual (sub_ne_zero.2 n)
  have := norm_pos_iff.2 e
  have := lt_of_lt_of_le (mul_pos (by positivity) (pow_pos this 2)) (norm_sq_le_cos (ξ (x - y)))
  exact ⟨_, ⟨_, cosCharacter_mem (-ξ y) ξ, rfl⟩, ne_of_lt (by simpa [neg_add_eq_sub] using this)⟩

theorem ext_waves {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E] {S T : C(Q, ℝ) →L[ℝ] E}
    (h : ∀ θ ξ, S (cosCharacter θ ξ) = T (cosCharacter θ ξ)) : S = T := by
  refine ContinuousLinearMap.ext_on (s := {f | ∃ θ ξ, cosCharacter θ ξ = f}) (fun f => ?_) fun _ ⟨θ, ξ, e⟩ => e ▸ h θ ξ
  exact (mem_closure_iff_nhds_basis (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity)).2 fun _ h => exists_waves f h.1 h.2

theorem conv_comm (σ τ : Meas Q) (f) : conv σ (conv τ f) = conv τ (conv σ f) := by
  refine DFunLike.congr_fun (ext_waves (S := conv σ ∘L conv τ) (T := conv τ ∘L conv σ) fun θ ξ => ?_) f
  simp only [ContinuousLinearMap.comp_apply, conv_cosChar, map_add, map_smul]; module

end

variable [MeasureSpace Q] [BorelSpace Q] [(volume : Measure Q).IsAddHaarMeasure]

def dens (g : C(Q, ℝ)) : Meas Q := toMeas fun f => ∫ x, g x * f x

theorem dens_apply (c : HasCompactSupport g) (f) : dens g f = ∫ x, g x * f x := by
  refine Within.toMeas (σ := ⟨⟨fun f => ∫ x, g x * f x, fun a b => by simp [mul_add, integral_add (integrable_mul c a) (integrable_mul c b)]⟩,
    fun a b => by simp [mul_left_comm _ a, integral_const_mul]⟩) (C := ∫ x, ‖g x‖) (fun f h => ?_) c f
  refine norm_integral_le_of_norm_le (f := fun x => g x * f x) (g.continuous.integrable_of_hasCompactSupport c).norm (.of_forall fun x => ?_)
  by_cases z : g x = 0
  · simp [z]
  · simpa [z] using h x (subset_tsupport _ z)

theorem dens_pos (c : HasCompactSupport g) (p : ∀ x, 0 ≤ g x * f x) {x} (n : g x * f x ≠ 0) : 0 < dens g f := by
  rw [dens_apply c]; exact (g.continuous.mul f.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero c.mul_right p n

theorem dens_mono {k : C(Q, ℝ)} (c : HasCompactSupport g) (d : HasCompactSupport b) (h : ∀ x, g x * f x ≤ b x * k x) : dens g f ≤ dens b k := by
  rw [dens_apply c, dens_apply d]; exact integral_mono (integrable_mul c f) (integrable_mul d k) h

theorem ext_dens (h : ∀ U ∈ 𝓝 (0 : Q), ∃ b : C(Q, ℝ), (HasCompactSupport b ∧ (∀ y, 0 ≤ b y) ∧ b 0 = 1 ∧ ∀ y ∉ U, b y = 0) ∧ dens b f = dens b g) : f 0 = g 0 := by
  by_contra n
  let k := (f 0 - g 0) • (f - g)
  have z : 0 < k 0 := mul_self_pos.2 (sub_ne_zero.2 n)
  obtain ⟨b, ⟨c, p, o, s⟩, e⟩ := h _ (k.continuous.continuousAt.eventually (lt_mem_nhds z))
  exact (dens_pos (f := k) (x := 0) c (fun y => (em (0 < k y)).elim (fun h => mul_nonneg (p y) h.le) fun h => by simp [s y h])
    (by simp [o, z.ne'])).ne' (by simp [k, e])

variable [(volume : Measure Q).Regular]

theorem even_dens (c : HasCompactSupport g) (e : ∀ x, g (-x) = g x) : IsEven (dens g) := fun f => by
  rw [dens_apply c, dens_apply c, ← integral_neg_eq_self]; simp [e]

theorem dens_comm (c : HasCompactSupport g) (d : HasCompactSupport b) : conv (dens g) b = conv (dens b) g := by
  ext x
  rw [conv_apply, conv_apply, dens_apply c, dens_apply d, ← integral_sub_left_eq_self _ _ x]; simp [mul_comm]

theorem conv_dens [T2Space Q] (σ : Meas Q) (c : HasCompactSupport g) (f) : conv (dens (conv σ g)) f = conv σ (conv (dens g) f) := by
  have : Dense {f : C(Q, ℝ) | HasCompactSupport f} := fun f =>
    (mem_closure_iff_nhds_basis (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity)).2 fun _ h => by
      obtain ⟨b, a, -, k, -⟩ := exists_continuous_one_zero_of_isCompact h.1 isClosed_empty (by simp)
      exact ⟨b * f, k.mul_right, fun x m => by simpa [a m] using h.2⟩
  refine this.induction (P := fun f => conv (dens (conv σ g)) f = conv σ (conv (dens g) f)) (fun f d => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) f
  rw [dens_comm (compact_conv σ c) d, conv_comm, dens_comm d c]

def EquicontinuousCharacters (S : Set (Dual Q)) : Prop := ∀ ε > 0, ∀ᶠ x in 𝓝 (0 : Q), ∀ ξ ∈ S, ‖ξ x‖ < ε

theorem EquicontinuousCharacters.mono {S T : Set (Dual Q)} (h : EquicontinuousCharacters T) (l : S ⊆ T) : EquicontinuousCharacters S := fun ε p => (h ε p).mono fun _ h ξ m => h ξ (l m)

variable (Q) in
def far : Filter (Dual Q) := .comk EquicontinuousCharacters (by simp [EquicontinuousCharacters]) (fun _ h _ => h.mono) fun _ a _ b ε p => ((a ε p).and (b ε p)).mono fun _ h ξ m => m.elim (h.1 ξ) (h.2 ξ)

theorem tendsto_far (c : HasCompactSupport g) : Tendsto (fun ξ => dens g (cosCharacter 0 ξ)) (far Q) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun δ d => mem_comk.2 fun ε p => ?_
  have k (x ξ) : |dens g (cosCharacter (ξ x) ξ) - dens g (cosCharacter 0 ξ)| ≤ ∫ y, |g (y - x) - g y| := by
    have i : Integrable g := g.continuous.integrable_of_hasCompactSupport c
    rw [dens_apply c, dens_apply c, ← integral_sub_right_eq_self _ x, ← integral_sub ((integrable_mul c _).comp_sub_right x) (integrable_mul c _)]
    refine norm_integral_le_of_norm_le (G := ℝ) ((i.comp_sub_right x).sub i).abs (.of_forall fun y => ?_)
    simpa [← sub_mul] using mul_le_of_le_one_right (abs_nonneg (g (y - x) - g y)) (Real.abs_cos_le_one (ξ y).toReal)
  have e := (tendsto_integral_shift volume c).eventually (gt_mem_nhds (by positivity : 0 < 2 / Real.pi ^ 2 * ε ^ 2 * δ))
  filter_upwards [e, (continuous_neg.tendsto' 0 0 neg_zero).eventually e] with x a b ξ m
  have m : δ ≤ |dens g (cosCharacter 0 ξ)| := by simpa using m
  by_contra! l
  have u : 2 / Real.pi ^ 2 * ε ^ 2 * δ ≤ |(1 - (ξ x).cos) * dens g (cosCharacter 0 ξ)| := by
    rw [abs_mul]; grw [l, norm_sq_le_cos, m, ← le_abs_self (1 - _)]
    exact le_trans (by positivity) (norm_sq_le_cos _)
  have v : cosCharacter (ξ x) ξ + cosCharacter (ξ (-x)) ξ = (2 * (ξ x).cos) • cosCharacter 0 ξ := by ext; simp [Real.Angle.cos_add]; ring
  have v := congrArg (dens g) v
  rw [map_add, map_smul, smul_eq_mul] at v
  have a := abs_lt.1 ((k x ξ).trans_lt a)
  have b := abs_lt.1 ((k (-x) ξ).trans_lt b)
  exact u.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)

end Grand.Ball.Gap
