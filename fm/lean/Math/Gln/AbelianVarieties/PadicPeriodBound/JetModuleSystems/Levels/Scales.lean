import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.ReadingTruncation

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)
open PeriodBoundJetGap (Fld)

def IsSmallAgainst (U : Filter ℕ) (f g : ℕ → ℕ) : Prop := ∀ a : ℕ, ∀ᶠ j in U, a * (f j + 1) ≤ g j
namespace IsSmallAgainst
variable {U : Filter ℕ} {f f' g g' : ℕ → ℕ}
theorem le (h : IsSmallAgainst U f g) (a) : ∀ᶠ j in U, a * f j ≤ g j := (h a).mono fun _ h => (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h
theorem lt (h : IsSmallAgainst U f g) : ∀ᶠ j in U, f j < g j := (h 1).mono fun _ h => by omega
theorem mono (h : IsSmallAgainst U f g) (l : ∀ᶠ j in U, f' j ≤ f j) (r : ∀ᶠ j in U, g j ≤ g' j) : IsSmallAgainst U f' g' := fun a => by
  filter_upwards [h a, l, r] with j h l r using ((Nat.mul_le_mul_left _ (Nat.succ_le_succ l)).trans h).trans r
theorem trans (h : IsSmallAgainst U f g) (h' : IsSmallAgainst U g g') : IsSmallAgainst U f g' := h.mono (.of_forall fun _ => le_rfl) (h'.lt.mono fun _ => le_of_lt)
theorem top (h : IsSmallAgainst U f g) : Tendsto g U atTop := tendsto_atTop.2 fun a => (h a).mono fun _ h => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h
theorem of_le (t : Tendsto g U atTop) (h : ∀ a, ∀ᶠ j in U, a * f j ≤ g j) : IsSmallAgainst U f g := fun a => by
  filter_upwards [h (2 * a), t.eventually_ge_atTop (2 * a)] with j h h'
  rw [mul_assoc] at h; rw [mul_add]; omega
theorem mul (h : IsSmallAgainst U f g) (l : ∀ᶠ j in U, f' j ≤ g' j ∧ 0 < g' j) : IsSmallAgainst U (fun j => f' j * f j) fun j => g' j * g j := fun a => by
  filter_upwards [h a, l] with j h l
  have := Nat.mul_le_mul_left (g' j) h
  have := Nat.mul_le_mul_left a (Nat.add_le_add (Nat.mul_le_mul_right (f j) l.1) l.2)
  nlinarith
theorem const (h : IsSmallAgainst U f g) (i : ℕ) : IsSmallAgainst U (fun j => i * f j) g := of_le h.top fun a => (h.le (a * i)).mono fun _ h => by rwa [← mul_assoc]
theorem add (h : IsSmallAgainst U f g) (h' : IsSmallAgainst U f' g) : IsSmallAgainst U (fun j => f j + f' j) g := of_le h.top fun a => by
  filter_upwards [h.le (2 * a), h'.le (2 * a)] with j h h'
  rw [mul_assoc] at h h'; rw [mul_add]; omega
theorem div (h : IsSmallAgainst U (fun j => (f j + 1) * g' j) g) (p : ∀ᶠ j in U, 0 < g' j) : IsSmallAgainst U f fun j => g j / g' j := fun a => by
  filter_upwards [h.le a, p] with j h p using (Nat.le_div_iff_mul_le p).2 (by rwa [mul_assoc])
theorem lim (h : IsSmallAgainst U f g) : Tendsto (fun j => (f j : ℝ) / g j) U (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a l => .of_forall fun j => l.trans_le (by positivity), fun a l => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt a⁻¹
  filter_upwards [h n, h.lt] with j h p
  rw [div_lt_iff₀ (Nat.cast_pos.2 (by omega))]
  have : (n : ℝ) * (f j + 1) ≤ g j := by exact_mod_cast h
  have e := mul_inv_cancel₀ l.ne'
  have : (0 : ℝ) ≤ f j := Nat.cast_nonneg _
  nlinarith [mul_lt_mul_of_pos_left hn l]
theorem real (h : IsSmallAgainst U f g) (C : ℝ) : ∀ᶠ j in U, C * f j ≤ g j := (h.le ⌈C⌉₊).mono fun j h =>
  (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _)).trans (by exact_mod_cast h)
theorem pow (t : Tendsto g U atTop) {i i' : ℕ} (h : i < i') : IsSmallAgainst U (g · ^ i) (g · ^ i') := fun a => by
  filter_upwards [t.eventually_ge_atTop (2 * a + 1)] with j p
  have := Nat.one_le_pow i _ (show 0 < g j by omega)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) h)
  rw [pow_succ]; nlinarith
end IsSmallAgainst

section
variable {b : Base} {V : Type} [Fintype V] {a a' a'' : MonomialBoxLevel b V}
theorem fit_of_dvd_or_small (h : ∀ v, (∀ᶠ j in (b.U : Filter ℕ), a.s j v ∣ a'.s j v) ∨ IsSmallAgainst b.U (a.s · v) (a'.s · v)) : Fit a a' := fun v => by
  have p : ∀ j, (0 : ℝ) < a'.s j v := fun j => Nat.cast_pos.2 (a'.pos j v)
  rcases h v with h | h
  · exact tendsto_const_nhds.congr' (h.mono fun j h => by beta_reduce; rw [Nat.mul_div_cancel' h, div_self (p j).ne'])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.lim.const_sub 1) tendsto_const_nhds (fun j => ?_) fun j => ?_
  · rw [one_sub_div (p j).ne']
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.2 ?_) (p j).le
    exact (Nat.cast_le.2 ((Nat.lt_mul_div_succ (a'.s j v) (a.pos j v)).le.trans_eq (mul_add_one _ _))).trans_eq (Nat.cast_add _ _)
  · exact (div_le_one (p j)).2 (by exact_mod_cast Nat.mul_div_le _ _)
theorem Times.fit_of_times {p} (h : Times p a a') : Fit a a' := fit_of_dvd_or_small fun v => .inl (h.mono fun _ h => h v ▸ Dvd.intro_left _ rfl)
theorem levelFit_refl : Fit a a := fit_of_dvd_or_small fun _ => .inl (.of_forall fun _ => dvd_rfl)
theorem Times.trans {p p'} (h : Times p a a') (h' : Times p' a' a'') : Times (p' * p) a a'' := by
  filter_upwards [h, h'] with j h h' v using by rw [h', h, Pi.mul_apply, mul_assoc]
theorem Fit.le (h : Fit a a') : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, a.s j v ≤ a'.s j v := eventually_all.2 fun v =>
  ((h v).eventually (lt_mem_nhds one_pos)).mono fun j h => by
    by_contra l; rw [Nat.div_eq_of_lt (not_le.1 l)] at h; simp at h
end

variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
namespace Cx
variable (c : Cx A T x)
theorem tendsto_logScale_atTop₂ : Tendsto c.lg c.UU atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp c.Q_top)
theorem tau_le_log_and_log_lt_tau_add_one : ∀ᶠ j in c.UU, (c.τ j : ℝ) ≤ c.lg j ∧ c.lg j < c.τ j + 1 :=
  c.num.mono fun j h => by rw [h.1]; exact ⟨Nat.floor_le (Real.log_natCast_nonneg _), Nat.lt_floor_add_one _⟩
theorem τ_top : Tendsto c.τ c.UU atTop := (tendsto_nat_floor_atTop.comp c.tendsto_logScale_atTop₂).congr' (c.num.mono fun _ h => h.1.symm)
theorem τ_pos : ∀ᶠ j in c.UU, 0 < c.τ j := c.τ_top.eventually_gt_atTop 0
theorem eventually_logScale_le : ∀ᶠ j in c.UU, c.lg j ≤ 2 * c.τ j := by
  filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.τ_pos] with j h p using by linarith [h.2, (Nat.one_le_cast (α := ℝ)).2 p]
theorem H₀_eq : ∀ᶠ j in c.UU, c.b.H₀ j = c.τ j ^ 2 := c.num.mono fun _ h => h.2.1
theorem H₀_sq : ∀ᶠ j in c.UU, c.b.H₀ j ^ 2 = (c.τ j ^ 4 : ℕ) := c.H₀_eq.mono fun _ h => by rw [h]; push_cast; ring
theorem C_pos : 0 < c.C := Nat.pos_of_ne_zero fun e => by
  obtain ⟨j, h, p⟩ := (c.num.and (c.Q_top.eventually_gt_atTop 0)).exists
  have := (h.2.2.2.2.2.2 _ (.inl rfl)).1
  rw [e] at this; simp at this; omega
theorem C_lt : 243 * c.C ≤ c.E := le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n := 3) (by omega) (show 5 ≤ _ by omega))) c.CE.1
theorem E_pos : 0 < c.E := by have := c.C_pos; have := c.C_lt; omega
theorem B_pos : 0 < c.B := by have := c.E_pos; have := c.CE.2; omega
theorem δ_pos : 0 < c.δ := by have := c.E_pos; have := c.B_pos; unfold δ; positivity
theorem δ_le : c.δ ≤ 1 / 2 := by
  rw [δ, div_le_iff₀ (Nat.cast_pos.2 c.B_pos)]
  have : (8 : ℝ) * c.E ≤ c.B := by exact_mod_cast c.CE.2
  linarith
theorem κ_le : ∀ᶠ j in c.UU, c.κ j ^ c.B ≤ c.Q j := c.num.mono fun _ h => h.2.2.1
theorem two_pow : ∀ᶠ j in c.UU, 2 ^ c.τ j ≤ c.Q j ∧ c.Q j ≤ 3 ^ (c.τ j + 1) := by
  filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.Q_top.eventually_gt_atTop 0] with j h p
  have e : (c.Q j : ℝ) = Real.exp (c.lg j) := (Real.exp_log (Nat.cast_pos.2 p)).symm
  constructor <;> rw [← Nat.cast_le (α := ℝ), e] <;> push_cast
  · exact (pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le (Real.exp_le_exp.2 h.1))
  · refine (Real.exp_le_exp.2 h.2.le).trans (le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _))
    rw [Real.exp_one_pow]; simp
theorem τ_Q (i : ℕ) : IsSmallAgainst c.UU (c.τ · ^ i) c.Q := .of_le c.Q_top fun a => by
  have := ((tendsto_pow_const_div_const_pow_of_one_lt i (one_lt_two (α := ℝ))).const_mul (a : ℝ)).eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp))
  filter_upwards [c.τ_top.eventually this, c.two_pow] with j h p
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h
  exact le_trans (by exact_mod_cast h.le) p.1
theorem τ_κ (i : ℕ) : IsSmallAgainst c.UU (c.τ · ^ i) c.κ := fun a => by
  filter_upwards [(c.τ_Q (i * c.B)).le ((2 * a) ^ c.B), c.num, c.τ_pos] with j h p q
  rw [pow_mul, ← mul_pow] at h
  have := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) (h.trans_lt p.2.2.2.1)
  have := Nat.mul_le_mul_left a (Nat.one_le_pow i _ q)
  nlinarith
theorem κ_top : Tendsto c.κ c.UU atTop := (c.τ_κ 0).top
theorem κ_pos : ∀ᶠ j in c.UU, 0 < c.κ j := c.κ_top.eventually_gt_atTop 0
theorem κτ_κ (i : ℕ) {r r' : ℕ} (h : r < r') : IsSmallAgainst c.UU (fun j => c.κ j ^ r * c.τ j ^ i) (c.κ · ^ r') :=
  ((c.τ_κ i).mul (c.κ_pos.mono fun _ p => ⟨le_rfl, pow_pos p r⟩)).mono (.of_forall fun _ => le_rfl) (c.κ_pos.mono fun _ p => Nat.pow_le_pow_right p h)
theorem κτ_Q (i : ℕ) {r : ℕ} (h : r < c.B) : IsSmallAgainst c.UU (fun j => c.κ j ^ r * c.τ j ^ i) c.Q := (c.κτ_κ i h).mono (.of_forall fun _ => le_rfl) c.κ_le
theorem Q_le : ∀ᶠ j in c.UU, c.Q j ≤ 2 ^ c.B * c.κ j ^ c.B := by
  filter_upwards [c.num, c.κ_pos] with j h p using h.2.2.2.1.le.trans (mul_pow 2 _ _ ▸ Nat.pow_le_pow_left (by omega) _)
theorem J_τ (i : ℕ) : IsSmallAgainst c.UU (fun j => (2 ^ c.J j) ^ i) c.τ := .of_le c.τ_top fun a => by
  have := ((tendsto_pow_const_div_const_pow_of_one_lt i (one_lt_two (α := ℝ))).const_mul (a : ℝ)).eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp))
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp c.J_top).eventually this, c.num] with j h p
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h
  exact le_trans (by exact_mod_cast h.le) p.2.2.2.2.1
theorem J_τ' (i : ℕ) : IsSmallAgainst c.UU (c.J · ^ i) c.τ := (c.J_τ i).mono (.of_forall fun _ => Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (.of_forall fun _ => le_rfl)
theorem ρ_top : Tendsto c.ρ c.UU atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))
theorem ρ_le (j) : c.ρ j ^ 200 ≤ c.τ j := by
  have := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg (c.τ j)) (1 / 200))) 200
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)] at this
  norm_num at this
  exact_mod_cast this
theorem ρ_τ {i : ℕ} (h : i < 200) : IsSmallAgainst c.UU (c.ρ · ^ i) c.τ := (IsSmallAgainst.pow c.ρ_top h).mono (.of_forall fun _ => le_rfl) (.of_forall c.ρ_le)
theorem D₁_top : Tendsto c.D₁ c.UU atTop := (IsSmallAgainst.pow c.τ_top c.C_pos).top
theorem D₁_a₀ {i : ℕ} (h : i < 2 * c.C) : IsSmallAgainst c.UU (fun j => c.τ j ^ i * c.D₁ j) c.a₀ := by
  simpa only [pow_add] using! IsSmallAgainst.pow c.τ_top (show i + c.C < 3 * c.C by omega)
theorem D_le (j) : c.τ j ^ 3 * c.D j ≤ c.Q j := Nat.mul_div_le _ _
theorem littleO_mul_tau_cube {f : ℕ → ℕ} (h : IsSmallAgainst c.UU (fun j => f j * c.τ j ^ 3) c.Q) : IsSmallAgainst c.UU f c.D :=
  .div (by simpa only [add_mul, one_mul] using h.add (c.τ_Q 3)) (c.τ_pos.mono fun _ p => pow_pos p _)
theorem κτ_D (i : ℕ) {r : ℕ} (h : r < c.B) : IsSmallAgainst c.UU (fun j => c.κ j ^ r * c.τ j ^ i) c.D := c.littleO_mul_tau_cube (by simpa only [pow_add, mul_assoc] using c.κτ_Q (i + 3) h)
theorem τ_D (i : ℕ) : IsSmallAgainst c.UU (c.τ · ^ i) c.D := by simpa using c.κτ_D i c.B_pos
theorem D_top : Tendsto c.D c.UU atTop := (c.τ_D 0).top
theorem D_Q {i : ℕ} (h : i < 3) : IsSmallAgainst c.UU (fun j => c.D j * c.τ j ^ i) c.Q :=
  ((IsSmallAgainst.pow c.τ_top h).mul ((c.D_top.eventually_gt_atTop 0).mono fun _ p => ⟨le_rfl, p⟩)).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => Nat.div_mul_le_self _ _)
theorem Q_le_D : ∀ᶠ j in c.UU, c.Q j ≤ 2 * c.τ j ^ 3 * c.D j := by
  filter_upwards [c.τ_pos, c.D_top.eventually_gt_atTop 0] with j p q
  have := Nat.lt_mul_div_succ (c.Q j) (pow_pos p 3)
  change _ < _ * (c.D j + 1) at this
  nlinarith [Nat.mul_le_mul_left (c.τ j ^ 3) q]
theorem sc_le (i j) : c.κ j ^ (i * c.E) * c.sc i j ≤ c.Q j := Nat.mul_div_le _ _
theorem littleO_scale {f : ℕ → ℕ} {i : ℕ} (l : i < 8) (h : IsSmallAgainst c.UU (fun j => f j * c.κ j ^ (i * c.E)) c.Q) : IsSmallAgainst c.UU f (c.sc i) :=
  .div (by simpa only [add_mul, one_mul, pow_zero, mul_one] using h.add (c.κτ_Q 0 ((Nat.mul_lt_mul_of_pos_right l c.E_pos).trans_le c.CE.2)))
    (c.κ_pos.mono fun _ p => pow_pos p _)
theorem κτ_sc (t : ℕ) {r i : ℕ} (l : i < 8) (h : r + i * c.E < c.B) : IsSmallAgainst c.UU (fun j => c.κ j ^ r * c.τ j ^ t) (c.sc i) :=
  c.littleO_scale l (by simpa only [pow_add, mul_right_comm] using c.κτ_Q t h)
theorem τ_sc (t : ℕ) {i : ℕ} (l : i < 8) : IsSmallAgainst c.UU (c.τ · ^ t) (c.sc i) := by
  simpa using c.κτ_sc t (r := 0) l (by simpa using (Nat.mul_lt_mul_of_pos_right l c.E_pos).trans_le c.CE.2)
theorem sc_top {i : ℕ} (l : i < 8) : Tendsto (c.sc i) c.UU atTop := (c.τ_sc 0 l).top
theorem sc_Q (t : ℕ) {r i : ℕ} (l : i < 8) (h : r < i * c.E) : IsSmallAgainst c.UU (fun j => c.sc i j * (c.κ j ^ r * c.τ j ^ t)) c.Q :=
  ((c.κτ_κ t h).mul (((c.sc_top l).eventually_gt_atTop 0).mono fun _ p => ⟨le_rfl, p⟩)).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => Nat.div_mul_le_self _ _)
theorem sc_sc (t : ℕ) {r i i' : ℕ} (l : i < 8) (h : r + i' * c.E < i * c.E) : IsSmallAgainst c.UU (fun j => c.sc i j * (c.κ j ^ r * c.τ j ^ t)) (c.sc i') :=
  c.littleO_scale ((lt_of_mul_lt_mul_right (a := c.E) (by omega) (Nat.zero_le _)).trans l) (by simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using c.sc_Q t l h)
theorem sc_D (t : ℕ) {r i : ℕ} (l : i < 8) (h : r < i * c.E) : IsSmallAgainst c.UU (fun j => c.sc i j * (c.κ j ^ r * c.τ j ^ t)) c.D :=
  c.littleO_mul_tau_cube (by simpa only [pow_add, mul_assoc] using c.sc_Q (t + 3) l h)
theorem μ_bd (s : Fin 4) : ∀ᶠ j in c.UU, c.Q j ^ (8 * k + 4 + ![0, k, 2 * k, 8 * k + 4] s) ≤ c.μ s j ∧ c.μ s j < l * c.Q j ^ (8 * k + 4 + ![0, k, 2 * k, 8 * k + 4] s) :=
  c.num.mono fun _ h => h.2.2.2.2.2.1 s
theorem μ_pos (s j) : 0 < c.μ s j := Nat.pos_of_dvd_of_pos (c.μ_dvd s j).1 (NeZero.pos _)
theorem N_bd : ∀ᶠ j in c.UU, c.Q j ^ (16 * k + 8) ≤ l ^ c.ν j ∧ l ^ c.ν j < l * c.Q j ^ (16 * k + 8) := (c.μ_bd 3).mono fun j h => by
  rw [(c.μ_dvd 0 j).2] at h; exact (show 8 * k + 4 + (8 * k + 4) = 16 * k + 8 by ring) ▸ h
theorem ν_le : ∀ᶠ j in c.UU, c.ν j ≤ (64 * k + 32) * c.τ j := by
  filter_upwards [c.N_bd, c.two_pow, c.τ_pos] with j h p q
  have l2 := c.prime.two_le
  have : c.Q j ≤ l ^ (4 * c.τ j) := p.2.trans ((Nat.pow_le_pow_left (show 3 ≤ l ^ 2 by nlinarith) _).trans (pow_mul l _ _ ▸ Nat.pow_le_pow_right (by omega) (by omega)))
  have := h.2.trans_le (Nat.mul_le_mul_left l (Nat.pow_le_pow_left this _))
  rw [← pow_mul, ← pow_succ', Nat.pow_lt_pow_iff_right l2] at this
  nlinarith
theorem ν_top : Tendsto c.ν c.UU atTop := tendsto_atTop.2 fun a => by
  filter_upwards [c.N_bd, c.Q_top.eventually_ge_atTop (l ^ a)] with j h p
  exact (Nat.pow_le_pow_iff_right c.prime.two_le).1 ((p.trans (Nat.le_self_pow (by omega) _)).trans h.1)

def IsAllowedSide (z : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, 0 < z j ∧ z j ≤ c.Q j ^ (4 * k + 4)
variable {c} {z v u z' v' u' p : ℕ → ℕ}
theorem sd_one : c.IsAllowedSide 1 := (c.Q_top.eventually_gt_atTop 0).mono fun _ p => ⟨one_pos, Nat.one_le_pow _ _ p⟩
theorem sd_of (h : ∀ᶠ j in c.UU, 0 < z j) (h' : IsSmallAgainst c.UU z c.Q) : c.IsAllowedSide z := by
  filter_upwards [h, h'.lt] with j h h' using ⟨h, h'.le.trans (Nat.le_self_pow (by omega) _)⟩
theorem level_scale_eventually_eq (hz : c.IsAllowedSide z) (hv : c.IsAllowedSide v) (hu : c.IsAllowedSide u) : ∀ᶠ j in c.UU, ∀ y, (c.lv z v u).s j y = y.elim (z j) (Sum.elim (fun _ => v j) fun _ => u j) := by
  filter_upwards [hz, hv, hu, c.top_eq] with j a b d e y
  rcases y with _ | y | y <;> simp only [lv, e, Option.elim, Sum.elim_inl, Sum.elim_inr] <;> omega
theorem level_scale_none_eventually_eq (hz : c.IsAllowedSide z) : ∀ᶠ j in c.UU, (c.lv z v u).s j none = z j := by
  filter_upwards [hz, c.top_eq] with j a e using by simp only [lv, e, Option.elim]; omega
theorem eventually_level_n_eq (hz : c.IsAllowedSide z) : ∀ᶠ j in c.UU, (c.lv z v u).n j = z j := (level_scale_none_eventually_eq hz).mono fun _ => congrArg _
theorem level_scale_le_top (j y) : (c.lv z v u).s j y ≤ c.top.s j y := max_le (c.top.pos j y) (min_le_right _ _)
theorem wide_level (hv : c.IsAllowedSide v) (h : ∀ᶠ j in c.UU, c.D₁ j ≤ z j) (h' : IsSmallAgainst c.UU z v) : Wide (c.lv z v u) := by
  have hz : c.IsAllowedSide z := by filter_upwards [hv, h, h'.lt, c.D₁_top.eventually_gt_atTop 0] with j a b d e using ⟨by omega, by omega⟩
  refine ⟨by filter_upwards [level_scale_none_eventually_eq (v := v) (u := u) hz, h] with j a b using ⟨a ▸ b, level_scale_le_top j⟩, fun i => h'.lim.congr' ?_⟩
  filter_upwards [eventually_level_n_eq (v := v) (u := u) hz, level_scale_eventually_eq hz hv hv] with j a b using congrArg₂ _ a.symm (congrArg _ (b (some (.inl i))).symm)
theorem times_level₂ (hz : c.IsAllowedSide z') (hv : c.IsAllowedSide v') (hu : c.IsAllowedSide u') (e : ∀ᶠ j in c.UU, z' j = p j * z j ∧ v' j = p j * v j ∧ u' j = p j * u j) :
    Times p (c.lv z v u) (c.lv z' v' u') := by
  have k : ∀ {z z' : ℕ → ℕ}, c.IsAllowedSide z' → (∀ᶠ j in c.UU, z' j = p j * z j) → c.IsAllowedSide z := fun h e => by
    filter_upwards [h, e] with j h e
    rw [e] at h
    exact ⟨Nat.pos_of_mul_pos_left h.1, (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h.1)).trans h.2⟩
  filter_upwards [level_scale_eventually_eq hz hv hu, level_scale_eventually_eq (k hz (e.mono fun _ e => e.1)) (k hv (e.mono fun _ e => e.2.1)) (k hu (e.mono fun _ e => e.2.2)), e] with j a b e y
  rw [a, b]; rcases y with _ | y | y; exacts [e.1, e.2.1, e.2.2]
def DvdOrSmall (c : Cx A T x) (z z' : ℕ → ℕ) : Prop := (∀ᶠ j in c.UU, z j ∣ z' j) ∨ (∀ᶠ j in c.UU, 0 < z j) ∧ IsSmallAgainst c.UU z z'
theorem DvdOrSmall.sd (h : c.DvdOrSmall z z') (s : c.IsAllowedSide z') : c.IsAllowedSide z := by
  rcases h with h | h
  · filter_upwards [h, s] with j h s using ⟨Nat.pos_of_dvd_of_pos h s.1, (Nat.le_of_dvd s.1 h).trans s.2⟩
  · filter_upwards [h.1, h.2.lt, s] with j a h s using ⟨a, h.le.trans s.2⟩
theorem fit_level (hz : c.IsAllowedSide z') (hv : c.IsAllowedSide v') (hu : c.IsAllowedSide u') (a : c.DvdOrSmall z z') (b : c.DvdOrSmall v v') (d : c.DvdOrSmall u u') : Fit (c.lv z v u) (c.lv z' v' u') := fit_of_dvd_or_small fun y => by
  have e := (level_scale_eventually_eq (a.sd hz) (b.sd hv) (d.sd hu)).mono fun _ e => e y
  have e' := (level_scale_eventually_eq hz hv hu).mono fun _ e => e y
  have : c.DvdOrSmall (fun j => y.elim (z j) (Sum.elim (fun _ => v j) fun _ => u j)) fun j => y.elim (z' j) (Sum.elim (fun _ => v' j) fun _ => u' j) := by
    rcases y with _ | y | y; exacts [a, b, d]
  exact this.imp (fun h => by filter_upwards [h, e, e'] with j h e e' using by rwa [e, e']) fun h => h.2.mono (e.mono fun _ => le_of_eq) (e'.mono fun _ => ge_of_eq)
def IsLevelFactor (c : Cx A T x) (p : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, 0 < p j ∧ p j ≤ c.Q j ^ (4 * k + 3)
theorem isLevelFactor_one : c.IsLevelFactor 1 := (c.Q_top.eventually_gt_atTop 0).mono fun _ p => ⟨one_pos, Nat.one_le_pow _ _ p⟩
theorem IsLevelFactor.sd (f : c.IsLevelFactor p) (h : ∀ᶠ j in c.UU, 0 < z j) (h' : IsSmallAgainst c.UU z c.Q) : c.IsAllowedSide fun j => p j * z j := by
  filter_upwards [f, h, h'.lt] with j f h h' using ⟨mul_pos f.1 h, Nat.mul_le_mul f.2 h'.le⟩
theorem D_pos : ∀ᶠ j in c.UU, 0 < c.D j := c.D_top.eventually_gt_atTop 0
theorem D₁_pos : ∀ᶠ j in c.UU, 0 < c.D₁ j := c.D₁_top.eventually_gt_atTop 0
theorem IsLevelFactor.sz (f : c.IsLevelFactor p) {i} (h : 0 < i) : c.IsAllowedSide fun j => p j * (i * c.D j) := f.sd (D_pos.mono fun _ => mul_pos h) (by simpa using (c.D_Q three_pos).const i)
theorem IsLevelFactor.sz₀ (f : c.IsLevelFactor p) : c.IsAllowedSide fun j => p j * c.D j := by simpa using f.sz one_pos
theorem IsLevelFactor.sv (f : c.IsLevelFactor p) : c.IsAllowedSide fun j => p j * (c.τ j * c.D j) :=
  f.sd ((c.τ_pos.and D_pos).mono fun _ h => mul_pos h.1 h.2) (by simpa [mul_comm] using c.D_Q (show 1 < 3 by omega))
theorem IsLevelFactor.su (f : c.IsLevelFactor p) : c.IsAllowedSide fun j => p j * c.sc 1 j :=
  f.sd ((c.sc_top (by omega)).eventually_gt_atTop 0) (by simpa using c.sc_Q 0 (r := 0) (show 1 < 8 by omega) (by simpa using c.E_pos))
theorem IsLevelFactor.zv (f : c.IsLevelFactor p) (i) : IsSmallAgainst c.UU (fun j => p j * (i * c.D j)) fun j => p j * (c.τ j * c.D j) := .mul (by
  simpa [mul_comm] using (((IsSmallAgainst.pow c.τ_top one_pos).const i).mul (D_pos.mono fun _ p => ⟨le_rfl, p⟩))) (f.mono fun _ f => ⟨le_rfl, f.1⟩)
theorem IsLevelFactor.D_le (f : c.IsLevelFactor p) {i} (h : 0 < i) : ∀ᶠ j in c.UU, c.D j ≤ p j * (i * c.D j) :=
  f.mono fun _ f => (Nat.le_mul_of_pos_left _ h).trans (Nat.le_mul_of_pos_left _ f.1)
theorem aD_s (f : c.IsLevelFactor p) {i} (h : 0 < i) : ∀ᶠ j in c.UU, ∀ y, (c.aD p i).s j y =
  y.elim (p j * (i * c.D j)) (Sum.elim (fun _ => p j * (c.τ j * c.D j)) fun _ => p j * c.sc 1 j) := level_scale_eventually_eq (f.sz h) f.sv f.su
theorem multipleLevel_scale_none (f : c.IsLevelFactor p) {i} (h : 0 < i) : ∀ᶠ j in c.UU, (c.aD p i).s j none = p j * (i * c.D j) := level_scale_none_eventually_eq (f.sz h)
theorem wide_multipleLevel (f : c.IsLevelFactor p) {i} (h : 0 < i) : Wide (c.aD p i) :=
  wide_level f.sv (by filter_upwards [f.D_le h, (c.τ_D c.C).lt] with j a b using b.le.trans a) (f.zv i)
theorem times_multipleLevel {p' q : ℕ → ℕ} (f : c.IsLevelFactor p') {i} (h : 0 < i) (e : ∀ᶠ j in c.UU, p' j = q j * p j) : Times q (c.aD p i) (c.aD p' i) :=
  times_level₂ (f.sz h) f.sv f.su (e.mono fun _ e => by simp only [e, mul_assoc, and_self])
theorem fit_multipleLevel {p' : ℕ → ℕ} (f : c.IsLevelFactor p') {i i'} (h : 0 < i') (d : i ∣ i') (e : ∀ᶠ j in c.UU, p j ∣ p' j) : Fit (c.aD p i) (c.aD p' i') :=
  fit_level (f.sz h) f.sv f.su (.inl (e.mono fun _ e => mul_dvd_mul e (mul_dvd_mul_right d _))) (.inl (e.mono fun _ e => mul_dvd_mul_right e _)) (.inl (e.mono fun _ e => mul_dvd_mul_right e _))
theorem ρD₁ {i} (h : i < 200) : IsSmallAgainst c.UU (c.ρ ^ i * c.D₁) c.D :=
  (c.τ_D (c.C + 1)).mono ((c.ρ_τ h).lt.mono fun _ h => pow_succ' (c.τ _) _ ▸ Nat.mul_le_mul_right _ h.le) (.of_forall fun _ => le_rfl)
theorem ρD₁_pos (i : ℕ) : ∀ᶠ j in c.UU, 0 < (c.ρ ^ i * c.D₁) j := ((c.ρ_top.eventually_gt_atTop 0).and D₁_pos).mono fun _ h => mul_pos (pow_pos h.1 _) h.2
theorem littleO_ratio_pow_mul_of_lt {i i'} (h : i < i') : IsSmallAgainst c.UU (c.ρ ^ i * c.D₁) (c.ρ ^ i' * c.D₁) := by
  rw [mul_comm, mul_comm (c.ρ ^ i')]; exact (IsSmallAgainst.pow c.ρ_top h).mul (D₁_pos.mono fun _ p => ⟨le_rfl, p⟩)
theorem D_Q' : IsSmallAgainst c.UU c.D c.Q := by simpa using c.D_Q three_pos
theorem sd_ρD₁ : c.IsAllowedSide (c.ρ * c.D₁) := by simpa using sd_of (ρD₁_pos 1) ((ρD₁ (c := c) (show 1 < 200 by omega)).trans D_Q')
theorem sd_D₁ : c.IsAllowedSide c.D₁ := sd_of D₁_pos (c.τ_Q _)
theorem a₁_s : ∀ᶠ j in c.UU, ∀ y, c.a₁.s j y = y.elim (c.D₁ j) (Sum.elim (fun _ => c.ρ j * c.D₁ j) fun _ => 1) := level_scale_eventually_eq sd_D₁ sd_ρD₁ sd_one
theorem a₁_none : ∀ᶠ j in c.UU, c.a₁.s j none = c.D₁ j := level_scale_none_eventually_eq sd_D₁
theorem a₁_aux (j y) : c.a₁.s j (some (.inr y)) = 1 := max_eq_left (min_le_left _ _)
theorem wide_a₁ : Wide c.a₁ := wide_level sd_ρD₁ (.of_forall fun _ => le_rfl) (by simpa using littleO_ratio_pow_mul_of_lt (c := c) one_pos)
theorem levelFit_first_level (f : c.IsLevelFactor p) {i} (h : 0 < i) : Fit c.a₁ (c.aD p i) :=
  fit_level (f.sz h) f.sv f.su (.inr ⟨D₁_pos, (c.τ_D _).mono (.of_forall fun _ => le_rfl) (f.D_le h)⟩) (.inr ⟨sd_ρD₁.mono fun _ h => h.1, by
    simpa using ((ρD₁ (show 1 < 200 by omega)).mono (.of_forall fun _ => le_rfl) (f.D_le h)).trans (f.zv i)⟩) (.inl (.of_forall fun _ => one_dvd _))

variable {w : Win c.F}
theorem mem_pr4 {X : ℕ} {p : Nat.Primes} : p ∈ pr4 X ↔ (X ≤ p.1 ∧ p.1 ≤ 2 * X) ∧ p.1 % 4 = 1 := by
  rw [pr4]; exact Finset.mem_subtype.trans (by simp)
theorem IsContextWindow.bd (h : c.IsContextWindow w) : ∀ᶠ j in c.UU, (c.Q j ≤ (w j).p.1 ∧ (w j).p.1 ≤ 2 * c.Q j) ∧ (w j).p.1 % 4 = 1 := h.mono fun _ => mem_pr4.1
theorem IsContextWindow.top (h : c.IsContextWindow w) : Tendsto (fun j => (w j).p.1) c.UU atTop := tendsto_atTop_mono' _ (h.bd.mono fun _ h => h.1.1) c.Q_top
theorem IsContextWindow.eventually_windowPower_bounds (h : c.IsContextWindow w) (r) : ∀ᶠ j in c.UU, c.Q j ^ r ≤ pw w r j ∧ pw w r j ≤ 2 ^ r * c.Q j ^ r ∧ pw w r j ≤ c.Q j ^ (r + 1) := by
  filter_upwards [h.bd, c.Q_top.eventually_ge_atTop (2 ^ r)] with j h q
  have := (Nat.pow_le_pow_left h.1.2 r).trans_eq (mul_pow _ _ _)
  exact ⟨Nat.pow_le_pow_left h.1.1 r, this, this.trans (pow_succ' (c.Q j) r ▸ Nat.mul_le_mul_right _ q)⟩
theorem IsContextWindow.fc (h : c.IsContextWindow w) {r} (l : r ≤ 4 * k + 2) : c.IsLevelFactor (pw w r) := by
  filter_upwards [h.eventually_windowPower_bounds r, c.Q_top.eventually_gt_atTop 0] with j h q using ⟨pow_pos (w j).p.2.pos _, h.2.2.trans (Nat.pow_le_pow_right q (by omega))⟩
theorem IsContextWindow.wt (h : c.IsContextWindow w) : ∀ᶠ j in c.UU, c.wt (pw w 1) j = pw w (2 * k - 1) j * c.sc 2 j ∧ c.wt (fun j => (w j).p.1) j = pw w (2 * k - 1) j * c.sc 2 j :=
  h.bd.mono fun j h => by simp only [Cx.wt, pw, pow_one, min_eq_left h.1.2, sc, and_self]
theorem IsContextWindow.wide_lo (h : c.IsContextWindow w) {i} (p : 0 < i) : Wide (lo w i) := wide_multipleLevel (h.fc (by omega)) p
theorem IsContextWindow.wide_hi (h : c.IsContextWindow w) : Wide (hi w) := wide_multipleLevel (h.fc (by omega)) one_pos
theorem IsContextWindow.times_lo (h : c.IsContextWindow w) {i} (p : 0 < i) : Times (pw w (2 * k - 1)) (c.aD 1 i) (lo w i) := times_multipleLevel (h.fc (by omega)) p (.of_forall fun _ => (mul_one _).symm)
theorem IsContextWindow.times_hi (h : c.IsContextWindow w) : Times (pw w 1) (lo w 1) (hi w) ∧ Times (pw w (2 * k)) (c.aD 1 1) (hi w) :=
  ⟨times_multipleLevel (h.fc (by omega)) one_pos (.of_forall fun _ => by have := c.pos; rw [← pow_add]; congr 1; omega), times_multipleLevel (h.fc (by omega)) one_pos (.of_forall fun _ => (mul_one _).symm)⟩
theorem IsContextWindow.l₀_none (h : c.IsContextWindow w) : ∀ᶠ j in c.UU, (l₀ w).s j none = pw w (2 * k - 1) j * c.D j := level_scale_none_eventually_eq (h.fc (by omega)).sz₀
theorem IsContextWindow.wide_l₀ (h : c.IsContextWindow w) : Wide (l₀ w) := have f := h.fc (r := 2 * k - 1) (by omega)
  wide_level f.sv (by filter_upwards [f.D_le one_pos, (c.τ_D c.C).lt] with j a b using b.le.trans (by simpa using a)) (by simpa using f.zv 1)
theorem levelFit_initial_of_dvd (f : c.IsLevelFactor p) {i} (h : 0 < i) (e : ∀ᶠ j in c.UU, pw w (2 * k - 1) j ∣ p j) : Fit (l₀ w) (c.aD p i) :=
  fit_level (f.sz h) f.sv f.su (.inl (e.mono fun _ e => mul_dvd_mul e (Dvd.intro_left _ rfl))) (.inl (e.mono fun _ e => mul_dvd_mul_right e _)) (.inl (.of_forall fun _ => one_dvd _))
theorem IsContextWindow.fit_lowLevel (h : c.IsContextWindow w) {i} (p : 0 < i) : Fit (l₀ w) (lo w i) ∧ Fit (lo w 1) (lo w i) :=
  ⟨levelFit_initial_of_dvd (h.fc (by omega)) p (.of_forall fun _ => dvd_rfl), fit_multipleLevel (h.fc (by omega)) p (one_dvd _) (.of_forall fun _ => dvd_rfl)⟩
theorem IsContextWindow.fit_highLevel (h : c.IsContextWindow w) : Fit (l₀ w) (hi w) ∧ Fit (lo w 1) (hi w) :=
  ⟨levelFit_initial_of_dvd (h.fc (by omega)) one_pos (.of_forall fun _ => pow_dvd_pow _ (by omega)), h.times_hi.1.fit_of_times⟩
theorem IsContextWindow.weight_littleO (h : c.IsContextWindow w) (t : ℕ) : IsSmallAgainst c.UU (fun j => c.wt (pw w 1) j * c.τ j ^ t) fun j => pw w (2 * k - 1) j * c.D j :=
  ((c.sc_D t (r := 0) (show 2 < 8 by omega) (by simpa using c.E_pos)).mul (.of_forall fun j => ⟨le_rfl, pow_pos (w j).p.2.pos _⟩)).mono
    (h.wt.mono fun _ e => by rw [e.1]; simp [mul_assoc]) (.of_forall fun _ => le_rfl)
theorem IsContextWindow.good {a} (h : c.IsContextWindow w) (f : Fit (l₀ w) a) (W : Wide a) : Good w a :=
  ⟨W, by filter_upwards [(h.weight_littleO c.C).lt, h.l₀_none, f.le] with j a b d using a.le.trans (b ▸ d none)⟩
theorem IsContextWindow.good_l₀ (h : c.IsContextWindow w) : Good w (l₀ w) := h.good levelFit_refl h.wide_l₀
end Cx

end JetModuleSystems.S
