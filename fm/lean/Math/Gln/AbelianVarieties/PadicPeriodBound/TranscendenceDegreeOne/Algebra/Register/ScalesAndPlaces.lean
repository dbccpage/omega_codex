import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part11
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.SlowlyGrowingDepths

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable (c : Rc A 𝕂 k ℛ 𝒞)
theorem tendsto_logScale_atTop₃ : Tendsto c.lg c.UU atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp c.Q_top)
theorem tau_le_log_and_log_lt_tau_add_one : ∀ᶠ j in c.UU, (c.τ j : ℝ) ≤ c.lg j ∧ c.lg j < c.τ j + 1 :=
  c.num.mono fun j h => by rw [h.1]; exact ⟨Nat.floor_le (Real.log_natCast_nonneg _), Nat.lt_floor_add_one _⟩
theorem τ_top : Tendsto c.τ c.UU atTop := (tendsto_nat_floor_atTop.comp c.tendsto_logScale_atTop₃).congr' (c.num.mono fun _ h => h.1.symm)
theorem τ_pos : ∀ᶠ j in c.UU, 0 < c.τ j := c.τ_top.eventually_gt_atTop 0
theorem eventually_logScale_le₂ : ∀ᶠ j in c.UU, c.lg j ≤ 2 * c.τ j := by
  filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.τ_pos] with j h p using by linarith [h.2, (Nat.one_le_cast (α := ℝ)).2 p]
theorem H₀_eq : ∀ᶠ j in c.UU, c.b.H₀ j = c.τ j ^ c.h := c.num.mono fun _ h => h.2.1
theorem H₀_sq : ∀ᶠ j in c.UU, c.b.H₀ j ^ 2 = (c.τ j ^ (2 * c.h) : ℕ) := c.H₀_eq.mono fun _ h => by rw [h]; push_cast; ring
theorem H₀_ge : ∀ᶠ j in c.UU, (c.τ j : ℝ) ^ 2 ≤ c.b.H₀ j := (c.H₀_eq.and c.τ_pos).mono fun _ h => h.1 ▸ pow_le_pow_right₀ (Nat.one_le_cast.2 h.2) c.CE.2.2.1
theorem C_pos : 0 < c.C := c.CE.1
theorem E_pos : 0 < c.E := c.CE.2.1
theorem lam_ge : 4 * k + 2 ≤ c.lam := c.CE.2.2.2
theorem κ_le : ∀ᶠ j in c.UU, c.κ j ^ (8 * c.E) ≤ c.Q₀ j := c.num.mono fun _ h => h.2.2.1.1
theorem Q₀_le : ∀ᶠ j in c.UU, c.Q₀ j ≤ c.Q j := c.num.mono fun _ h => h.2.2.1.2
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
theorem κτ_Q₀ (i : ℕ) {r : ℕ} (h : r < 8 * c.E) : IsSmallAgainst c.UU (fun j => c.κ j ^ r * c.τ j ^ i) c.Q₀ := (c.κτ_κ i h).mono (.of_forall fun _ => le_rfl) c.κ_le
theorem Q_le : ∀ᶠ j in c.UU, c.Q j ≤ 2 ^ c.B * c.κ j ^ c.B := by
  filter_upwards [c.num, c.κ_pos] with j h p using h.2.2.2.1.le.trans (mul_pow 2 _ _ ▸ Nat.pow_le_pow_left (by omega) _)
theorem J_τ (i : ℕ) : IsSmallAgainst c.UU (fun j => (2 ^ c.J j) ^ i) c.τ := .of_le c.τ_top fun a => by
  have := ((tendsto_pow_const_div_const_pow_of_one_lt i (one_lt_two (α := ℝ))).const_mul (a : ℝ)).eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp))
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp c.J_top).eventually this, c.num] with j h p
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h
  exact le_trans (by exact_mod_cast h.le) p.2.2.2.2.1
theorem J_τ' (i : ℕ) : IsSmallAgainst c.UU (c.J · ^ i) c.τ := (c.J_τ i).mono (.of_forall fun _ => Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (.of_forall fun _ => le_rfl)
theorem D₁_top : Tendsto c.D₁ c.UU atTop := (IsSmallAgainst.pow c.τ_top c.C_pos).top
theorem D₁_a₀ {i : ℕ} (h : i < 2 * c.C) : IsSmallAgainst c.UU (fun j => c.τ j ^ i * c.D₁ j) c.a₀ := by
  simpa only [pow_add] using! IsSmallAgainst.pow c.τ_top (show i + c.C < 3 * c.C by omega)
def LevelNaturalBound (j : ℕ) : ℕ := c.Q j / c.τ j ^ 3
theorem littleO_mul_tau_cube {f : ℕ → ℕ} (h : IsSmallAgainst c.UU (fun j => f j * c.τ j ^ 3) c.Q) : IsSmallAgainst c.UU f c.LevelNaturalBound :=
  .div (by simpa only [add_mul, one_mul] using h.add (c.τ_Q 3)) (c.τ_pos.mono fun _ p => pow_pos p _)
theorem τ_D (i : ℕ) : IsSmallAgainst c.UU (c.τ · ^ i) c.LevelNaturalBound := c.littleO_mul_tau_cube (by simpa only [pow_add] using c.τ_Q (i + 3))
theorem D_top : Tendsto c.LevelNaturalBound c.UU atTop := (c.τ_D 0).top
theorem D_Q {i : ℕ} (h : i < 3) : IsSmallAgainst c.UU (fun j => c.LevelNaturalBound j * c.τ j ^ i) c.Q :=
  ((IsSmallAgainst.pow c.τ_top h).mul ((c.D_top.eventually_gt_atTop 0).mono fun _ p => ⟨le_rfl, p⟩)).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => Nat.div_mul_le_self _ _)
theorem sc_le (i j) : c.κ j ^ (i * c.E) * c.sc i j ≤ c.Q₀ j := Nat.mul_div_le _ _
theorem littleO_scale {f : ℕ → ℕ} {i : ℕ} (l : i < 8) (h : IsSmallAgainst c.UU (fun j => f j * c.κ j ^ (i * c.E)) c.Q₀) : IsSmallAgainst c.UU f (c.sc i) :=
  .div (by simpa only [add_mul, one_mul, pow_zero, mul_one] using h.add (c.κτ_Q₀ 0 ((Nat.mul_lt_mul_of_pos_right l c.E_pos).trans_le le_rfl)))
    (c.κ_pos.mono fun _ p => pow_pos p _)
theorem κτ_sc (t : ℕ) {r i : ℕ} (l : i < 8) (h : r + i * c.E < 8 * c.E) : IsSmallAgainst c.UU (fun j => c.κ j ^ r * c.τ j ^ t) (c.sc i) :=
  c.littleO_scale l (by simpa only [pow_add, mul_right_comm] using c.κτ_Q₀ t h)
theorem τ_sc (t : ℕ) {i : ℕ} (l : i < 8) : IsSmallAgainst c.UU (c.τ · ^ t) (c.sc i) := by
  simpa using c.κτ_sc t (r := 0) l (by simpa using (Nat.mul_lt_mul_of_pos_right l c.E_pos).trans_le le_rfl)
theorem sc_top {i : ℕ} (l : i < 8) : Tendsto (c.sc i) c.UU atTop := (c.τ_sc 0 l).top
theorem sc_Q₀ (t : ℕ) {r i : ℕ} (l : i < 8) (h : r < i * c.E) : IsSmallAgainst c.UU (fun j => c.sc i j * (c.κ j ^ r * c.τ j ^ t)) c.Q₀ :=
  ((c.κτ_κ t h).mul (((c.sc_top l).eventually_gt_atTop 0).mono fun _ p => ⟨le_rfl, p⟩)).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => Nat.div_mul_le_self _ _)
theorem sc_sc (t : ℕ) {r i i' : ℕ} (l : i < 8) (h : r + i' * c.E < i * c.E) : IsSmallAgainst c.UU (fun j => c.sc i j * (c.κ j ^ r * c.τ j ^ t)) (c.sc i') :=
  c.littleO_scale ((lt_of_mul_lt_mul_right (a := c.E) (by omega) (Nat.zero_le _)).trans l) (by simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using c.sc_Q₀ t l h)
theorem sc_Q (t : ℕ) {r i : ℕ} (l : i < 8) (h : r < i * c.E) : IsSmallAgainst c.UU (fun j => c.sc i j * (c.κ j ^ r * c.τ j ^ t)) c.Q :=
  (c.sc_Q₀ t l h).mono (.of_forall fun _ => le_rfl) c.Q₀_le
theorem sc_D (t : ℕ) {r i : ℕ} (l : i < 8) (h : r < i * c.E) : IsSmallAgainst c.UU (fun j => c.sc i j * (c.κ j ^ r * c.τ j ^ t)) c.LevelNaturalBound :=
  c.littleO_mul_tau_cube (by simpa only [pow_add, mul_assoc] using c.sc_Q (t + 3) l h)
theorem prQ : ∃ C' : ℕ, ∀ᶠ j in c.UU, U.PrimesInRange (c.Q j) (2 * c.Q j) (c.𝒬 j) ∧ c.Q j ≤ C' * Real.log (c.Q j) * (c.𝒬 j).card ∧
  Real.log (c.Q j) * (c.𝒬 j).card ≤ 4 * c.Q j := (c.pr _ (.inl rfl)).2
theorem prL : ∃ C' : ℕ, ∀ᶠ j in c.UU, U.PrimesInRange (c.Q j ^ c.lam) (2 * c.Q j ^ c.lam) (c.𝓛 j) ∧ (c.Q j ^ c.lam : ℕ) ≤ C' * Real.log (c.Q j ^ c.lam : ℕ) * (c.𝓛 j).card ∧
  Real.log (c.Q j ^ c.lam : ℕ) * (c.𝓛 j).card ≤ 4 * (c.Q j ^ c.lam : ℕ) := (c.pr _ (.inr rfl)).2
instance : c.most.NeBot := (c.pr _ (.inl rfl)).1
instance : c.mostP.NeBot := (c.pr _ (.inr rfl)).1
instance (X 𝒰) : CountableInterFilter (c.mo X 𝒰) := by unfold mo; infer_instance
abbrev hb (H : ℕ → ℕ) (j : ℕ) : ℝ := max (c.b.H₀ j ^ 2) (H j)
theorem heightBound_admissible (H : ℕ → ℕ) : Bud c.b (c.hb H) := fun _ => le_max_left _ _
theorem bd_eq (H : ℕ → ℕ) : ∀ᶠ j in c.UU, c.hb H j = (max (c.τ j ^ (2 * c.h)) (H j) : ℕ) := c.H₀_sq.mono fun j h => by rw [hb, h, Nat.cast_max]
theorem isClosed_boundCone (H ι) : IsClosed (c.BoundedElements₂ H ι) := c.g.toGlobalLocalConeSystem.closed _ _
theorem isCone_boundCone (H ι) : IsClosedUnderAddSmul (c.BoundedElements₂ H ι) := c.g.toGlobalLocalConeSystem.cn _ _ (c.heightBound_admissible H)
variable {c} {w : Win c.F} {H H' X : ℕ → ℕ} {𝒰 : ℕ → Finset Nat.Primes}
theorem D_pos : ∀ᶠ j in c.UU, 0 < c.LevelNaturalBound j := c.D_top.eventually_gt_atTop 0
theorem D₁_pos : ∀ᶠ j in c.UU, 0 < c.D₁ j := c.D₁_top.eventually_gt_atTop 0
theorem D_Q' : IsSmallAgainst c.UU c.LevelNaturalBound c.Q := by simpa using c.D_Q three_pos
theorem WindowInRange.bd (h : c.WindowInRange w) : ∀ᶠ j in c.UU, (c.Q j ≤ (w j).p.1 ∧ (w j).p.1 ≤ 2 * c.Q j) ∧ True := (h.and c.prQ.choose_spec).mono fun _ a => ⟨a.2.1 _ a.1, trivial⟩
theorem WindowInRange.top (h : c.WindowInRange w) : Tendsto (fun j => (w j).p.1) c.UU atTop := tendsto_atTop_mono' _ (h.bd.mono fun _ h => h.1.1) c.Q_top
theorem WindowInRange.eventually_windowPower_bounds₂ (h : c.WindowInRange w) (r) : ∀ᶠ j in c.UU, c.Q j ^ r ≤ pw w r j ∧ pw w r j ≤ 2 ^ r * c.Q j ^ r ∧ pw w r j ≤ c.Q j ^ (r + 1) := by
  filter_upwards [h.bd, c.Q_top.eventually_ge_atTop (2 ^ r)] with j h q
  have := (Nat.pow_le_pow_left h.1.2 r).trans_eq (mul_pow _ _ _)
  exact ⟨Nat.pow_le_pow_left h.1.1 r, this, this.trans (pow_succ' (c.Q j) r ▸ Nat.mul_le_mul_right _ q)⟩
theorem WindowInRange.wt (h : c.WindowInRange w) : ∀ᶠ j in c.UU, c.wt (pw w 1) j = pw w (2 * k - 1) j * c.sc 2 j ∧ c.wt (fun j => (w j).p.1) j = pw w (2 * k - 1) j * c.sc 2 j :=
  h.bd.mono fun j h => by simp only [Rc.wt, pw, pow_one, min_eq_left h.1.2, sc, and_self]
theorem WindowInRange.weight_littleO (h : c.WindowInRange w) (t : ℕ) : IsSmallAgainst c.UU (fun j => c.wt (pw w 1) j * c.τ j ^ t) fun j => pw w (2 * k - 1) j * c.LevelNaturalBound j :=
  ((c.sc_D t (r := 0) (show 2 < 8 by omega) (by simpa using c.E_pos)).mul (.of_forall fun j => ⟨le_rfl, pow_pos (w j).p.2.pos _⟩)).mono
    (h.wt.mono fun _ e => by rw [e.1]; simp [mul_assoc]) (.of_forall fun _ => le_rfl)
theorem boundCone_subset {G : ℕ → ℝ} (b : Bud c.b G) (C : ℝ) (h : ∀ᶠ j in c.UU, H j ≤ C * G j) (ι) : c.BoundedElements₂ H ι ⊆ c.g.toGlobalLocalConeSystem.K G ι :=
  c.g.toGlobalLocalConeSystem.mono _ _ _ (max C 1) (c.heightBound_admissible H) b (h.mono fun j h => have := zero_le_one.trans (Bud.nn b j)
    max_le ((b j).trans (le_mul_of_one_le_left this (le_max_right _ _))) (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) this)))
theorem boundedElements_mono (C : ℕ) (h : ∀ᶠ j in c.UU, H j ≤ C * H' j) (ι) : c.BoundedElements₂ H ι ⊆ c.BoundedElements₂ H' ι := boundCone_subset (c.heightBound_admissible H') C (h.mono fun _ h =>
  le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))) ι
theorem eventually_log_logScale_bounds₂ (c : Rc A 𝕂 k ℛ 𝒞) : ∀ᶠ j in c.UU, 0 < Real.log (c.lg j) ∧ Real.log (c.lg j) ≤ c.τ j := by
  filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.tendsto_logScale_atTop₃.eventually_gt_atTop 1] with j h p using ⟨Real.log_pos p, by linarith [Real.log_le_sub_one_of_pos (one_pos.trans p), h.2]⟩
theorem placeFilter_or_monomial_le {G : ℕ → ℝ} (C : ℝ) (h : ∀ᶠ j in c.UU, 0 ≤ G j ∧ G j * c.τ j ≤ C * X j) : c.mo X 𝒰 ≤ Most c.b c.F G := inf_le_left.trans (most_anti (C / 4) (by
  filter_upwards [h, c.eventually_log_logScale_bounds₂] with j h p
  refine ⟨h.1, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ p.1]
  linarith [mul_le_mul_of_nonneg_left p.2 h.1, h.2]))
theorem placeFilter_le_most_bound (C : ℕ) (q : ∀ᶠ j in c.UU, c.Q j ≤ X j) (h : ∀ᶠ j in c.UU, H j * c.τ j ≤ C * X j) : c.mo X 𝒰 ≤ Most c.b c.F (c.hb H) := placeFilter_or_monomial_le (C + 1 : ℕ) (by
  filter_upwards [h, q, c.bd_eq H, (c.τ_Q (2 * c.h + 1)).lt] with j h q e p
  rw [e]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  norm_cast
  rw [← Nat.mul_max_mul_right, ← pow_succ, add_mul]; omega)
theorem most_le (C : ℕ) (h : ∀ᶠ j in c.UU, H j ≤ C * c.LevelNaturalBound j) : c.most ≤ Most c.b c.F (c.hb H) := placeFilter_le_most_bound C (.of_forall fun _ => le_rfl) (by
  filter_upwards [h, (c.D_Q (show 1 < 3 by omega)).lt] with j h p
  rw [pow_one] at p
  exact (Nat.mul_le_mul_right _ h).trans (mul_assoc C _ _ ▸ Nat.mul_le_mul_left _ p.le))
theorem mostP_le (h : ∀ᶠ j in c.UU, H j ≤ c.Q j ^ (4 * k + 1)) : c.mostP ≤ Most c.b c.F (c.hb H) := placeFilter_le_most_bound 1 (.of_forall fun _ => Nat.le_self_pow (by have := c.lam_ge; omega) _) (by
  filter_upwards [h, (c.τ_Q 1).lt] with j h p
  rw [pow_one] at p
  rw [one_mul]; exact (Nat.mul_le_mul h p.le).trans (Nat.pow_le_pow_right (n := c.Q j) (i := 4 * k + 2) (by omega) c.lam_ge))
theorem eventually_window_prime_mem : ∀ᶠ v in c.mo X 𝒰, ∀ᶠ j in c.UU, (v j).p ∈ 𝒰 j := mem_inf_of_right (mem_principal_self _)
theorem most_in : ∀ᶠ v in c.most, c.WindowInRange v := eventually_window_prime_mem
theorem red_iso (h : c.mo X 𝒰 ≤ Most c.b c.F (c.hb H)) {ι} {y y'} (a : y ∈ c.BoundedElements₂ H ι) (a' : y' ∈ c.BoundedElements₂ H ι) : ∀ᶠ v in c.mo X 𝒰, dist (c.red v y) (c.red v y') = dist y y' :=
  h (c.g.toGlobalLocalConeSystem.red_iso _ _ (c.heightBound_admissible H) _ a _ a')
theorem eq_of_red [(c.mo X 𝒰).NeBot] (h : c.mo X 𝒰 ≤ Most c.b c.F (c.hb H)) {ι} {y y'} (a : y ∈ c.BoundedElements₂ H ι) (a' : y' ∈ c.BoundedElements₂ H ι) (e : ∀ᶠ v in c.mo X 𝒰, c.red v y = c.red v y') : y = y' := by
  obtain ⟨v, d, e⟩ := ((red_iso h a a').and e).exists
  rwa [e, dist_self, eq_comm, dist_eq_zero] at d

abbrev l : ℕ := 1
theorem μ_LP : ∀ᶠ j in c.UU, ∀ s, c.LP 2 j ≤ c.μ s j ∧ c.μ s j ≤ l * c.LP 4 j := c.num.mono fun _ h s => by simpa using h.2.2.2.2.2 s
theorem inP : ∀ᶠ P in c.mostP, ∀ᶠ j in c.UU, c.LP 1 j ≤ (P j).p.1 ∧ (P j).p.1 ≤ 2 * c.LP 1 j :=
  eventually_window_prime_mem.mono fun _ h => (h.and c.prL.choose_spec).mono fun _ a => by simpa only [LP, one_mul] using a.2.1 _ a.1
end Rc

end TranscendenceDegreeOne.E
