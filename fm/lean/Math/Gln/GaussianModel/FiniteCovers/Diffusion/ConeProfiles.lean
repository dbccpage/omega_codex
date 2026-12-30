import Gln.GaussianModel.Foundations.CurveSquare.Energy
import Gln.GaussianModel.Foundations.Zeros.Primes
import Gln.GaussianModel.FiniteCovers.Diffusion.LevyKhintchine.Main

noncomputable section
namespace FiniteCoverTheory.Diffusion
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set

variable {Z : Flow} {r s t : ℝ} {σ θ ϑ : Z}

theorem abs_pos_le (σ : Z) : |Z.pos σ| ≤ dist σ 1 := by simpa using Z.abs_pos_sub_le σ 1

structure IsBump (r K : ℝ) (α : Z → ℝ) : Prop where
  nonneg (σ : Z) : 0 ≤ α σ
  near {σ : Z} : α σ ≠ 0 → dist σ 1 < r
  lipschitz (x y) : |α x - α y| ≤ K * dist x y

theorem IsBump.continuous {K} {α : Z → ℝ} (h : IsBump r K α) : Continuous α := (LipschitzWith.of_dist_le' h.lipschitz).continuous

theorem IsBump.profile {K} {α : Z → ℝ} (h : IsBump r K α) : IsProfile α :=
  .of_continuous h.continuous (.of_support_subset_isCompact (isCompact_closedBall 1 r) fun _ n => (h.near n).le) h.nonneg

theorem IsBump.isOpen {K} {α : Z → ℝ} (h : IsBump r K α) : IsOpenProfile α := .of_continuous h.profile h.continuous

def cone (t : ℝ) (σ : Z) : ℝ := max (2⁻¹ - 2 * t - dist σ 1) 0

theorem isBump_cone (t) : IsBump (2⁻¹ - 2 * t) 1 (cone (Z := Z) t) where
  nonneg _ := le_max_right ..
  near h := by contrapose! h; exact max_eq_right (by linarith)
  lipschitz x y := (abs_max_sub_max_le_abs ..).trans (by simpa [dist_comm x y] using abs_dist_sub_le y x 1)

theorem cone_anti : Antitone (cone (Z := Z)) := fun _ _ _ _ => max_le_max_right _ (by linarith)

theorem shift_cone_le (h : s + dist ϑ θ ≤ t) : Z.shift θ (cone t) (σ * ϑ) ≤ cone s σ := by
  have := dist_triangle_left σ 1 (σ * ϑ * θ⁻¹)
  rw [← dist_mul_right _ σ θ, inv_mul_cancel_right, dist_mul_left] at this
  exact max_le_max_right _ (by linarith [dist_nonneg (x := ϑ) (y := θ)])

theorem cone_add_le (p : 0 ≤ s) (l : s ≤ t) (h : cone t σ ≠ 0) : cone t σ + (Z.exp σ)⁻¹ * (t - s) ≤ cone s σ := by
  have n := (isBump_cone t).near h
  have e : (Z.exp σ)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos <|
    le_trans (by linarith [abs_pos_le σ, neg_abs_le (Z.pos σ)]) (Real.add_one_le_exp _)
  rw [cone, max_eq_left (by linarith)]
  exact le_max_of_le_left (by nlinarith)

def plateau (r : ℝ) (σ : Z) : ℝ := min 1 (max (2 - dist σ 1 / r) 0)

theorem plateau_le : plateau r σ ≤ 1 := min_le_left ..

theorem plateau_eq (p : 0 < r) (l : dist σ 1 ≤ r) : plateau r σ = 1 :=
  min_eq_left (le_max_of_le_left (by linarith [(div_le_one p).2 l]))

theorem abs_min_sub_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by simpa using abs_min_sub_min_le_max c a c b

theorem isBump_plateau (p : 0 < r) : IsBump (2 * r) r⁻¹ (plateau (Z := Z) r) where
  nonneg _ := le_min zero_le_one (le_max_right ..)
  near {σ} h := by
    contrapose! h
    simp [plateau, (le_div_iff₀ p).2 h]
  lipschitz x y := by
    grw [plateau, plateau, abs_min_sub_le, abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos p,
      abs_dist_sub_le, dist_comm, inv_mul_eq_div]

theorem cone_sup (p : 0 ≤ s) (l : s ≤ t) : cone s ⊔ (2 * (t - s)) • plateau 2⁻¹ = cone (Z := Z) t + (2 * (t - s)) • plateau 2⁻¹ := by
  ext σ
  simp only [Pi.sup_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cone]
  obtain h | h := le_total (dist σ 1) 2⁻¹
  · rw [plateau_eq (by simp) h]; grind
  · have := mul_nonneg (by linarith : 0 ≤ 2 * (t - s)) ((isBump_plateau (r := 2⁻¹) (by simp)).nonneg σ)
    rwa [max_eq_right (b := 0) (by linarith), max_eq_right (b := 0) (by linarith), zero_add, max_eq_right_iff]

theorem mass_cone_le (p : 0 ≤ s) (l : s ≤ t) : mass (cone (Z := Z) s) ≤ mass (cone (Z := Z) t) + 2 * (t - s) * mass (plateau (Z := Z) 2⁻¹) := by
  have q := (isBump_plateau (Z := Z) (r := 2⁻¹) (by simp)).profile.smul (by linarith : 0 ≤ 2 * (t - s))
  rw [← mass_smul, ← mass_add (isBump_cone t).profile q]
  exact mass_mono (isBump_cone s).profile ((isBump_cone t).profile.add q) (cone_sup p l ▸ le_sup_left)

variable {L : Lin} [World L] {C : Square L Z} (F : Factor C)

def base (t : ℝ) : L.Sub Unit := F.K (cone t)

def moved (θ : Z) (t : ℝ) : L.Sub Unit := F.K (Z.shift θ (cone t))

def excess (θ : Z) (t : ℝ) : ℝ := exc (moved F θ t) (base F 0)

theorem moved_eq : moved F θ t = C.tr θ (base F t) := (F.tr_K (isBump_cone t).profile θ).symm

theorem base_mono : Monotone (base F) := fun s t l => F.K_anti (isBump_cone t).profile (isBump_cone s).profile (cone_anti l)

@[fun_prop] theorem continuous_moved (t) : Continuous (moved F · t) := by simp only [moved_eq]; exact C.continuous_tr (F.alg_K _)

theorem continuous_excess (t) : Continuous (excess F · t) := by unfold excess; fun_prop

def speed : ℝ := 2 * mass (plateau (Z := Z) 2⁻¹) / F.width

theorem speed_pos : 0 < speed F :=
  have b := isBump_plateau (Z := Z) (r := 2⁻¹) (by simp)
  div_pos (mul_pos two_pos (mass_pos (z := 1) b.profile b.continuous (by simp [plateau]))) F.width_pos

theorem rk_base_le (p : 0 ≤ s) (l : s ≤ t) : rk (base F t) - rk (base F s) ≤ speed F * (t - s) := by
  have h := F.width_mul_excess_kernel_le (isBump_cone t).profile (isBump_cone s).profile
  rw [sup_eq_right.2 (cone_anti l)] at h
  rw [← excess_of_ge₂ (base_mono F l), speed, div_mul_eq_mul_div, le_div_iff₀' F.width_pos]
  exact h.trans (by linarith [mass_cone_le (Z := Z) p l])

theorem excess_le_add (p : 0 ≤ t) : excess F θ t ≤ excess F θ 0 + speed F * t := by
  have : exc (moved F θ t) (moved F θ 0) = exc (base F t) (base F 0) := by
    rw [moved_eq, moved_eq]; exact PartialRankEmbedding.exc_apply_apply _ (F.alg_K _) (F.alg_K _)
  unfold excess
  linarith [excess_triangle₄ (moved F θ t) (moved F θ 0) (base F 0), excess_of_ge₂ (base_mono F p), rk_base_le F le_rfl p]

theorem excess_le (θ : Z) : excess F θ 0 ≤ speed F * dist θ 1 := by
  have : moved F θ 0 ≤ base F (dist θ 1) := F.K_anti (isBump_cone _).profile ((isBump_cone _).profile.shift θ) fun σ => by
    simpa [Flow.shift] using shift_cone_le (σ := σ * θ⁻¹) (ϑ := θ) (θ := 1) (zero_add _).le
  grw [excess, this, excess_of_ge₂ (base_mono F dist_nonneg), rk_base_le F le_rfl dist_nonneg, sub_zero]

theorem excess_pow_le (θ : Z) (k : ℕ) : excess F (θ ^ k) 0 ≤ k * excess F θ 0 := by
  induction k with
  | zero => simpa using excess_le F 1
  | succ k ih =>
    have a : C.Alg (base F 0) := F.alg_K _
    have : exc (moved F (θ ^ (k + 1)) 0) (moved F θ 0) = excess F (θ ^ k) 0 := by
      simp only [excess, moved_eq]; rw [pow_succ, ← C.tr_tr _ _ a, PartialRankEmbedding.exc_apply_apply _ (C.alg_tr _ a) a]
    grw [excess, excess_triangle₄ _ (moved F θ 0), this, ih, ← excess]; push_cast; linarith

theorem excess_pos (w : 2 * mass (cone (Z := Z) 0) ≤ F.width) (n : θ ≠ 1) : 0 < excess F θ 0 := by
  have b := isBump_cone (Z := Z) 0
  have p := b.profile
  have q := p.shift θ
  have c : Continuous (Z.shift θ (cone 0)) := b.continuous.comp (by fun_prop)
  have l := mass_pos (z := θ) ((q.sup p).sub p le_sup_right) ((c.sup b.continuous).sub b.continuous) (by simp [Flow.shift, cone, n])
  have e := mass_sup_add_inf q p
  have r := F.rk_K (q.sup p)
  have r' := F.rk_K q
  rw [mass_sub (q.sup p) p] at l
  rw [mass_shift] at e r'
  rw [F.K_sup q p, max_eq_left (by linarith [mass_nonneg (q.inf p)])] at r
  refine pos_of_mul_pos_right ?_ F.width_pos.le
  rw [excess, excess_eq_rank_sub_rank_inf₂, moved, base, mul_sub, r, r']; linarith [le_max_left (F.width - mass (cone (Z := Z) 0)) 0]

variable [Linear Z]

theorem le_excess (w : 2 * mass (cone (Z := Z) 0) ≤ F.width) : ∃ c > 0, ∀ θ : Z, dist θ 1 ≤ 2⁻¹ → c * dist θ 1 ≤ excess F θ 0 := by
  obtain ⟨c, p, h⟩ := ((isCompact_closedBall (1 : Z) 2⁻¹).diff (Metric.isOpen_ball (x := 1) (ε := 2⁻¹ / 4))).exists_forall_le'
    (continuous_excess F 0).continuousOn fun θ m => excess_pos F w fun e => m.2 (by simp [e])
  refine ⟨c, p, fun θ l => ?_⟩
  have z : 0 ≤ excess F θ 0 := exc_nonneg ..
  obtain rfl | n := eq_or_ne θ 1
  · simpa
  obtain ⟨k, a, b⟩ := exists_pow n l le_rfl
  grw [h _ ⟨(Cells.dist_pow_le θ k).trans a, b.not_gt⟩, excess_pow_le]; nlinarith

variable [C.Wide] [C.Subadditive] [C.Cancels] [C.Composes] {κ : Measure Z} {S : Zeros.Spectrum Z} (H : Cross.Solved C κ S)
include H

theorem exists_energy_le : ∃ c > 0, ∀ {r K} {α : Z → ℝ}, IsBump r K α → r ≤ 1 → C.E α ≤ c * K ^ 2 :=
  (lipschitz_le H.crosses H.gives 1).imp fun _ h => ⟨h.1, fun b l =>
    (h.2 _ _ b.nonneg (fun z n => (abs_pos_le z).trans ((b.near n).le.trans l)) b.lipschitz).2⟩

theorem IsBump.fin {K} {α : Z → ℝ} (b : IsBump r K α) : C.Fin α :=
  have ⟨_, _, h⟩ := lipschitz_le H.crosses H.gives r
  (h _ _ b.nonneg (fun z n => (abs_pos_le z).trans (b.near n).le) b.lipschitz).1

theorem bdl_coneBase (t) : Bdl (base F t) := F.bundle_kernel_of_finite ((isBump_cone t).fin H)

theorem ht_base_le [C.Flat] (w : mass (cone (Z := Z) 0) < F.width) {ε} (e : 0 < ε) : ∀ᶠ t in 𝓝[≥] 0, ht (base F t) ≤ ht (base F 0) + ε := by
  have f t : C.Fin (cone t) := (isBump_cone t).fin H
  have b : C.Fin (plateau 2⁻¹) := (isBump_plateau (by simp)).fin H
  set Θ : Z → ℝ := plateau 2⁻¹
  let ψ : Z → ℝ := cone 0
  let g (t : ℝ) := (F.width - mass ψ + 2 * t * mass Θ) * comass ψ +
    (√(C.E ψ + (2 * t) ^ 2 * C.E Θ + ((mass ψ + 2 * t * mass Θ) * (comass ψ + 2 * t * comass Θ) - mass ψ * comass ψ)) + √((2 * t) ^ 2 * C.E Θ)) ^ 2
  have zero : g 0 < F.width * (ht (base F 0) + ε) := by
    have := F.ht_K_T (f 0) w le_rfl
    rw [F.T_width, inf_top_eq] at this
    simpa [g, ψ, Real.sq_sqrt (f 0).nonneg, base, mul_add, this] using mul_pos F.width_pos e
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((by fun_prop : Continuous g).continuousAt.eventually_lt_const zero)] with t (p : 0 ≤ t) l
  refine le_of_mul_le_mul_left (le_trans ?_ (le_of_lt l)) F.width_pos
  obtain ⟨b', eb⟩ := b.smul (by linarith : 0 ≤ 2 * t)
  obtain ⟨-, i, k⟩ := (f 0).lattice b'
  have c := cone_sup (Z := Z) le_rfl p
  have m := mass_cone_le (Z := Z) le_rfl p
  rw [sub_zero] at c m
  have μ := mass_mono (f t).profile (f 0).profile (cone_anti p)
  have ν := comass_mono (f t).profile (f 0).profile (cone_anti p)
  have h := (F.bundle_kernel_inf_truncation (f t) le_rfl).2
  rw [F.T_width, inf_top_eq, max_eq_left (by linarith)] at h
  simp only [g, ψ, Θ] at *
  refine h.trans (add_le_add (mul_le_mul (by linarith) ν (comass_nonneg (f t).profile) (by linarith)) (Real.sqrt_le_iff.1 ?_).2)
  refine (sqrt_energy_le H.gives (f t) b').trans (add_le_add (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt eb.le))
  have x := mul_le_mul (mass_mono i.profile b'.profile inf_le_right) (comass_mono i.profile b'.profile inf_le_right)
    (comass_nonneg i.profile) (mass_nonneg b'.profile)
  have y := mul_le_mul (add_le_add μ le_rfl) (add_le_add ν le_rfl) (add_nonneg (comass_nonneg (f t).profile) (comass_nonneg b'.profile))
    (add_nonneg (mass_nonneg (f 0).profile) (mass_nonneg b'.profile))
  rw [c, mass_add (f t).profile b'.profile, comass_add (f t).profile b'.profile] at k
  simp only [mass_smul, comass_smul] at k x y
  change C.E _ ≤ _
  linarith [i.nonneg]

end FiniteCoverTheory.Diffusion
