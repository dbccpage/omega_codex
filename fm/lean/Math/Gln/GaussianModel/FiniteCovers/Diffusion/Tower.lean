import Gln.GaussianModel.FiniteCovers.Diffusion.ConeProfiles
import Gln.GaussianModel.FiniteCovers.Diffusion.CutoffProfiles

noncomputable section
namespace FiniteCoverTheory.Diffusion
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set

variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} (F G : Factor C) {α : Z → ℝ} {B : L.Sub Unit} {c h e s t ε : ℝ} {n : ℕ}

theorem exists_tower (m) {D K : ℕ → L.Sub Unit} (d : Monotone D) (k : Antitone K) (bd : ∀ i, Bdl (D i)) (bk : ∀ i, Bdl (K i)) :
    ∃ Y, Bdl Y ∧ (∀ X, Y ≤ X ↔ K m ≤ X ∧ ∀ i < m, D i ⊓ K i ≤ X) ∧
      ∑ i ∈ .range m, (ht (D i ⊓ K (i + 1)) - ht (D i ⊓ K i)) ≤ ht (K m) - ht Y := by
  induction m generalizing D K with
  | zero => exact ⟨K 0, bk 0, by simp⟩
  | succ m ih =>
    obtain ⟨Y, y, le, h⟩ := ih (D := fun i => D (i + 1)) (K := fun i => K (i + 1)) (fun _ _ _ => d (by omega)) (fun _ _ _ => k (by omega))
      (fun _ => bd _) fun _ => bk _
    have b := Bdl.inf (bd 0) (bk 0)
    have a : Y ≤ K 1 := (le _).2 ⟨k (by omega), fun _ _ => inf_le_right.trans (k (by omega))⟩
    have a' : D 0 ⊓ K 1 ≤ Y := by
      obtain ⟨u, v⟩ := (le Y).1 le_rfl
      obtain rfl | p := m.eq_zero_or_pos
      exacts [inf_le_right.trans u, (inf_le_inf_right _ (d (by omega))).trans (v 0 p)]
    have := ht_sup_add_inf b y
    rw [show D 0 ⊓ K 0 ⊓ Y = D 0 ⊓ K 1 from le_antisymm (inf_le_inf inf_le_left a) (le_inf (inf_le_inf_left _ (k (by omega))) a')] at this
    refine ⟨_, Bdl.sup b y, fun X => ?_, by rw [Finset.sum_range_succ', zero_add]; linarith⟩
    rw [sup_le_iff, le, Nat.forall_lt_succ_left, and_left_comm]

variable [C.Wide] [C.Flat]

theorem abs_ht_le (f : C.Fin α) (b : Bdl B) (o : G.Off B) (m : 2 * mass α ≤ G.width) (l : C.E α + mass α * comass α ≤ c) :
    |G.width * ht (G.Γ B ⊓ G.K α) - (h0 ⊥ B G.width * comass α + rk B * (C.E α - mass α * comass α))| ≤ 2 * c / G.width * ht B := by
  have s := isSubbundlePair_bot b
  have w := G.width_pos
  have ν := comass_nonneg f.profile
  have μ := mass_nonneg f.profile
  have p : 0 ≤ c := by nlinarith [f.nonneg]
  let g (x : ℝ) := max (x + G.width) 0 * comass α + (C.E α - mass α * comass α)
  have i : Integrable (fun x => max (x + G.width) 0 * comass α) (slopes ⊥ B) := ((integrable_slopes s).add (integrable_const _)).pos_part.mul_const _
  have j : Integrable g (slopes ⊥ B) := i.add (integrable_const _)
  have e : G.width * ht (G.Γ B ⊓ G.K α) = ∫ x, {x | mass α < x + G.width}.indicator g x ∂slopes ⊥ B := by
    have := G.ht_Γ_K f b le_rfl o
    rw [G.T_width, inf_top_eq] at this
    rw [this, ← integral_const_mul]
    refine integral_congr_ae (((slopesLe_iff_ae s).1 (slopesLe_bot B)).mono fun x n => ?_)
    simp only [indicator_apply, mem_ofPred_eq, g]; split_ifs with k
    · rw [G.ht_K_T f k (by linarith), max_eq_left (by linarith)]; ring
    · simp [G.K_inf_T_eq_bot f.profile (by linarith) (not_lt.1 k)]
  have e' : h0 ⊥ B G.width * comass α + rk B * (C.E α - mass α * comass α) = ∫ x, g x ∂slopes ⊥ B := by
    rw [integral_add i (integrable_const _), integral_mul_const, h0_eq_integral s]; simp [slopes_univ s, rk_bot]
  rw [e, e', ← integral_sub (j.indicator (by measurability)) j]
  refine (norm_integral_le_of_norm_le (G := ℝ) ((integrable_slopes s).neg.const_mul (2 * c / G.width))
    (((slopesLe_iff_ae s).1 (slopesLe_bot B)).mono fun x n => ?_)).trans (by rw [integral_const_mul, integral_neg', integral_slopes s]; simp)
  simp only [indicator_apply, mem_ofPred_eq, Pi.neg_apply]; split_ifs with k
  · rw [sub_self, norm_zero]; exact mul_nonneg (by positivity) (by linarith)
  · have a : max (x + G.width) 0 ≤ mass α := max_le (not_lt.1 k) μ
    refine le_trans (b := c) (abs_le.2 ?_) (by rw [div_mul_eq_mul_div, le_div_iff₀ w]; nlinarith)
    constructor <;> simp only [g] <;> nlinarith [f.nonneg, le_max_right (x + G.width) 0]

variable [C.Subadditive] [C.Cancels] [C.Composes] {κ : Measure Z} {S : Zeros.Spectrum Z} (H : Cross.Solved C κ S) (d : Disjoint F.sites G.sites)
include H d

omit [C.Flat] in
theorem term_le (o : IsOpenProfile α) (p : 0 ≤ s) (q : 0 ≤ t) (θ) :
    G.Γ (base F s) ⊓ G.K (cut α s) ≤ moved F θ (t + ε) ⊔ G.K ((Metric.ball θ ε).indicator (cut α t)) := by
  have m := measurableSet_ball (x := θ) (ε := ε)
  have a := (isOpen_cut o p).profile
  have b := (isOpen_cut o q).profile
  obtain l | l := le_total t s
  · exact inf_le_right.trans (le_sup_of_le_right (G.K_anti (b.indicator m) a ((indicator_le_self' fun z _ => b.nonneg z).trans (cut_mono l))))
  have c := (b.sub a (cut_mono l)).indicator m
  have k := (isBump_cone (Z := Z) (t + ε)).profile.shift θ
  refine le_trans (by simp [base]) ((Factor.triangle d (isBump_cone s).isOpen k c (fun σ ϑ => ?_) .zero a).trans
    (sup_le_sup (by simp [moved]) (G.K_anti (b.indicator m) (a.add c) fun z => ?_)))
  · by_cases i : ϑ ∈ Metric.ball θ ε
    swap; · simp [indicator_of_notMem i]
    have le := shift_cone_le (σ := σ) (add_le_add (le_refl t) (Metric.mem_ball.1 i).le)
    obtain z | z := eq_or_ne (cone t σ) 0
    · exact C.box_le le_rfl (z ▸ le) le_rfl (C.box_zero_left ..)
    have x := (inv_pos.2 (Z.exp_pos σ)).le
    refine C.box_le (cone_add_le p l z) le (mul_le_mul_of_nonneg_left ?_ x) (H.binomial ((isBump_cone t).nonneg σ) (mul_nonneg x (by linarith)))
    simp only [indicator_of_mem i, Pi.sub_apply, cut]; grind
  · by_cases i : z ∈ Metric.ball θ ε
    · simp [indicator_of_mem i]
    · simpa [indicator_of_notMem i] using a.nonneg z

theorem exists_subbundle [Linear Z] (o : IsOpenProfile α) (p : 0 ≤ h) (top : cut α h = α) (w : G.width = n) (m : 2 * mass α ≤ n)
    (fin : ∀ t ≥ 0, C.Fin (cut α t) ∧ C.E (cut α t) + mass (cut α t) * comass (cut α t) ≤ c) (low : ∀ t ∈ Icc 0 h, ht (base F t) ≤ e) :
    ∃ Y, Bdl Y ∧ G.K α ≤ Y ∧ G.Γ (base F 0) ≤ Y ∧ (∀ θ, ∀ t ≥ 0, ∀ ε, Y ≤ moved F θ (t + ε) ⊔ G.K ((Metric.ball θ ε).indicator (cut α t))) ∧
      n * ∑ i ∈ .range n, rk (base F ((i + 1 : ℕ) * (h / n))) * comass (cut α ((i + 1 : ℕ) * (h / n)) - cut α (i * (h / n))) ≤
        n * (ht (G.K α) - ht Y) + (e + speed F * h) * comass α + (2 + 4 * e) * c := by
  have pos : (0 : ℝ) < n := w ▸ G.width_pos
  let t (i : ℕ) := i * (h / n)
  have mono : Monotone t := fun _ _ _ => by simp only [t]; gcongr
  have z i : 0 ≤ t i := by positivity
  have last : t n = h := mul_div_cancel₀ _ pos.ne'
  have first : cut α (t 0) = 0 := funext fun σ => by simpa [t, cut] using o.nonneg σ
  have f i := (fin _ (z i)).1
  obtain ⟨Y, y, le, deg⟩ := exists_tower n (D := fun i => G.Γ (base F (t i))) (K := fun i => G.K (cut α (t i)))
    (fun _ _ l => G.Γ_mono (base_mono F (mono l))) (fun i j l => G.K_anti (f i).profile (f j).profile (cut_mono (mono l)))
    (fun _ => Neutral.bdl (G.neutral_Γ _)) fun i => G.bundle_kernel_of_finite (f i)
  simp only [last, top] at le deg
  obtain ⟨a, b⟩ := (le Y).1 le_rfl
  refine ⟨Y, y, a, ?_, fun θ s q ε => (le _).2 ⟨le_sup_of_le_right ?_, fun i _ => term_le F G H d o (z i) q θ⟩, ?_⟩
  · have := b 0 (mod_cast pos)
    rw [first] at this; simpa [t] using this
  · exact G.K_anti ((isOpen_cut o q).profile.indicator measurableSet_ball) o.profile
      ((indicator_le_self' fun z _ => (isOpen_cut o q).nonneg z).trans cut_le)
  let q (i) := C.E (cut α (t i)) - mass (cut α (t i)) * comass (cut α (t i))
  have bound i : |q i| ≤ c := abs_le.2 <| by
    constructor <;> simp only [q] <;> linarith [(fin _ (z i)).2, (f i).nonneg, mul_nonneg (mass_nonneg (f i).profile) (comass_nonneg (f i).profile)]
  have c0 := (abs_nonneg _).trans (bound 0)
  let u (i) := rk (base F (t i)) * (c - q i) + (e + speed F * h) * comass (cut α (t i)) + 2 * i * (2 * c / n * e)
  have step : ∀ i ∈ Finset.range n, n * (rk (base F (t (i + 1))) * comass (cut α (t (i + 1)) - cut α (t i))) ≤
      n * (ht (G.Γ (base F (t i)) ⊓ G.K (cut α (t (i + 1)))) - ht (G.Γ (base F (t i)) ⊓ G.K (cut α (t i)))) + (u (i + 1) - u i) := fun i l => by
    have k j := abs_le.1 <| abs_ht_le G (f j) (bdl_coneBase F H (t i)) (by unfold base; member)
      (by linarith [mass_mono (f j).profile o.profile cut_le]) (fin _ (z j)).2
    have l := low (t i) ⟨z i, last ▸ mono (Finset.mem_range_le l)⟩
    have r := mul_le_mul_of_nonneg_left (rk_base_le F (z i) (mono (i.le_add_right 1))) pos.le
    rw [show n * (speed F * (t (i + 1) - t i)) = speed F * h by simp only [t]; push_cast; field_simp; ring] at r
    rw [w] at k
    have a : n * rk (base F (t (i + 1))) ≤ h0 ⊥ (base F (t i)) n + (e + speed F * h) := by linarith [le_h0_bot (bdl_coneBase F H (t i)) le_rfl n]
    have a := mul_le_mul_of_nonneg_right a (sub_nonneg.2 (comass_mono (f i).profile (f _).profile (cut_mono (mono (i.le_add_right 1)))))
    have b := mul_le_mul_of_nonneg_right (rk_mono (base_mono F (mono (i.le_add_right 1)))) (sub_nonneg.2 (abs_le.1 (bound (i + 1))).2)
    rw [comass_sub (f _).profile (f _).profile]
    simp only [u, q, Nat.cast_add, Nat.cast_one] at b ⊢
    linarith [(k i).2, (k (i + 1)).1, mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2 * c / n)]
  have sum := Finset.sum_le_sum step
  rw [Finset.sum_add_distrib, Finset.sum_range_sub u, ← Finset.mul_sum, ← Finset.mul_sum] at sum
  have u0 : 0 ≤ u 0 := by simpa [u, first] using mul_nonneg (rk_nonneg (base F (t 0))) (sub_nonneg.2 (abs_le.1 (bound 0)).2)
  have un : u n ≤ (e + speed F * h) * comass α + (2 + 4 * e) * c := by
    simp only [u, last, top, show 2 * n * (2 * c / n * e) = 4 * e * c by field_simp; ring]
    nlinarith only [abs_le.1 (bound n), rk_le_one (base F h)]
  exact sum.trans (by linarith [mul_le_mul_of_nonneg_left deg pos.le])

end FiniteCoverTheory.Diffusion
