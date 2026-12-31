import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.SparseZeroCellAtoms
import Gln.GaussianModel.AllRanks.EntryTimes.SharpPlaces

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Set Real
open BallForms (gauss)
open scoped SchwartzMap

variable {n : ℕ} {c : Chain n} {N : Window} {r τ w : ℝ} {d : ℕ} {f : 𝓢(Euc (Fin n), ℝ)} {u : Fin n → 𝔸} {x : N.Point n}

theorem exists_lipschitz (f : 𝓢(Euc (Fin n), ℝ)) : ∃ L > 0, ∀ u v, |f u - f v| ≤ L * ‖u - v‖ :=
  ⟨SchwartzMap.seminorm ℝ 0 1 f + 1, by positivity, fun _ _ => convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun _ _ => f.differentiableAt)
    (fun a _ => by grw [← norm_iteratedFDeriv_one, SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ]; simp) trivial trivial⟩

theorem integrable_gauss (f : 𝓢(Euc (Fin n), ℝ)) {g : Euc (Fin n) → Euc (Fin n)} (hg : Continuous g) (q) : Integrable (fun v => f (g v)) (gauss q) :=
  integrable_of_abs_le (by fun_prop) fun _ => f.norm_le_seminorm ℝ _

theorem IsBump.mean_le_one (h : IsBump w f) (g : Euc (Fin n) → Euc (Fin n)) (q) : ∫ v, f (g v) ∂gauss q ≤ 1 :=
  (integral_mono_of_nonneg (.of_forall fun _ => h.nonneg _) (integrable_const 1) (.of_forall fun _ => h.le_one _)).trans (by simp)

theorem exists_mean_sub_le (f : 𝓢(Euc (Fin n), ℝ)) : ∃ C > 0, ∀ {q : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}, q.PosSemidef → 0 ≤ s →
    |∫ v, f (s • v) ∂gauss q - f 0| ≤ C * (s * √q.trace) := by
  obtain ⟨L, hL, lip⟩ := exists_lipschitz f
  obtain ⟨C, hC, H⟩ := exists_abs_integral_le n 1
  refine ⟨L * C, by positivity, fun {q s} h hs => ?_⟩
  have := H (f := fun v => f (s • v) - f 0) (K := L * s) h (by positivity) fun v => by
    simpa [norm_smul, abs_of_nonneg hs, mul_assoc] using lip (s • v) 0
  rw [integral_sub (integrable_gauss _ (by fun_prop) q) (integrable_const _), integral_const, probReal_univ, one_smul] at this
  exact this.trans_eq (by ring)

variable (n) in
theorem exists_one_sub_le : ∃ C > 0, ∀ {q : Matrix (Fin n) (Fin n) ℝ} {w : ℝ}, q.PosSemidef → 0 < w →
    1 - ∫ v, round _ w v ∂gauss q ≤ C * (√q.trace / w) := by
  obtain ⟨C, hC, H⟩ := exists_mean_sub_le (round (Euc (Fin n)) 1)
  refine ⟨C, hC, fun {q w} h hw => ?_⟩
  simpa only [round_apply hw.ne', (isBump_round one_pos).zero, div_eq_inv_mul] using (abs_sub_le_iff.1 (H h (inv_pos.2 hw).le)).2

variable (n) in
theorem exists_le_G_gap : ∃ C > 0, ∀ {c : Chain n} (B : Blurred c) {M} [NeZero M] {w f u τ k g T} (K), IsBump w f → spread c τ ≤ w →
    B.Apart τ M w 1 → 1 ≤ k → (∀ t, B.Far τ M w k u t) → HasTotal g 1 T → (∀ r ≤ τ, g r ≤ ∫ v, f v ∂gauss (blur c r) + K * exp ((r - τ) / c.z)) →
    (∀ r > τ, g r ≤ K * exp ((τ - r) / c.z)) → T ≤ c.G (gap f M u) + (K + C / k) * (2 * c.z) := by
  obtain ⟨C, hC, H⟩ := exists_tail n
  refine ⟨C, hC, fun {c} B M _ w f u τ k g T K h sp ap hk far hg before after => ?_⟩
  have z : bump f M u 0 = 0 := by_contra fun ne => by
    have := (h.lives M u).near ne
    obtain l | l := far 0 (by simpa using (h.lives M u).mem ne)
    · linarith [B.size_zero τ]
    · rw [map_zero] at l; nlinarith [h.pos]
  refine (hg.le (τ := τ) (K := K + C / k) (hasTotal_gap c 1 h z) B.z_pos (fun r l => ?_) fun r l => ?_).trans (by linarith [tailPart_gap_nonneg (c := c) h M u])
  · have := le_of_abs_le (H B ∅ h.pos (h.lives M u) sp ap hk (fun t _ => far t) l)
    rw [gap_eq, map_sub]
    linarith [before r l, B.zero_le_mass (M := M) h r, Finset.sum_empty (f := B.share r (bump f M u))]
  · grw [after r l, ← mass_gap_nonneg h, zero_add, ← le_add_of_nonneg_right (by positivity)]

variable (n) in
theorem exists_G_gap_le : ∃ C > 0, ∀ {c : Chain n} (B : Blurred c) {M : ℕ} [NeZero M] {w ν : ℝ} {f u τ τ' k g T} (K), Sparse c ν → IsBump w f → w ≤ M →
    spread c τ ≤ w → B.Apart τ M w k → 1 ≤ k → τ ≤ τ' → Steady c τ' u → bump f M u 0 = 0 → HasTotal g 1 T →
    (∀ r ≤ τ, ∫ v, f v ∂gauss (blur c r) ≤ g r + K * exp ((r - τ) / c.z)) →
    (∀ r > τ, min 1 (exp ((τ' - r) / c.z)) * (π * n * ∫ v, f v ∂gauss (blur c r)) ≤ g r + K * exp ((τ - r) / c.z)) →
    c.G (gap f M u) ≤ T + (K + C / k) * (2 * c.z) + π * n * (w / M * ν) * (τ' - τ + 2 * c.z) := by
  obtain ⟨C, hC, H⟩ := exists_tail n
  refine ⟨C, hC, fun {c} B M _ w ν f u τ τ' k g T K S h wM sp ap hk le st z hg before after => ?_⟩
  have T := hasTotal_gap c 1 h z
  have := h.pos
  have := S.one_le
  rw [tailPart_gap_eq_zero_of_mem_core st.mem_core, sub_zero] at T
  refine T.le_add hg B.z_pos le (by positivity) (fun r l => ?_) fun r l => ?_
  · have := le_of_abs_le (H B {0} h.pos (h.lives M 0) sp (ap.one h.pos hk) hk (fun t m => ap t (by simpa using m)) l)
    rw [Finset.sum_singleton, B.share_zero, smear_bump] at this
    rw [gap_eq, map_sub]
    linarith [before r l, mass_bump_nonneg (c := c) (M := M) h 1 r u]
  have h₁ := le_of_abs_le (S.le r h.pos wM (h.lives M 0))
  rw [smear_bump, sub_le_iff_le_add] at h₁
  have h₂ : c.mass 1 r (gap f M u) ≤ min 1 (exp ((τ' - r) / c.z)) * (π * n * c.mass 1 r (bump f M 0)) := by
    have p := mass_bump_nonneg (c := c) (M := M) h 1 r
    have := p 0
    obtain l | l := le_total 1 (exp ((τ' - r) / c.z))
    · grw [min_eq_left l, gap_eq, map_sub, ← Nat.one_le_iff_ne_zero.2 c.dim_ne_zero, ← two_le_pi, ← p u]
      push_cast
      linarith
    · grw [min_eq_right l, st.le M r h, pow_le_of_le_one (exp_nonneg _) l two_ne_zero]
      linarith
  grw [h₂, h₁]
  linarith [after r l, show 0 ≤ C / k * exp ((τ - r) / c.z) by positivity]

namespace Atoms.Lift

variable {A : Atoms c N} (L : A.Lift) {a : A}

theorem size_emb (ne : a ≠ 0) (τ) : L.size τ (L.emb a) = exp ((A.time a - τ) / c.z) := by
  rw [Blurred.size, L.norm_root ne, ← exp_add]; ring_nf

theorem far (m : A.Misses τ (2 * w) x) (e : real u = x.1) (h : N.InCell (finite u) x.2) (d) {t} (ne : t ≠ 0) : L.Far τ (d * N.mod) w 1 u t := by
  intro mem
  obtain ⟨a, rfl⟩ := L.surj (inCell_of_sub h mem).mem
  have z : a ≠ 0 := ne_zero_of_map ne
  rw [L.size_emb z, L.real_eq, e, one_mul]
  exact (le_total _ _).imp_left fun l =>
    one_le_exp (div_nonneg (sub_nonneg.2 (m a z ⟨(L.inCell a).unique (inCell_of_sub h mem), l⟩)) c.z_nonneg)

theorem apart (m : A.Misses τ (2 * w) 0) (hd : d ≠ 0) : L.Apart τ (d * N.mod) w d := by
  intro t ne mem
  obtain ⟨t, rfl⟩ : ∃ t', d • t' = t := ⟨(d : ℚ)⁻¹ • t, by simp [← Nat.cast_smul_eq_nsmul ℚ, hd]⟩
  have := L.far m (u := 0) rfl (N.inCell_zero.2 (by simp)) 1 (right_ne_zero_of_smul ne)
  simp only [Blurred.Far, map_zero, sub_zero, map_nsmul, L.size_nsmul, one_mul] at this mem ⊢
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (by simpa), Nat.cast_mul, inv_mul_cancel_left₀ (by simpa)] at mem
  rw [RCLike.norm_nsmul ℝ, nsmul_eq_mul]
  exact (this mem).imp (le_mul_of_one_le_right d.cast_nonneg) fun l => by gcongr

end Atoms.Lift

variable (n) in
theorem exists_le_G_round : ∃ C > 0, ∀ {c : Chain n} (B : Blurred c) {M} [NeZero M] {w u τ}, 0 < w → spread c τ ≤ w → B.Apart τ M w 1 →
    (∀ t, B.Far τ M w 1 u t) → τ - C * c.z ≤ c.G (gap (round _ w) M u) := by
  obtain ⟨C, hC, H⟩ := exists_le_G_gap n
  obtain ⟨K, hK, one⟩ := exists_one_sub_le n
  refine ⟨(K + C) * 2, by positivity, fun {c} B M _ w u τ hw sp ap far => ?_⟩
  have := H B K (isBump_round hw) sp ap le_rfl far (hasTotal_step τ) (fun r l => ?_) fun r l => by rw [indicator_of_notMem (by simpa)]; positivity
  · linarith
  · grw [indicator_of_mem (mem_Iic.2 l), Pi.one_apply, ← sub_le_iff_le_add', one (blur_nonneg c r) hw, ← spread, spread_eq c r τ, sp,
      mul_div_cancel_right₀ _ hw.ne']

variable (n) in
theorem exists_le_entry : ∃ C > 0, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {d : ℕ} {w τ : ℝ} {x}, d ≠ 0 → 0 < w → Iio τ ⊆ c.times N.mod →
    A.Misses τ (2 * w) 0 → A.Misses τ (2 * w) x → ¬Within (2 * w) x 0 → cap c w τ - C * c.z ≤ entry c N d w x + c.zp d := by
  obtain ⟨C, hC, H⟩ := exists_le_G_round n
  refine ⟨C, hC, fun {c N} A d w τ x hd hw sub m₀ m far => ?_⟩
  obtain s | p := z_cases c
  · refine le_trans (by simp [cap, s]) (le_entry_of_sharp (τ := τ) s hd hw fun t l => ⟨sub l, fun y hy near => ?_⟩)
    obtain ⟨a, rfl, h⟩ := (A.sharp s t (sub l) y).1 hy
    replace near : Within (2 * w) (A.addr a) x := ⟨near.1, by linarith [near.2]⟩
    obtain rfl | ne := eq_or_ne a 0
    · exact far (by simpa [Within, eq_comm] using near)
    · linarith [h ne, m a ne near]
  have : NeZero d := ⟨hd⟩
  obtain ⟨L⟩ := A.nonempty_lift p
  obtain ⟨u, e, cell, eq⟩ := exists_entry_eq_G c hd w x
  rw [eq, atom_zp_eq_zero_of_z_pos p, add_zero]
  refine H L.toBlurred hw (spread_cap_le hw τ) ((L.apart (m₀.mono (cap_le c w τ) le_rfl) hd).one hw (mod_cast NeZero.one_le)) fun t => ?_
  obtain rfl | ne := eq_or_ne t 0
  · exact fun mem => .inr (le_of_not_ge fun l => far ⟨(inCell_of_sub cell mem).unique (by simp [Window.inCell_zero]), by simpa [e] using l⟩)
  · exact L.far (m.mono (cap_le c w τ) le_rfl) e cell d ne

theorem Atoms.entry_le_of_sharp (A : Atoms c N) (s : c.z = 0) (hw : 0 < w) (m : A.Misses τ (2 * w) 0) (ent : A.Entered τ x) (far : ¬Within w x 0) :
    entry c N 1 w x ≤ τ := by
  refine Entry.entry_le_of_sharp s hw (fun t l ht y hy near => ?_) ?_ far
  · obtain ⟨a, rfl, h⟩ := (A.sharp s t ht y).1 hy
    by_contra ne
    linarith [h (ne_zero_of_map ne), m a (ne_zero_of_map ne) ⟨near.1, by linarith [near.2]⟩]
  · obtain ⟨-, l⟩ | ⟨-, h⟩ | _ := ent
    · exact (A.addr_mem_atoms s).2 fun _ => l
    · exact h
    · simp [blur_of_sharp s, Within, hw.le] at far

variable (n) in
theorem exists_entry_le : ∃ C > 0, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {d : ℕ} {w τ ν : ℝ} {x}, 0 < c.z → Sparse c ν → 0 < w → w ≤ d →
    A.Misses τ (2 * w) 0 → A.Entered τ x → ¬Within w x 0 →
    entry c N d w x ≤ cap c w τ + C * c.z + C * (w / d) * (1 + log⁺ (spread c τ / w)) * (ν * c.z) := by
  obtain ⟨C, hC, H⟩ := exists_G_gap_le n
  refine ⟨max ((π * n * max 1 (√n * 2) + C) * 2) (2 * π * n), by positivity, fun {c N} A d w τ ν x p S hw wd m ent far => ?_⟩
  have hd : d ≠ 0 := (Nat.cast_pos.1 (hw.trans_le wd)).ne'
  have : NeZero d := ⟨hd⟩
  have dM : (d : ℝ) ≤ (d * N.mod : ℕ) := mod_cast Nat.le_mul_of_pos_right d (NeZero.pos _)
  have b := isBump_round (E := Euc (Fin n)) hw
  obtain ⟨L⟩ := A.nonempty_lift p
  obtain ⟨u, e, cell, st⟩ : ∃ u, real u = x.1 ∧ N.InCell (finite u) x.2 ∧ Steady c τ u := by
    obtain ⟨ne, l⟩ | ⟨s, -⟩ | l := ent
    · exact ⟨_, L.real_eq _, L.inCell _, L.steady_atom (by simpa [L.size_emb ne, div_le_iff₀ p])⟩
    · exact (p.ne' s).elim
    · exact ⟨_, real_vec .., N.inCell_zero.2 (zero_mem _), L.steady_axis l⟩
  refine (entry_le_G hd e cell).trans ((H L.toBlurred (π * n * max 1 (√n * 2)) S b (wd.trans dM) (spread_cap_le hw τ)
    ((L.apart (m.mono (cap_le c w τ) le_rfl) hd).one hw (mod_cast NeZero.one_le)) le_rfl (cap_le c w τ) st (b.far e cell far)
    (hasTotal_step (cap c w τ)) (fun r l => ?_) fun r l => ?_).trans ?_)
  · exact le_add_of_le_of_nonneg (by simpa [l] using b.mean_le_one id _) (by positivity)
  · have pos : 0 ≤ ∫ v, round _ w v ∂gauss (blur c r) := integral_nonneg b.nonneg
    rw [indicator_of_notMem (by simpa), zero_add, mul_left_comm, mul_assoc (π * n)]
    gcongr π * n * ?_
    obtain sp | sp := le_total (spread c τ) w
    · grw [cap_eq hw sp, min_le_right, ← le_max_left, b.mean_le_one (·), mul_comm]
    have e : spread c (cap c w τ) = w := by
      obtain ⟨t, e⟩ := exists_spread_eq p hw
      refine (spread_cap_le hw τ).antisymm (le_trans ?_ (spread_mono c ((le_cap (t := min t τ) hw).2 ⟨min_le_right .., ?_⟩))) <;>
        simp [(spread_mono c).map_min, e, sp]
    have := gauss_small c.dim_ne_zero (blur_nonneg c r) hw.le b.nonneg b.le_one fun _ => b.support
    grw [min_le_left, ← le_max_right, one_mul, ← mul_le_mul_iff_right₀ (spread_pos p r)]
    exact this.trans_eq (by rw [spread_eq c _ r] at e; linear_combination -2 * √n * e)
  · have := S.one_le
    have := posLog_nonneg (x := spread c τ / w)
    refine add_le_add (by grw [← le_max_left _ (2 * π * n)]; linarith) ?_
    grw [← le_max_right, cap, sub_sub_cancel, ← dM]
    linarith [show 0 ≤ π * n * (w / d * ν) * (c.z * log⁺ (spread c τ / w)) by positivity]

end Grand.Entry
