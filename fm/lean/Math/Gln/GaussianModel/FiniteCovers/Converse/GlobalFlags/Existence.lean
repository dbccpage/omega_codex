import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.TowerCurves
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Parameters

noncomputable section
namespace FiniteCoverTheory.Converse.Global
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' Y : Flow} {S : Scene L Z} {q : Onto Z Z'} {r : Onto Z Y} {j M n w : ℕ} {H : Subgroup GalQ}
  {o t θ : ℝ} {m : Z → L.SubspaceFlag}

structure Large (j M : ℕ) (θ : ℝ) : Prop where
  big : 100 ≤ j
  length : 2 * log j ∈ Icc (1 : ℝ) j
  pow_le : j ^ 13 ≤ M
  weighs : exists_weighs.choose ≤ M
  le_exp : (M : ℝ) ^ 50 ≤ exp j
  exp_le : exp (-√j) ≤ ((j : ℝ) ^ 4)⁻¹
  small : 10 * j ^ 8 / M ≤ θ

theorem exists_spread (c : S.IsCompositum q j H r) (f : S.Fine q j H o m) (z : Large j M θ) (n0 : 0 < n) (w0 : 0 < w)
    (thick : exp (-(t + log n)) ∈ Icc ((M : ℝ)⁻¹ ^ 3) ((M : ℝ)⁻¹ ^ 2)) : letI ν := M ^ 105 * exp (-t - o)
    ∃ V, S.Spreads (n * w) θ (j ^ 8) ν V ∧ S.Made m V ∧
      (n = 1 → ∃ V₁, S.Spreads 1 θ (j ^ 8) ν V₁ ∧ ∀ τ, S.Lifts (n * w) (V₁ τ) (V τ) ∧ rk (V τ) ≤ rk (V₁ τ) + θ) ∧
      ∀ ξ h, M ^ 105 * h ≤ exp (-t) → ν ≤ h * exp ξ → S.Linked (n * w) θ ((j : ℝ) ^ 3)⁻¹ (j ^ 8) h ξ V (S.T.avg m t) := by
  have big : (100 : ℝ) ≤ j := mod_cast z.big
  have j0 : (0 : ℝ) < j := by linarith
  have pow (k : ℕ) (l : k ≤ 13 := by norm_num) : (j : ℝ) ^ k ≤ M := (pow_le_pow_right₀ (by linarith) l).trans (mod_cast z.pow_le)
  have step (k : ℕ) : 100 * (j : ℝ) ^ k ≤ j * j ^ k := by gcongr
  have M4 : (10000 : ℝ) ≤ M := by nlinarith [pow 2]
  have M0 : (0 : ℝ) < M := by linarith
  have N0 : (0 : ℝ) < n := mod_cast n0
  have tiny {a : ℝ} (l : a ≤ 10) : a / M ≤ θ := le_trans (by gcongr; linarith [one_le_pow₀ (n := 8) (by linarith : (1 : ℝ) ≤ j)]) z.small
  obtain ⟨B, len, hb, hβ, hμ, hN, cells, mem, close⟩ := exists_board c (fine_shift f (log n)) (le_trans (by norm_num) z.big) z.length (exp_pos (-(t + log n)))
    (by have := z.length.1; grw [thick.2, z.length.2, ← pow 4]; field_simp; linarith)
  obtain ⟨C, curve⟩ := exists_over S c.lie c.real n0
  obtain ⟨E, eW, suits, rel, thin⟩ := curve.exists_widening c.lie n0 w0
  rw [← curve.energy] at cells
  have on := mem _ (isLat_class (On S.G.sites)) fun _ τ => (f.const _ τ).2
  have fits : B.Fits C := ⟨fun i => by
    rw [Board.ψ, slab_eq_smul_slab_one, C.energy_const_smul (Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one (B.isOpen i)
      ((B.subset i).trans (preimage_mono Ioo_subset_Icc_self))) B.μ_pos]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top cells.energy_le) i (Finset.mem_univ _)),
    fun i τ => On.mono (on i τ) (curve.sites ▸ S.off.subset_compl_right), suits.isPart⟩
  have sized : B.Sized C j (j ^ 8) M := ⟨M4, z.weighs, by linarith [one_le_pow₀ (n := 6) (by linarith : (1 : ℝ) ≤ j)],
    by grw [hβ, len, z.length.2]; linarith [step 6, step 7, pow_pos j0 6], pow 8,
    by rw [hN, ← Nat.cast_le (α := ℝ)]; push_cast; linarith [step 12, pow 13, one_le_pow₀ (n := 12) (by linarith : (1 : ℝ) ≤ j)], hμ ▸ thick, j0.le,
    by linarith [step 4, step 5, pow 6, pow_pos j0 4], z.le_exp, cells, fun p l => curve.good p (c.good (lt_of_le_of_lt (by simpa using pow 1) l))⟩
  obtain ⟨V₁, V, bounds, σ, σ1, steps⟩ := sized.exists_flags fits suits (eW ▸ on) curve.subadditive
  have low : exp B.b ≤ M ^ 4 * exp (-t - o) := by
    rw [hb, show log j - (o - log n) = log j + (-t - o) - -(t + log n) by ring, exp_sub, exp_add, exp_log j0]
    grw [← thick.1, show (j : ℝ) ≤ M by simpa only [pow_one] using pow 1]; apply le_of_eq; field_simp
  have slim {v X} (h : Bdl X ∧ ht X ≤ M ^ 8 * exp B.b ∧ E.IsThinOnCovers C v (rk X + 3 / M) X) : S.IsThinBoundedSubbundle (n * v) θ (M ^ 105 * exp (-t - o)) X :=
    ⟨h.1, by grw [h.2.1, low, ← mul_assoc, ← pow_add]; gcongr <;> linarith,
      (thin _ _ _ (add_nonneg (rk_nonneg _) (by positivity)) h.2.2).mono le_rfl (by grw [tiny (by norm_num)])⟩
  have b₁ := bounds V₁ (by simp); have b := bounds V (by simp)
  refine ⟨V, ⟨b.1, by linarith [b.2, z.small], fun τ => slim (steps τ).large⟩,
    fun P l a k τ => (steps τ).made l (suits.sites ▸ curve.sites ▸ a) (mem P l fun _ => k _), ?_, fun ξ h small high => ?_⟩
  · rintro rfl
    refine ⟨V₁, ⟨b₁.1, by linarith [b₁.2, z.small], fun τ => slim (steps τ).small⟩, fun τ =>
      ⟨fun ι s φ N N₀ a k => ?_, (steps τ).rk_le.trans (by grw [tiny (by norm_num)])⟩⟩
    have g : E.Rel (glue s (fun i => S.c.kernel 1 (φ i)) N) (glue s (fun i => S.c.kernel (1 * w) (φ i)) N) := by
      induction s using Finset.cons_induction with
      | empty => exact E.map_W (Class.top _)
      | cons i s _ ih => simp only [glue, Finset.inf_cons]; exact (rel _ _ (a i)).inf ih
    have e := E.map_W (N := N₀) (eW ▸ k)
    rw [← g.mul_excess_eq_of_rel (E.lat.inf (steps τ).dom e.1), E.map_inf (steps τ).dom e.1, e.2]
    exact mul_le_mul (by simp) (excess_mono₃ (inf_le_inf (steps τ).le inf_le_left) le_rfl) (exc_nonneg ..) (by positivity)
  have h0 : 0 < h := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) high) (exp_pos _).le
  have u : h / n ≤ (M : ℝ)⁻¹ ^ 100 := by
    have := thick.2
    rw [neg_add, exp_add, exp_neg (log _), exp_log N0] at this
    grw [← small, ← pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 98 ≤ 105)] at this; field_simp at this ⊢; linarith
  obtain ⟨I, _, U, k⟩ := c.cells (a := ξ + log n) (b := ξ + log n + 1) (k := 5 * j) (by constructor <;> linarith) (by linarith)
  obtain ⟨F, a, ⟨d, i, near, int⟩, under⟩ := sized.exists_cylinder fits (T := S.T.toFrobenius) curve.frob on w0 (curve.energy ▸ k) u
    (by grw [low, exp_add, exp_log N0]; field_simp; linarith) (marked_of_fine (fine_shift f (log n)))
  have mp := measurePreserving_mul_right volume (Z.real (log n))
  have pre : (· * Z.real (log n)) ⁻¹' unitBand Z (ξ + log n) = unitBand Z ξ := by ext x; simp only [unitBand, mem_preimage, Z.pos_mul, Z.pos_real]; grind
  have pos x : Y.pos (r (x * Z.real (log n))) = Z.pos x + log n := by rw [r.pos_hom, Z.pos_mul, Z.pos_real]
  refine linked_of_cells (U := fun g => (fun x => r (x * Z.real (log n))) ⁻¹' U g) (fun g => (k.isOpen g).preimage (by fun_prop))
    (fun _ _ n => (k.disjoint n).preimage _) (fun g x m => by have := k.subset g m; constructor <;> linarith [this.1, this.2, pos x])
    (((r.measurePreserving.comp mp).quasiMeasurePreserving.ae k.full).mono fun x a m => a (by
      rw [Function.comp_apply, pos]; constructor <;> linarith [m.1, m.2])) ⟨h0.le, ?_⟩ a
    (pre ▸ (mp.integrableOn_comp_preimage (measurableEmbedding_mulRight _)).2 i) (fun g x m => ?_)
    (pre ▸ (mp.setIntegral_preimage_emb (measurableEmbedding_mulRight _) d _).trans_le (int.trans ?_)) fun τ => ?_
  · exact ((div_lt_one N0).1 (u.trans_lt (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by norm_num)))).trans_le
      (mod_cast Nat.le_mul_of_pos_right n w0)
  · have := near g _ m
    rwa [hμ, log_exp, neg_neg, S.T.avg_translate, Z.pos_real, add_sub_cancel_right, ← Z.real_comm, inv_mul_cancel_left, Z.real_comm] at this
  swap
  · grw [close, z.exp_le, z.length.2, ← pow 4]; field_simp; linarith
  have e g : C.K w (constIndicatorProfile (h / n) (U g)) = S.c.kernel (n * w) (constIndicatorProfile h ((fun x => r (x * Z.real (log n))) ⁻¹' U g)) := by
    rw [curve.K]; congr 1; ext x; rw [swell_apply, Function.comp_apply, constIndicatorProfile, ← indicator_const_mul, mul_div_cancel₀ _ N0.ne']; rfl
  calc _ ≤ n * ∑ g, w * exc (V τ) (C.K w (constIndicatorProfile (h / n) (U g)) ⊔ F g (τ - σ)) := by
        simp only [e, Finset.mul_sum, Nat.cast_mul, mul_assoc]
        gcongr with g; linarith [tiny (a := 1) (by norm_num), one_div (M : ℝ)]
    _ ≤ _ := by grw [under _ _ (steps τ).near, tiny (by norm_num)]; apply le_of_eq; field_simp

theorem eventually_large (A : ℕ) : ∀ᶠ j : ℕ in atTop, Large j (j ^ (A + 13)) ((j : ℝ) ^ A)⁻¹ := by
  have nat := tendsto_natCast_atTop_atTop (R := ℝ)
  have small k : ∀ᶠ x : ℝ in atTop, x ^ k ≤ exp x := (isLittleO_pow_exp_atTop (n := k)).eventuallyLE.mono fun _ h => (le_abs_self _).trans (by simpa using h)
  filter_upwards [eventually_ge_atTop 100, (tendsto_log_atTop.comp nat).eventually_ge_atTop 1, nat.eventually (isLittleO_log_id_atTop.bound one_half_pos),
    nat.eventually_ge_atTop exists_weighs.choose, nat.eventually (small ((A + 13) * 50)), (tendsto_sqrt_atTop.comp nat).eventually (small (2 * 4))]
    with j big a b c d e
  have j1 : (100 : ℝ) ≤ j := mod_cast big
  simp only [Function.comp_apply, id, norm_eq_abs, Nat.abs_cast, pow_mul, sq_sqrt j.cast_nonneg] at a b d e
  refine ⟨big, ⟨by linarith, by linarith [le_abs_self (log j)]⟩, Nat.pow_le_pow_right (by lia) (by lia), c.trans (mod_cast Nat.le_self_pow (by lia) j),
    mod_cast d, by grw [exp_neg, ← e], ?_⟩
  push_cast; rw [pow_add]; field_simp; linarith [le_self_pow₀ (n := 5) (by linarith : (1 : ℝ) ≤ j) (by norm_num)]

instance [S.HasCells] : S.Spreading where
  sup n a b := (slim_sup_and_slim_inf n a b).1
  inf n a b := (slim_sup_and_slim_inf n a b).2
  out q A := ⟨(A + 13) * 105, by
    filter_upwards [eventually_large A, Scene.HasCells.out (S := S) q] with j z cells
    have j1 : (100 : ℝ) ≤ j := mod_cast z.big
    have M2 : (100 : ℝ) ≤ (j ^ (A + 13) : ℕ) := j1.trans (mod_cast Nat.le_self_pow (by lia) j)
    rw [pow_mul, ← Nat.cast_pow j (A + 13), Nat.cast_mul, mul_right_comm, ← log_pow, ← Nat.cast_pow j (A + 13)]
    generalize j ^ (A + 13) = M at *
    have M0 : (0 : ℝ) < M := by linarith
    have l := log_natCast_nonneg M
    refine ⟨log (M ^ 2), by rw [log_pow]; push_cast; constructor <;> linarith, fun H o m f t le => ?_⟩
    obtain ⟨Y, r, c⟩ := cells H f.tame
    have one := one_le_exp (sub_nonneg.2 le)
    have n0 := Nat.ceil_pos.2 (exp_pos (log (M ^ 2) - t))
    have a := Nat.le_ceil (exp (log (M ^ 2) - t)); have b := Nat.ceil_lt_add_one (exp_pos (log (M ^ 2) - t)).le
    refine ⟨_, n0, ?_⟩
    rintro _ p ⟨w, rfl⟩
    obtain ⟨V, s, made, lifts, link⟩ := exists_spread (t := t) c f z n0 (Nat.pos_of_mul_pos_left p) (by
      generalize ⌈exp (log (M ^ 2) - t)⌉₊ = n at *
      rw [sub_eq_add_neg, exp_add, exp_log (by positivity)] at one a b
      rw [neg_add, exp_add, exp_neg (log _), exp_log (by positivity)]
      constructor <;> field_simp <;> nlinarith)
    exact ⟨V, s, made, fun e => lifts (by rw [e, sub_self]; simp), link⟩⟩

end FiniteCoverTheory.Converse.Global
