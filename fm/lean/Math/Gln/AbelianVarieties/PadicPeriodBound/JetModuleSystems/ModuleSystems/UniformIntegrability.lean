import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NearMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open Classical
variable {b : Base} {ν ν' : ExponentialSizeIndexSets b} {f g : ∀ j, ν.ι j → ℝ}
instance : CountableInterFilter (most ν) := by unfold most; infer_instance
theorem most_bdd (C : ℝ) (p : ∀ j q, 0 ≤ f j q) (h : ∀ᶠ j in (b.U : Filter ℕ), ∑ q, f j q ≤ C * card (ν.ι j)) :
    ∀ᶠ q in most ν, ∃ C, ∀ᶠ j in (b.U : Filter ℕ), f j (q j) ≤ C := by
  have c : 0 < |C| + 1 := by positivity
  refine mem_of_superset (CountableGenerateSets.basic ⟨fun j q => f j q / (|C| + 1), fun j q => div_nonneg (p j q) c.le,
    h.mono fun j a => ?_, rfl⟩) fun q ⟨D, a⟩ => ⟨D * (|C| + 1), a.mono fun j a => (div_le_iff₀ c).1 a⟩
  rw [← Finset.sum_div, div_le_iff₀ c]
  nlinarith [le_abs_self C, ν.pos j]
theorem most_zero (p : ∀ j q, 0 ≤ f j q) (h : ν.Lil fun j => ∑ q, f j q) : ∀ᶠ q in most ν, Tendsto (fun j => f j (q j)) b.U (𝓝 0) := by
  have s : ∀ j, 0 ≤ ∑ q, f j q := fun j => Finset.sum_nonneg fun q _ => p j q
  refine (most_bdd (f := fun j q => f j q / ((∑ q, f j q) / card (ν.ι j))) 1 (fun j q => div_nonneg (p j q) (div_nonneg (s j) (ν.pos j).le))
    (.of_forall fun j => ?_)).mono fun q ⟨C, a⟩ => squeeze_zero' (.of_forall fun j => p _ _) (a.mono fun j a => ?_)
      (by simpa using Tendsto.const_mul C h)
  · rw [← Finset.sum_div, div_div_eq_mul_div, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_self_le_one _) (ν.pos j).le
  · rcases (s j).eq_or_lt with e | l
    · rw [← e]; simpa [← e] using Finset.single_le_sum (fun q _ => p j q) (Finset.mem_univ (q j))
    · exact (div_le_iff₀ (div_pos l (ν.pos j))).1 a
theorem exists_dom (f : ℕ → ∀ j, ν.ι j → ℝ) (p : ∀ n j q, 0 ≤ f n j q) (h : ∀ n, ∀ᶠ j in (b.U : Filter ℕ), ∑ q, f n j q ≤ card (ν.ι j)) :
    ∃ F : ∀ j, ν.ι j → ℝ, (∀ j q, 0 ≤ F j q) ∧ (∀ᶠ j in (b.U : Filter ℕ), ∑ q, F j q ≤ 2 * card (ν.ι j)) ∧
      ∀ n, ∀ᶠ j in (b.U : Filter ℕ), ∀ q, (1 / 2) ^ n * f n j q ≤ F j q := by
  obtain ⟨m, hm, k⟩ := exists_diag b.U b.le _ h
  have z : ∀ n j q, 0 ≤ (1 / 2) ^ n * f n j q := fun n j q => mul_nonneg (by positivity) (p n j q)
  refine ⟨fun j q => ∑ n ∈ Finset.range (m j), (1 / 2) ^ n * f n j q, fun j q => Finset.sum_nonneg fun n _ => z n j q, k.mono fun j a => ?_,
    fun n => (hm.eventually_gt_atTop n).mono fun j a q => Finset.single_le_sum (fun n _ => z n j q) (Finset.mem_range.2 a)⟩
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) ((Finset.sum_mul _ _ _).ge.trans
    (mul_le_mul_of_nonneg_right (sum_geometric_two_le (m j)) (ν.pos j).le))
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (a n (Finset.mem_range.1 hn).le) (by positivity)
theorem most_pick (B : ∀ j, Finset (ν.ι j)) (s : ℝ) (hs : 0 < s) (h : ∀ᶠ j in (b.U : Filter ℕ), s * card (ν.ι j) ≤ (B j).card) :
    ∃ᶠ q in most ν, ∀ᶠ j in (b.U : Filter ℕ), q j ∈ B j := by
  intro n
  obtain ⟨S, hS, hc, l⟩ := mem_countableGenerate_iff.1 n
  obtain ⟨u, hu⟩ := (hc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have k : ∀ i, ∃ f : ∀ j, ν.ι j → ℝ, (∀ j q, 0 ≤ f j q) ∧ (∀ᶠ j in (b.U : Filter ℕ), ∑ q, f j q ≤ card (ν.ι j)) ∧
      u i = {q | ∃ C, ∀ᶠ j in (b.U : Filter ℕ), f j (q j) ≤ C} := fun i => by
    rcases (hu ▸ Set.mem_range_self i : u i ∈ insert Set.univ S) with e | e
    · exact ⟨fun _ _ => 0, fun _ _ => le_rfl, .of_forall fun _ => by simp, e.trans (Set.ext fun _ => ⟨fun _ => ⟨0, .of_forall fun _ => le_rfl⟩, fun _ => trivial⟩)⟩
    · exact hS e
  choose f p a e using k
  obtain ⟨F, p', a', d⟩ := exists_dom f p a
  have x : ∀ᶠ j in (b.U : Filter ℕ), ∃ q, q ∈ B j ∧ F j q ≤ 2 / s := by
    filter_upwards [h, a'] with j h a'
    have := mul_pos hs (ν.pos j)
    refine Finset.exists_le_of_sum_le (Finset.card_pos.1 (Nat.cast_pos.1 (this.trans_le h)))
      (((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => p' j q).trans a').trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ hs]; linarith
  obtain ⟨q, x⟩ : ∃ q : ∀ j, ν.ι j, ∀ᶠ j in (b.U : Filter ℕ), q j ∈ B j ∧ F j (q j) ≤ 2 / s :=
    ⟨fun j => epsilon fun q => q ∈ B j ∧ F j q ≤ 2 / s, x.mono fun j a => epsilon_spec a⟩
  refine l (a := q) (fun s m => ?_) (x.mono fun _ a => a.1)
  obtain ⟨i, rfl⟩ : s ∈ Set.range u := hu ▸ Set.mem_insert_of_mem _ m
  rw [e]
  exact ⟨_, (x.and (d i)).mono fun j a => (le_div_iff₀' (by positivity)).2 ((a.2 _).trans a.1.2)⟩
instance : (most ν).NeBot := (frequently_true_iff_neBot _).1 ((most_pick (fun _ => Finset.univ) 1 one_pos
  (.of_forall fun _ => (one_mul _).le)).mono fun _ _ => trivial)
theorem most_thin (B : ∀ j, Finset (ν.ι j)) : ν.Lil (fun j => (B j).card) ↔ ∀ᶠ q in most ν, ∀ᶠ j in (b.U : Filter ℕ), q j ∉ B j := by
  refine ⟨fun h => (most_zero (f := fun j q => if q ∈ B j then 1 else 0) (fun _ _ => by positivity) (h.congr fun j => by simp)).mono
    fun q a => (a.eventually_lt_const one_pos).mono fun j a m => by simp [m] at a, fun h => ExponentialSizeIndexSets.Lil.iff.2 fun ε e => ?_⟩
  by_contra n
  obtain ⟨q, a, c⟩ := ((most_pick B ε e ((Ultrafilter.eventually_not.2 n).mono fun j a => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at a; exact (not_le.1 a).le)).and_eventually h).exists
  obtain ⟨j, a, c⟩ := (a.and c).exists
  exact c a
theorem Lil.littleO_const_mul {f : ℕ → ℝ} (h : ν.Lil f) (c : ℝ) : ν.Lil fun j => c * f j := by simpa [ExponentialSizeIndexSets.Lil, mul_div_assoc] using Tendsto.const_mul c h
def IsUniformlyIntegrableFamily (f : ∀ j, ν.ι j → ℝ) : Prop := ∀ B : ∀ j, Finset (ν.ι j), ν.Lil (fun j => (B j).card) → ν.Lil fun j => ∑ q ∈ B j, |f j q|
theorem IsUniformlyIntegrableFamily.of_le {g'} (h : IsUniformlyIntegrableFamily g) (h' : IsUniformlyIntegrableFamily g') (C : ℝ) (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, |f j q| ≤ C * (|g j q| + |g' j q|)) : IsUniformlyIntegrableFamily f := fun B k =>
  (Lil.littleO_const_mul ((h B k).add (h' B k)) C).of_le (l.mono fun j l => ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun q _ => l q⟩)
theorem IsUniformlyIntegrableFamily.one : IsUniformlyIntegrableFamily (ν := ν) fun _ _ => 1 := fun B k => k.congr fun j => by simp
theorem IsUniformlyIntegrableFamily.ev (h : IsUniformlyIntegrableFamily f) {c : ℝ} (l : ∀ᶠ q in most ν, ∀ᶠ j in (b.U : Filter ℕ), f j (q j) ≤ c) :
    ∃ e, ν.Lil e ∧ ∀ j, ∑ q, f j q ≤ c * card (ν.ι j) + e j := by
  have t := (most_thin fun j => Finset.univ.filter fun q => c < f j q).2 (l.mono fun q a => a.mono fun j a => by simpa using a)
  refine ⟨_, (h _ t).add (Lil.littleO_const_mul t |c|), fun j => ?_⟩
  rw [Finset.card_filter, Finset.sum_filter, mul_comm c, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  split_ifs with a <;> simp <;> linarith [le_abs_self (f j q), neg_abs_le c]
theorem IsUniformlyIntegrableFamily.mean_le (h : IsUniformlyIntegrableFamily f) {a c : ℝ} {y : (∀ j, ν.ι j) → ℝ} (t : Tendsto (fun j => (∑ q, f j q) / card (ν.ι j)) b.U (𝓝 a))
    (k : ∀ᶠ q in most ν, Tendsto (fun j => f j (q j)) b.U (𝓝 (y q))) (l : ∀ᶠ q in most ν, y q ≤ c) : a ≤ c := by
  refine le_of_forall_gt_imp_ge_of_dense fun c' hc => ?_
  obtain ⟨e, z, s⟩ := h.ev (c := c') ((k.and l).mono fun q a => (a.1.eventually_lt_const (a.2.trans_lt hc)).mono fun _ => le_of_lt)
  refine le_of_tendsto_of_tendsto' t (by simpa using Tendsto.const_add c' z) fun j => ?_
  rw [div_le_iff₀ (ν.pos j), add_mul, div_mul_cancel₀ _ (ν.pos j).ne']; exact s j
theorem IsUniformlyIntegrableFamily.le_mean (h : IsUniformlyIntegrableFamily f) {a c : ℝ} {y : (∀ j, ν.ι j) → ℝ} (t : Tendsto (fun j => (∑ q, f j q) / card (ν.ι j)) b.U (𝓝 a))
    (k : ∀ᶠ q in most ν, Tendsto (fun j => f j (q j)) b.U (𝓝 (y q))) (l : ∀ᶠ q in most ν, c ≤ y q) : c ≤ a :=
  neg_le_neg_iff.1 (IsUniformlyIntegrableFamily.mean_le (f := fun j q => -f j q) (y := fun q => -y q) (fun B k => by simpa using h B k)
    (by simpa [neg_div] using t.neg) (k.mono fun _ a => a.neg) (l.mono fun _ => neg_le_neg))
theorem negligible_sum_iff_eventually_most_tendsto_zero (C : ℝ) (p : ∀ j q, 0 ≤ f j q) (u : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, f j q ≤ C) :
    (ν.Lil fun j => ∑ q, f j q) ↔ ∀ᶠ q in most ν, Tendsto (fun j => f j (q j)) b.U (𝓝 0) := by
  refine ⟨most_zero p, fun h => ExponentialSizeIndexSets.Lil.iff.2 fun ε e => ?_⟩
  obtain ⟨d, z, s⟩ := (IsUniformlyIntegrableFamily.one.of_le (f := f) IsUniformlyIntegrableFamily.one (C / 2) (u.mono fun j u q => by rw [abs_of_nonneg (p j q), abs_one]; linarith [u q])).ev
    (h.mono fun q a => (a.eventually_lt_const (half_pos e)).mono fun _ => le_of_lt)
  refine (ExponentialSizeIndexSets.Lil.iff.1 z _ (half_pos e)).mono fun j a => ?_
  rw [abs_of_nonneg (Finset.sum_nonneg fun q _ => p j q)]
  linarith [s j, le_abs_self (d j)]
theorem most_emb (e : ∀ j, ν'.ι j ↪ ν.ι j) (C : ℝ) (h : ∀ᶠ j in (b.U : Filter ℕ), (card (ν.ι j) : ℝ) ≤ C * card (ν'.ι j)) :
    Tendsto (fun q j => e j (q j)) (most ν') (most ν) := le_countableGenerate_iff_of_countableInterFilter.2 (by
  rintro _ ⟨f, p, a, rfl⟩
  refine most_bdd (f := fun j q => f j (e j q)) C (fun _ _ => p _ _) ((a.and h).mono fun j a => le_trans ?_ (a.1.trans a.2))
  rw [← Finset.sum_map Finset.univ (e j)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => p j q)
section
variable {T : ℕ → Type} [∀ j, RkLat (T j)] {z : ∀ j, ν.ι j → Fil (T j)}
theorem uniformIntegrable_iff_sum_dist_clip_sq_le : Fil.UniformlySquareIntegrable b.U (tf z) ↔ ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ j in (b.U : Filter ℕ), ∑ q, dist (z j q) ((z j q).clip A) ^ 2 ≤ ε ^ 2 * card (ν.ι j) :=
  forall₂_congr fun ε e => exists_congr fun A => eventually_congr (.of_forall fun j => by
    rw [Gr.tf, ← toFiltration_clip, ← pow_le_pow_iff_left₀ dist_nonneg e.le two_ne_zero, FamT.dist_toFil]
    exact inv_mul_le_iff₀' (ν.pos j))
theorem eventually_most_uniformIntegrable (h : Fil.UniformlySquareIntegrable b.U (tf z)) : ∀ᶠ q in most ν, Fil.UniformlySquareIntegrable b.U fun j => z j (q j) := by
  choose A hA using fun n : ℕ => uniformIntegrable_iff_sum_dist_clip_sq_le.1 h ((1 / 4) ^ n) (by positivity)
  obtain ⟨F, p, a, d⟩ := exists_dom (fun n j q => dist (z j q) ((z j q).clip (A n)) ^ 2 / ((1 / 4) ^ n) ^ 2) (fun _ _ _ => by positivity)
    fun n => (hA n).mono fun j a => by rwa [← Finset.sum_div, div_le_iff₀' (by positivity)]
  refine (most_bdd 2 p a).mono fun q ⟨C, c⟩ ε e => ?_
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).const_mul C).eventually_lt_const
    (show C * 0 < ε ^ 2 by rw [mul_zero]; positivity)).exists
  refine ⟨A n, (c.and (d n)).mono fun j a => (pow_le_pow_iff_left₀ dist_nonneg e.le two_ne_zero).1 (le_trans ?_ hn.le)⟩
  have := (a.2 _).trans a.1
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), ← pow_mul, mul_comm n, pow_mul,
    show ((1 / 4 : ℝ) ^ 2) ^ n = (1 / 2) ^ n * (1 / 8) ^ n by rw [← mul_pow]; norm_num, mul_left_comm] at this
  exact le_of_mul_le_mul_left this (by positivity)
theorem norm_clip_le_mul_sqrt_mass {L : Type} [RkLat L] (A : ℝ≥0) (x : Fil L) : nrm (x.clip A) ≤ A * √(AbcFoundations.mass L) :=
  Fil.dist_le_of_le A.2 (fun c => by
    rw [Fil.step_clip_eq_ite, Fil.addConst_step, Fil.zero_step]
    split_ifs <;> first | exact le_top | exact bot_le | (exfalso; linarith [A.coe_nonneg])) fun c => by
    rw [Fil.addConst_step, Fil.step_clip_eq_ite, Fil.zero_step]
    split_ifs <;> first | exact le_top | exact bot_le | (exfalso; linarith [A.coe_nonneg])
theorem uniformIntegrable_norm_sq (m : ∀ j, AbcFoundations.mass (T j) = 1) (h : Fil.UniformlySquareIntegrable b.U (tf z)) : IsUniformlyIntegrableFamily fun j q => nrm (z j q) ^ 2 := fun B k => ExponentialSizeIndexSets.Lil.iff.2 fun ε e => by
  obtain ⟨A, a⟩ := uniformIntegrable_iff_sum_dist_clip_sq_le.1 h √(ε / 4) (by positivity)
  filter_upwards [a, ExponentialSizeIndexSets.Lil.iff.1 (Lil.littleO_const_mul k (2 * A ^ 2)) _ (half_pos e)] with j a c
  rw [Real.sq_sqrt (by positivity)] at a
  have s : ∑ q ∈ B j, |nrm (z j q) ^ 2| ≤ ∑ q ∈ B j, (2 * dist (z j q) ((z j q).clip A) ^ 2 + 2 * A ^ 2) := Finset.sum_le_sum fun q _ => by
    have := norm_clip_le_mul_sqrt_mass A (z j q)
    rw [m, Real.sqrt_one, mul_one] at this
    have t : nrm (z j q) ≤ dist (z j q) ((z j q).clip A) + A := (dist_triangle _ _ _).trans (add_le_add_right this _)
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [pow_le_pow_left₀ (nrm_nonneg _) t 2, sq_nonneg (dist (z j q) ((z j q).clip A) - A)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at s
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  linarith [le_abs_self (2 * (A : ℝ) ^ 2 * (B j).card), Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (B j))
    fun q _ _ => sq_nonneg (dist (z j q) ((z j q).clip A))]
end

end JetModuleSystems
