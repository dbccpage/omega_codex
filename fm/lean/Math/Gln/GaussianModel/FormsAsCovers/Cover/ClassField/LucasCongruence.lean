import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.IdeleClassAction
import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.Refinement

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points Real Finset
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open scoped NumberField

variable {L : Lin} [World L] {n : ℕ} [HasField n] {B Λ ι : Type} [Finite ι] {ε δ H : ℝ} {V : L.Div} {T T' : B → Λ → L.Sub Unit}

def CongruentToBoundedModel (P : Layout B Λ) (δ H : ℝ) (V : L.Div) (T T' : B → Λ → L.Sub Unit) : Prop := ∀ a, ∃ K K' : P.Slots → L.Sub Unit,
  Akin δ K (T (P.kind a) <| P.label ·) ∧ Alike K' (T' (P.kind a) <| P.label ·) ∧ ∀ s, HasSize (K s) H 0 ∧ distAt V (K' s) (K s) ≤ δ

abbrev unlabel (e : Formula (Const L) B Λ ι) : Formula (Const L) e.Frames e.Slots ι := ⟨⟨e.Slots, e.Frames, e.frame, id, id⟩, e.rel⟩

namespace CongruentToBoundedModel
variable {e : Formula (Const L) B Λ ι} (h : CongruentToBoundedModel e.toLayout δ H V T T') (d : 0 ≤ δ)
include h d

theorem hasSize (Z) : HasSize Z (Fintype.card e.Slots * H) (e.gap (constants L).incl T Z + 6 * e.weight * δ) := by
  choose K _ akin _ low using h
  obtain ⟨g, eq⟩ := ((unlabel e).eventually_gap (constants L).incl K Z).exists
  have : _ - e.gap (constants L).incl T Z ≤ 6 * δ * e.weight :=
    le_of_abs_le ((unlabel e).abs_gap_sub_le (constants L).incl (T := K) (T' := fun a s => T (e.kind a) (e.label s)) d akin Z)
  refine (((HasSize.of_neutral ((constants L).incl_mem e.rel)).relImage ((HasSize.pi fun s => (hasSize_perm (g (e.frame s))).2 (low (e.frame s) s).1).reindex _)).move
    ((dist_comm ..).trans eq).le).mono (by simp) ?_
  simp only [sum_const_zero]; linarith

theorem distAt_le (v : PosDiv V) (deep : H ≤ ddeg V * δ) (a : e.domain.value (constants L).incl T ≤ e.domain.value (constants L).incl T' + 2 * δ)
    (b : e.kernel.value (constants L).incl T ≤ e.kernel.value (constants L).incl T' + 2 * δ) (Z Z') :
    distAt V Z Z' ≤ e.gap (constants L).incl T Z + e.gap (constants L).incl T' Z' + (7 * Fintype.card e.Slots + 7 * e.weight + e.kernel.weight + 4) * δ := by
  choose K K' akin alike low using h
  have h : Conjugates.Congruent (unlabel e).toLayout δ V K K' := ⟨v, fun s => (distAt_comm v ..).trans_le (low _ s).2, fun s => (low _ s).1.mono deep le_rfl⟩
  have loss (C : (Const L).Sub e.Slots) : letI t : RankTest _ B Λ := ⟨e.toLayout, C⟩; ∀ᶠ g in fresh e.Frames,
      (red V).loss ((unlabel e).input K g) ((constants L).incl C) + (red V).loss ((unlabel e).input K' g) ((constants L).incl C) ≤
        3 * Fintype.card e.Slots * δ + δ * t.weight + t.value (constants L).incl T - t.value (constants L).incl T' := by
    let t : RankTest _ B Λ := ⟨e.toLayout, C⟩
    let u : RankTest _ _ _ := ⟨(unlabel e).toLayout, C⟩
    have x : _ ≤ t.value (constants L).incl T + δ * t.weight := u.value_le_of_below (constants L).incl (T := K) (T' := fun a s => T (e.kind a) (e.label s)) (akin · |>.le)
    have y : t.value (constants L).incl T' ≤ _ := u.value_le_of_below (constants L).incl (T' := K') (T := fun a s => T' (e.kind a) (e.label s)) (alike · |>.ge)
    filter_upwards [u.eventually_value (constants L).incl K, u.eventually_value (constants L).incl K'] with g (a : _ = _) (b : _ = _)
    dsimp only [t, u] at x y a b
    linarith [h.loss_le g ((constants L).incl_mem C), h.loss_le' g ((constants L).incl_mem C)]
  have x : _ - e.gap (constants L).incl T Z ≤ 6 * δ * e.weight :=
    le_of_abs_le ((unlabel e).abs_gap_sub_le (constants L).incl (T := K) (T' := fun a s => T (e.kind a) (e.label s)) d akin Z)
  have y : _ = e.gap (constants L).incl T' Z' := (unlabel e).gap_eq_of_alike (constants L).incl alike Z'
  obtain ⟨g, p, q, c, d⟩ := (((unlabel e).eventually_gap (constants L).incl K Z).and (((unlabel e).eventually_gap (constants L).incl K' Z').and
    ((loss (e.rel.map .fst)).and (loss (e.rel.comap .inl))))).exists
  rw [Hom.map_map] at c; rw [Hom.map_comap] at d; rw [dist_comm] at q
  have r := relLoss_red_le ((constants L).incl_mem e.rel) V
  grw [distAt_eq v, dist_triangle4 _ (red V ((unlabel e).eval (constants L).incl K g)) (red V ((unlabel e).eval (constants L).incl K' g)), (red V).dist_le Z,
    (red V).dist_le _ Z', p, q]
  unfold Formula.eval Formula.weight at *
  linarith [(red V).dist_relImage_le ((constants L).incl e.rel) ((unlabel e).input K g) ((unlabel e).input K' g), h.dist_le g, r ((unlabel e).input K g), r ((unlabel e).input K' g)]

end CongruentToBoundedModel

variable [Arith L]

variable (n) in
theorem exists_direction : ∃ β : Fin (base n) → 𝓞 (Fld (base n)), intDir β ∈ linearAt 1 ∧ Function.Injective fun t : Fin (base n) → ℚ => ∑ i, t i * (β i : Fld (base n)) := by
  obtain ⟨e, sum, -⟩ := exists_coord (m := base n) rfl
  obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 (Fld (base n)))) (unitDir (base n))
  choose β h using h
  replace h (i) : (β i : Fld (base n)) = d.1 * unitDir (base n) i := h i
  refine ⟨β, ?_, fun s t same => e.injective ?_⟩
  · convert (linearAt 1).smul_mem (embeddingInAlgebraicClosure₂ (base n) d.1) (mem_linearAt_one.2 ((isLinDir_linDir (base n) (1 : Fin _ → Fld (base n))).map (Algebra.ofId _ _))) using 1
    ext i; simp [h, intDir, unitDir, algebraMap_eq_fieldEmb]
  · simpa [sum, h, mul_left_comm _ (d.1 : Fld (base n)), ← mul_sum] using same

theorem refines_shrink {m N M} {g : GL (Fin m) 𝔸} (r : Refines N M (shrink m 1) g) (X : ℝ) : Refines N M (shrink m X) (shrink m X * g) :=
  ⟨by simp, by simpa using r.2, by simp [mul_assoc, r.real_eq, realGL_shrink one_ne_zero], by simpa using r.4⟩

variable (L) in
abbrev power (𝔭 : FPrime (Fld (base n))) (r : ℝ) : L.Div := (r * log (𝔭.p : ℕ)) • 𝔭.div (matrices L) (embeddingInAlgebraicClosure₂ (base n))

theorem posDiv_power (𝔭 : FPrime (Fld (base n))) {r} (p : 0 < r) : PosDiv (power L 𝔭 r) := Height.posDiv_ideal _ _ _ (mul_pos p (Growth.log_prime_pos _))

theorem degree_power (𝔭 : FPrime (Fld (base n))) (r) : ddeg (power L 𝔭 r) = r * log (𝔭.p : ℕ) / fdeg (base n) := by simp [div_eq_mul_inv]

theorem exists_congruentToBoundedModel (P : Layout Pos (Cond (base n))) (d : 0 < δ) : ∃ H, ∃ h > 0, ∀ᶠ q : ℝ × FPrime (Fld (base n)) in atTop ×ˢ cofinite,
    ∃ x : FarPoint (base n), x.IsLinear ∧ x.α ≠ 0 ∧ (density x.g).log = q.1 + log (q.2.p : ℕ) ∧
      ∀ ξ, CongruentToBoundedModel P δ (H * exp (ξ + q.1)) (power L q.2 (h * exp (ξ + q.1))) ((model L n (std n q.1)).scale ξ) ((x.model (matrices L)).scale ξ) := by
  obtain ⟨β, lin, free⟩ := exists_direction n
  obtain ⟨N, nz, all⟩ := (divisible_ne_zero.and (eventually_all.2 fun a => eventually_clusters (matrices L) P.label (P.kind a).2 (half_pos d) free)).exists
  choose C all using all
  obtain ⟨H, high⟩ := Finite.exists_le fun a => P.kind a * C a
  obtain ⟨h, thin, (h0 : 0 < h)⟩ := (((eventually_all.2 fun a => eventually_le_nhds (mul_pos (div_pos d four_pos) (P.kind a).2)).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := .Ioi 0))).exists
  replace lin : intDir (N • β) ∈ linearAt 1 := by convert nsmul_mem lin N using 1; ext; simp [intDir]
  have ne : N • β ≠ 0 := smul_ne_zero nz fun z => zero_ne_one (congrFun (free (a₁ := 0) (a₂ := 1) (by simp [z])) 0)
  have dir {α : Fin (base n) → 𝓞 (Fld (base n))} (z : α ≠ 0) : intDir α ≠ 0 := fun e => z (funext fun i => by simpa [intDir] using congrFun e i)
  have shaped {X : ℝ} (o : 1 ≤ X) : Growth.Shaped X (shrink (base n) X) := Growth.shaped_shrink o (by positivity) le_rfl (le_mul_of_one_le_left (by positivity) one_le_two)
  refine ⟨H, h, h0, ?_⟩
  filter_upwards [((tendsto_side (n := n)).eventually ((eventually_ge_atTop 1).and (eventually_all.2 all))).prod_mk
    ((FPrime.tendsto_p.eventually_gt_atTop N).and ((shaped le_rfl).eventually_refines nz ((linearAt_of_mem (shrink_mem 1)).ge lin) ne))]
  rintro ⟨s, 𝔭⟩ ⟨⟨one, all⟩, large, M, g, α, r, c, mem, sh⟩
  have dens : density (std n s * g) = (𝔭.p : ℕ) * exp s := (refines_shrink r _).density_eq.trans (congrArg₂ _ (congrArg _ c.1) (density_std s))
  have p0 := Integers.prime_pos 𝔭.p
  refine ⟨⟨std n s * g, intDir α⟩, FarPoint.IsLinear.mul_left (x := ⟨g, _⟩) ⟨(sh _ (by positivity) (rpow_inv_natCast_pow (by positivity) (NeZero.ne _))).stable, mem⟩
    (shrink_mem _), dir fun z => by simpa [z] using c.2.2, by rw [dens, log_mul p0.ne' (exp_ne_zero _), log_exp, add_comm], fun ξ a => ?_⟩
  have w0 := (P.kind a).2
  have scale := (levels (matrices L)).scale_width (l := exp ξ * (P.kind a * density (std n s))) (by rw [density_std]; positivity)
  obtain ⟨K, K', akin, alike, low, near⟩ := all a (std n s) (shaped one) (g' := std n s * g) (refines_shrink r _) ⟨⟨1, (pow_one _).symm⟩, c.1, c.2.1, c.2.2⟩
    (Nat.not_dvd_of_pos_of_lt nz.bot_lt large) ((levels (matrices L)).frame (exp ξ * (P.kind a * density (std n s))))
    ((levels (matrices L)).frame (exp ξ * (P.kind a * density (std n s * g)))) (by rw [scale, density_std]; positivity)
    (by rw [scale, dens, (levels _).scale_width (by positivity), density_std]; ring)
  rw [scale, density_std] at low near
  have same := ((alike_model (L := L) (g := std n s) lin (dir ne) (.exp ξ * P.kind a)).comp (exp ξ • P.label ·)).symm
  rw [← FarPoint.model_scale (matrices L) ⟨std n s, _⟩] at akin
  refine ⟨K, K', (akin.trans_alike same).mono (half_le_self d.le), by rwa [FarPoint.model_scale], fun i => ⟨.of_height_le₂ (low i).1 ((low i).2.trans ?_),
    (near (θ := δ / 4) (posDiv_power _ (by positivity)) (by positivity) (smul_le_smul_of_nonneg_right ?_ (𝔭.div_nonneg _ _)) i).trans (by linarith)⟩⟩
  · grw [← high a, exp_add]; exact le_of_eq (by ring)
  · grw [thin a, exp_add]; exact le_of_eq (by ring)

theorem exists_size (X : (RankOneShtuka L n).Sub ι) (pos : 0 < ε) : ∃ C, ∀ᶠ s in atTop, ∀ ξ, HasSize (frob L ξ (value X s)) (C * exp (ξ + s)) ε := by
  obtain ⟨e, gap⟩ := Sht.exists_gap_lt X (half_pos pos)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos pos) (6 * e.weight)
  obtain ⟨H, h, -, all⟩ := exists_congruentToBoundedModel (L := L) e.toLayout d
  refine ⟨Fintype.card e.Slots * H, ?_⟩
  filter_upwards [all.curry, (tendsto_gap X e).eventually_lt_const gap] with s all gap ξ
  obtain ⟨𝔭, x, -, -, -, c⟩ := all.exists
  exact ((c ξ).hasSize d.le _).mono (mul_assoc ..).ge (by rw [FarPoint.gap_frob_of_invariant (invariant_value X s)]; linarith)

theorem exists_congruent {X : (RankOneShtuka L n).Sub ι} (fix : radial L n X) (pos : 0 < ε) : ∃ h > 0, ∀ᶠ q : ℝ × FPrime (Fld (base n)) in atTop ×ˢ cofinite, ∀ ξ,
    distAt (power L q.2 (h * exp (ξ + q.1))) (frob L ξ (value X q.1)) (frob L ξ (value X (q.1 + log (q.2.p : ℕ)))) ≤ ε := by
  obtain ⟨e, gap⟩ := Sht.exists_gap_lt X (div_pos pos three_pos)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (div_pos pos three_pos) (7 * Fintype.card e.Slots + 7 * e.weight + e.kernel.weight + 4)
  obtain ⟨H, h, h0, all⟩ := exists_congruentToBoundedModel (L := L) e.toLayout d
  have later : Tendsto (fun q : ℝ × FPrime (Fld (base n)) => q.1 + log (q.2.p : ℕ)) (atTop ×ˢ cofinite) atTop := tendsto_fst.atTop_add_atTop (FPrime.tendsto_log.comp tendsto_snd)
  have count (t : FarTest L (base n)) : ∀ᶠ q : ℝ × FPrime (Fld (base n)) in atTop ×ˢ cofinite, ∀ x : FarPoint (base n), x.IsLinear → x.α ≠ 0 →
      (density x.g).log = q.1 + log (q.2.p : ℕ) → ∀ ξ, t.value (constants L).incl ((model L n (std n q.1)).scale ξ) ≤
        t.value (constants L).incl ((x.model (matrices L)).scale ξ) + 2 * δ := by
    filter_upwards [later.eventually (eventually_count t d),
      (((tendsto_count (matrices L) t).comp ((tendsto_onePoint _ rfl).comp tendsto_std)).eventually_lt_const (lt_add_of_pos_right _ d)).prod_inl _] with q a b x lin ne eq ξ
    have := neg_lt_of_abs_lt (a x lin ne (sub_eq_zero.2 eq))
    rw [FarPoint.sameCounts_scale, FarPoint.sameCounts_scale]
    simp only [FarPoint.count, Function.comp] at this b; linarith
  have deg : (0 : ℝ) < fdeg (base n) := mod_cast Module.finrank_pos
  refine ⟨h, h0, ?_⟩
  filter_upwards [all, count e.domain, count e.kernel, ((tendsto_gap X e).eventually_lt_const gap).prod_inl _,
    later.eventually (eventually_gap isCompact_singleton (radial_iff.1 fix) gap), (FPrime.tendsto_log.eventually_ge_atTop (H * fdeg (base n) / h / δ)).prod_inr _]
  rintro ⟨s, 𝔭⟩ ⟨x, lin, ne, eq, c⟩ a b old new deep ξ
  grw [(c ξ).distAt_le d.le (posDiv_power _ (by positivity)) (by grw [degree_power, ← deep]; exact le_of_eq (by field_simp)) (a x lin ne eq ξ) (b x lin ne eq ξ),
    FarPoint.gap_frob_of_invariant (invariant_value X _), FarPoint.gap_frob_of_invariant (invariant_value X _)]
  linarith [new x lin ne (sub_eq_zero.2 eq)]

variable {X : (RankOneShtuka L n).Sub ι} (fix : ∀ c, shift L n c X = X)
include fix

theorem eventually_slow (R : ℝ) (pos : 0 < ε) : ∀ᶠ s in atTop, ∀ t, t - s ∈ Set.Icc 0 R → dist (value X s) (value X t) ≤ ε := by
  obtain ⟨e, gap⟩ := Sht.exists_gap_lt X (half_pos pos)
  filter_upwards [eventually_gap (isCompact_Icc (a := 0) (b := R)) (fun c _ => fix c) gap, eventually_forall_ge_atTop.2 ((tendsto_gap X e).eventually_lt_const gap)] with s a b t m
  linarith [b t (sub_nonneg.1 m.1), a (onePoint (std n t)) (isLinear_onePoint (shrink_mem _)) (onePoint_ne _) (by simpa using m),
    e.dist_le_gap (constants L).incl (model L n (std n t)) (value X s) (value X t)]

theorem cauchySeq_value : CauchySeq (value X) := by
  suffices ∀ ε > 0, ∃ Z, ∀ᶠ s in atTop, dist Z (value X s) ≤ 7 * ε from Metric.cauchySeq_iff.2 fun ε p => by
    obtain ⟨Z, h⟩ := this (ε / 15) (by positivity)
    exact (eventually_atTop.1 h).imp fun _ h s a t b => by linarith [h s a, h t b, dist_triangle_left (value X s) (value X t) Z]
  intro ε pos
  obtain ⟨C, size⟩ := exists_size X pos
  obtain ⟨h, h0, cong⟩ := exists_congruent (radial_iff.2 fun c _ => fix c) pos
  obtain ⟨P, early, Q, large, cong⟩ := eventually_prod_iff.1 cong
  have deg : (0 : ℝ) < fdeg (base n) := mod_cast Module.finrank_pos
  obtain ⟨R, R0, long⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop ((C + 1) / (h / fdeg (base n) * (ε / 2))))).exists
  obtain ⟨t, early, slow⟩ := ((eventually_forall_ge_atTop.2 early).and (eventually_slow fix R pos)).exists
  obtain ⟨_, A, a, -, near⟩ := exists_hasSize (value X t) pos
  refine ⟨value X t, ?_⟩
  filter_upwards [size, tendsto_exp_atTop.eventually_ge_atTop (ht A), (tendsto_atTop_add_const_right _ (-(t + R)) tendsto_id).eventually
    ((FPrime.eventually_window large).and ((FPrime.tendsto_sum (Fld (base n)) R0.le).eventually_const_lt long))] with s size low ⟨large, heavy⟩
  obtain ⟨A', a', low', near'⟩ := size 0
  rw [(closedFlow L).zero (closure_value X s)] at near'
  suffices dist A A' ≤ 5 * ε by linarith [dist_triangle4 (value X t) A A' (value X s), dist_comm A (value X t)]
  by_contra! far
  have v (𝔭 : FPrime (Fld (base n))) := posDiv_power (L := L) 𝔭 (r := h * exp (s - log (𝔭.p : ℕ))) (by positivity)
  have sum := sum_loss_le (S := FPrime.window _ R (s + -(t + R))) (fun 𝔭 _ => (v 𝔭).nonneg) (fun 𝔭 _ 𝔮 _ ne => by
    have ⟨_, _⟩ := And.intro (Growth.log_prime_pos 𝔭.p) (Growth.log_prime_pos 𝔮.p)
    simp only [power, FPrime.smul_div_eq]; exact Reduction.prime_inf _ (by positivity) (by positivity) ne) a a'
  grw [← sum_le_sum (f := fun 𝔭 : FPrime (Fld (base n)) => log (𝔭.p : ℕ) / (𝔭.p : ℕ) * (h / fdeg (base n) * (ε / 2)) * exp s), ← sum_mul, ← sum_mul] at sum
  · rw [zero_add] at low'; simp only [id] at heavy
    linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).1 heavy) (exp_pos s)]
  intro 𝔭 m
  have ⟨lo, hi⟩ := FPrime.mem_window.1 m
  have c := cong (early (s - log (𝔭.p : ℕ)) (by linarith)) (large _ _ m) 0
  simp only [(closedFlow L).zero (closure_value X _), zero_add, sub_add_cancel] at c
  have : distAt (power L 𝔭 (h * exp (s - log (𝔭.p : ℕ)))) A A' ≤ 4 * ε := by
    grw [distAt_triangle (v 𝔭) _ (value X (s - log (𝔭.p : ℕ))), distAt_triangle (v 𝔭) _ (value X s) A', c, distAt_le_dist (v 𝔭), distAt_le_dist (v 𝔭),
      dist_triangle A (value X t), near, slow _ ⟨by linarith, by linarith⟩, dist_comm, near']
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (b := ε / 2) (by rw [loss_red_eq (v 𝔭)]; linarith) (v 𝔭).pos.le)
  rw [degree_power, exp_sub, exp_log (Integers.prime_pos _)]; ring

theorem exists_leg₁_of_fixed : ∃ Z, legField L (base n) Z ∧ Sht.leg₁ L (base n) Z = X := by
  obtain ⟨Z, lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_value fix)
  have m : legField L (base n) Z := ((legField L (base n)).closed ι).mem_of_tendsto lim (.of_forall (legField_value X))
  refine ⟨Z, m, (rankOne L n graphs).generic.emb.isometry.injective ?_⟩
  rw [Sht.emb_leg₁ m, emb_rankOne]
  rw [← ulim_const_eq_ultrapowerDiagonal, eq_comm]
  exact ultralimit_eq_iff.2 (tendsto_iff_dist_tendsto_zero.1 (lim.comp graphs.tendsto))

end FormsAsCovers.Cover.ClassField
