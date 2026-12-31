import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.UniformBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.FrameChange

namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Filter Topology Grand Grand.𝔸
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss graph)
open FormsAsCovers.Summit.Exact (Pulls)
open scoped Matrix.Norms.Operator

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {f : Lattices n N → ℝ} {σ ε : ℝ}

theorem real_mem {x : Frame n} (m : x ∈ frames n) : (x.1, 1) ∈ frames n := by
  refine mem_linearGL_parts.2 ⟨?_, ?_⟩
  · simpa [Frame.toGL, Cusp.realGL_adelic] using (mem_linearGL_parts.1 m).1
  · simp [Frame.toGL, adelic, Chain.join]

variable [NeZero N]

variable (n N) in
def slight : Filter (frames n) := (𝓝 1).comap (·.1.1.1) ⊓ 𝓟 {x | (mark N x.1).2 = 1}

theorem tendsto_slight : Tendsto (fun x : frames n => ‖x.1.1.1 - 1‖) (slight n N) (𝓝 0) := (tendsto_iff_norm_sub_tendsto_zero.1 tendsto_comap).mono_left inf_le_left

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem span_real {x y : Frame n} (e : (mark N x).2 = (mark N y).2) : span N (x * (x.1⁻¹ * y.1, 1)) = span N y := by
  obtain ⟨⟨_, _⟩, _, _⟩ := x, y
  simp_all [span, mark]

variable [NeZero n]

theorem IsSmooth.uniform (h : IsSmooth f) (R : ℝ) (pos : 0 < ε) : ∀ᶠ x in slight n N, ∀ y ∈ frames n, size y.1 ≤ R → |Fibres.moved x f (span N y) - f (span N y)| ≤ ε := by
  obtain ⟨c, M, -, near⟩ := exists_net (fun h : frames n => h.1.1) (fun h => (mark N h.1).2) (o := 1) rfl (δ := 40⁻¹) (by simp)
  have real {x y : Frame n} (a : x ∈ frames n) (b : y ∈ frames n) : (x.1⁻¹ * y.1, 1) ∈ frames n := by simpa using real_mem (mul_mem (inv_mem a) b)
  choose C lip using fun l => h _ (c l).2
  have lim l : Tendsto (fun x : frames n => ‖(c l).1.1⁻¹.1‖ * ‖x.1.1.1 - 1‖ * R) (slight n N) (𝓝 0) := by
    simpa using ((tendsto_slight (n := n) (N := N)).const_mul ‖(c l).1.1⁻¹.1‖).mul_const R
  filter_upwards [(eventually_all_finset (.range ⌈(2 * R) ^ M⌉₊)).2 fun l _ => ((lim l).eventually_le_const (u := 40⁻¹) (by simp)).and
    (((lim l).const_mul |C l|).eventually_le_const (u := ε) (by simpa)), (mem_inf_of_right (mem_principal_self _) : _ ∈ slight n N)] with x small (level : _ = _) y m le
  obtain ⟨l, early, same, close⟩ := near ⟨y, m⟩
  have := size_pos y.1
  obtain ⟨a, b⟩ := small l (Finset.mem_range.2 (Nat.lt_ceil.2 ((lt_add_one _).trans_le (early.trans (by gcongr)))))
  have dist : ‖((c l).1.1⁻¹ * (x.1 * y).1).1 - ((c l).1.1⁻¹ * y.1).1‖ ≤ ‖(c l).1.1⁻¹.1‖ * ‖x.1.1.1 - 1‖ * R :=
    le_of_eq_of_le (by simp only [Prod.fst_mul, Units.val_mul, mul_sub, sub_mul, mul_one, mul_assoc]) (norm_mul_le_of_le (norm_mul_le ..) ((le_max_left ..).trans le))
  have one := close.trans (by norm_num : _ ≤ (20⁻¹ : ℝ))
  have two := (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add (dist.trans a) close).trans (by norm_num : _ ≤ (20⁻¹ : ℝ)))
  have m₁ := real (c l).2 m; have m₂ := real (c l).2 (mul_mem x.2 m)
  have p := lip l _ _ m₁ m₂ one two; have q := lip l _ _ m₂ m₁ two one
  rw [span_real same, span_real (y := x.1 * y) (by rw [map_mul, Prod.snd_mul, level, one_mul]; exact same)] at p q; rw [norm_sub_rev] at p
  have := mul_le_mul (le_abs_self (C l)) dist (norm_nonneg _) (abs_nonneg _)
  rw [Fibres.moved, smul_span, abs_le]; constructor <;> linarith

theorem Falls.sub {g : Lattices n N → ℝ} {A B C e} (h : Falls f A e) (k : Falls g B e) (a : A ≤ C) (b : B ≤ C) : Falls (f - g) (2 * C) e := by
  refine ⟨by linarith [h.1], fun z ne => ?_⟩
  wlog l : |g z| ≤ |f z| generalizing f g A B
  · simpa only [Pi.sub_apply, abs_sub_comm] using this k h b a (sub_ne_zero.2 (sub_ne_zero.1 ne).symm) (le_of_not_ge l)
  refine (h.2 z fun o => ne (by simpa [o] using l)).imp fun y => .imp_right (.imp_right fun h => ?_)
  have := size_pos y.1
  grw [Pi.sub_apply, abs_sub, l]; linarith

theorem IsRapid.sub {g : Lattices n N → ℝ} (w : IsRapid f σ) (v : IsRapid g σ) : IsRapid (f - g) σ := by
  refine ⟨fun x m => ?_, (Function.support_sub ..).trans (Set.union_subset w.2 v.2), fun e => ⟨_, (w.3 e).choose_spec.sub (v.3 e).choose_spec le_sup_left le_sup_right⟩⟩
  obtain ⟨⟨A, h⟩, B, k⟩ := And.intro (w.1 x m) (v.1 x m)
  exact ⟨A + B, fun g g' a b p q => by have := k g' g b a q p; rw [norm_sub_rev] at this; simp only [Pi.sub_apply]; linarith [h g g' a b p q]⟩

theorem IsSpecial.test_sub {P : Type} [Divisors P] {pr : P → Pair n} {Z g d} [NeZero d] (h : IsSpecial Z N pr) (w : IsRapid f σ) (v : IsRapid g σ) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → ∀ M, T.LiesOn Z M → test pr T (f - g) Z χ M = test pr T f Z χ M - test pr T g Z χ M := h.1.of_inner <| by
  have W := ChartNet.of h.charts
  obtain ⟨⟨_, _, b⟩, _, adm⟩ := And.intro W.bounded (admits_atlas h.fibre σ)
  filter_upwards [h.test_eq_net_test rfl W w, h.test_eq_net_test rfl W v, h.test_eq_net_test rfl W (w.sub v), eventually_inner_of_rich (W.net.linear b adm h.fibre.convexOn (W.rapid w) (W.rapid v) 1 (-1))]
    with I x y z k a χ t using I.forall_iff.2 fun M => by simpa [x t, y t, z t, ← sub_eq_add_neg] using k a _ (I.isTest_iff.2 t) M (I.liesOn M)

theorem IsRapid.uniform (w : IsRapid f σ) (e : ℕ) (pos : 0 < ε) : ∀ᶠ x in slight n N, Falls (Fibres.moved x f - f) ε e := by
  obtain ⟨C, falls⟩ := w.3 (e + 1)
  have := falls.1
  obtain ⟨R, big, pR⟩ := (((tendsto_id.const_mul_atTop pos).eventually_ge_atTop (2 * (2 ^ (e + 1) * C))).and (eventually_gt_atTop 0)).exists
  filter_upwards [w.1.uniform R (ε := ε / R ^ e) (by positivity),
    tendsto_slight.eventually_le_const (u := 2⁻¹) (by simp)] with x close near
  have two : size x.1⁻¹.1 ≤ 2 := (max_comm ..).trans_le (size_le near)
  have := size_pos x.1⁻¹.1
  refine ⟨pos, fun z ne => ?_⟩
  obtain ⟨y, m, rfl, le⟩ := ((falls.moved x).sub (C := 2 ^ (e + 1) * C) falls (by gcongr) (le_mul_of_one_le_left falls.1.le (one_le_pow₀ one_le_two))).2 z ne
  have := size_pos y.1
  refine ⟨y, m, rfl, (le_total (size y.1) R).elim (fun l => ?_) fun l => le_of_mul_le_mul_right (le_trans ?_ (le.trans big)) pR⟩
  · grw [Pi.sub_apply, close y m l, l, mul_div_cancel₀ _ (by positivity)]
  · grw [id, l, pow_succ, mul_right_comm]

theorem exists_continuous [IsGauss (Fld n)] {Q : Type} [Divisors Q] {pr : Q → Pair n} (h : Infinity.True.IsFamily pr) (rank : 2 ≤ frank n) :
    ∃ H : Q → ℝ, IsConvex H ∧ ∀ (d : ℕ) [NeZero d], ∃ q : ℕ, ∀ {f : Lattices n N → ℝ} {σ}, IsRapid f σ → ∀ ε > 0, ∀ᶠ x in slight n N, spot (span N x.1) = 0 →
      ∀ {P : Type} [Divisors P] {ρ : P → Q} {pr' : P → Pair n} {Z}, Pulls ρ → IsSpecial Z N (fun p => pr (ρ p)) → IsSpecial Z N pr' →
        IsMoved (fun p => (pr' p).chain) (fun p => (pr (ρ p)).chain) (fun p => graph (pr' p).det) (fun p => graph (pr (ρ p)).det) x →
          ∀ᶠ T in theories P d, ∀ R ≥ (1 : ℝ), R • T.H - H ∘ ρ ∈ T.Nef → ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ →
            T.IsTest (T.LiesOn Z) (ε * R ^ q * a) (test pr' T f Z χ - test (fun p => pr (ρ p)) T f Z χ) := by
  refine (exists_norm_falls N h rank).imp fun H => .imp_right fun k d _ => ?_
  obtain ⟨e, q, E, k⟩ := k d
  refine ⟨q, fun {f σ} w ε pos => ?_⟩
  obtain ⟨δ, pδ, lt⟩ := exists_pos_mul_lt pos E
  filter_upwards [w.uniform e pδ] with x small zero P _ ρ pr' Z pulls z z' m
  have v : IsRapid (moved x f) σ := by simpa [zero] using w.moved x
  filter_upwards [k pulls z (v.sub w) small, z'.test_moved z m w, z.test_sub v w] with T k move sub R one nef a χ t
  have := t.2
  have eq M o : (test pr' T f Z χ - test (fun p => pr (ρ p)) T f Z χ) M = _ := (congrArg (· - _) (move t M o).symm).trans (sub t M o).symm
  replace k := (k R one nef t).of_le (a := ε * R ^ q * a) (by grw [mul_right_comm E, lt])
  exact ⟨fun _ _ _ e a b c => by rw [eq _ a, eq _ b, eq _ c]; exact k.1 e a b c, k.2, fun o => eq _ o ▸ k.le o⟩

end FormsAsCovers.Summit.Fibres
