import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MatrixSectionDefects
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.BoundedLayers

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Finset Transport Transport.Frame
open Grand.Limit (Divisors IsConvex)
open scoped Grand.GradedComplexes

variable {P : Type} [Divisors P] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {E : Y.Cx H} {σ : Stability (Y.Cx H)} {C θ : ℝ}

theorem sum_gauge_le {z y β I Q} (f : IsSharp (Y.all.rich H) h C z σ) (i : AreImages σ E y k β I Q) (last : IsZero (I k)) (k0 : 0 < k) (pos : 0 < θ) (small : C * θ ≤ 1 / 24) :
    ∑ j ∈ range k, gauge h (θ / k) (Q j) ≤ (2 * sumCost d C + 2 * C ^ 2) * gauge h θ E := by
  have C1 := f.one_le
  let U : Submonoid (Y.all.Alg H) := ⟨⟨injective Y H, mul_mem_injective⟩, 0, 1, Y.all.one le_rfl, isUnit_one, Tests.Filtration.of_one⟩
  obtain ⟨s₀, m₀⟩ : ∃ s, s ∈ injective Y H ∧ s ∈ Y.all.deg H ((θ / k) • h) := by
    obtain ⟨x, m, u⟩ := Y.exists_central ((Y.all.rich H).nef.smul_mem (r := θ / k) (by positivity) f.ample.nef)
    exact ⟨_, ⟨(θ / k) • h, x, m, u, rfl⟩, Tests.Filtration.of_mem ..⟩
  have best j : ∃ s, (s ∈ U ∧ s ∈ Y.all.deg H ((θ / k) • h)) ∧ thinAt h (θ / k) (Q j) ≤ 2 * loss h ((θ / k) • h) s (Q j) := by
    by_contra! n
    have : thinAt h (θ / k) (Q j) ≤ thinAt h (θ / k) (Q j) / 2 := thin_le_of (div_nonneg (thin_nonneg ..) zero_le_two) fun s a b => by linarith [n s ⟨a, b⟩]
    linarith [n s₀ m₀, loss_nonneg h ((θ / k) • h) s₀ (Q j)]
  choose s m l using best
  have sum := sum_loss_le f (moves Y H) i last U m k0 pos small (.refl ((Y.all.rich H).nef.smul_mem (by positivity) f.ample.nef))
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ (by positivity)] at sum
  have mass := i.sum_mass le_rfl
  grw [(σ.proj_additive 0).zero last, sub_zero, le_of_abs_le (Rate.Fast.abs_proj σ 0 E), f.mass_le] at mass
  calc _ ≤ ∑ j ∈ range k, (2 * loss h ((θ / k) • h) (s j) (Q j) + θ * (C * σ.mass (Q j))) := sum_le_sum fun j _ =>
        add_le_add (l j) (mul_le_mul (div_le_self pos.le (mod_cast k0)) (f.le_mass _) (size_nonneg ..) pos.le)
    _ ≤ 2 * (sumCost d C * gauge h θ E) + θ * (C * (2 * (C * size h E))) := by simp only [sum_add_distrib, ← mul_sum]; grw [sum, mass]; rfl
    _ ≤ _ := by unfold Transport.gauge; linarith [mul_nonneg (sq_nonneg C) (show 0 ≤ thinAt h θ E from thin_nonneg ..)]

theorem exists_layers (d : ℕ) [NeZero d] : ∃ c ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃H⦄ ⦃h G : Deg H⦄ ⦃t : Test H⦄ ⦃D⦄ ⦃k : ℕ⦄ ⦃ι : Type⦄ [Fintype ι]
    ⦃b θ : ι → ℝ⦄ ⦃a : ℝ⦄, X.IsBig H → IsAmple (X.self.all.rich H) h → AreSmall X.self (insert (k • G).1 D) (δ • h) → 0 < k → Weighs b θ δ → 0 ≤ a →
    Bounded X t (insert G.1 D) h (fun _ E => a * size h E + gauges h b (θ · / k) E) →
    Bounded X t (insert (k • G).1 D) h fun _ E => c * (a * size h E + gauges h b (2 * θ ·) E) := by
  obtain ⟨C, z, C1, sum, all⟩ := exists_sharp d
  obtain ⟨c, c1, rounds⟩ := ((eventually_ge_atTop C).and (eventually_rounds d 2 C1 sum all)).exists
  have one := C1.trans c1
  have s0 : 0 ≤ sumCost d C := by have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d d; have := slope_pos d; unfold sumCost totalLossCostConstant lensCostConstant rowCost; positivity
  obtain ⟨K, K1, K2, K3⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (2 * c ^ 3)).and (eventually_ge_atTop (2 * c * (2 * sumCost d C + 2 * C ^ 2))))).exists
  refine ⟨K, K1, (48 * c)⁻¹, by positivity, fun P _ X H h G t D k ι _ b θ a big am small k0 w a0 bound Y E fine => ?_⟩
  obtain ⟨σ, f⟩ := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ h am
  have r : Rounds h 2 c σ := rounds big f
  obtain ⟨pos, g, e, dom⟩ := small _ (.inl rfl)
  obtain rfl := Subtype.ext e
  have p : 0 ≤ G.1 := fun x => (nsmul_nonneg_iff k0.ne').1 (pos x)
  have root {n : ℕ} (l : n ≤ k) : Dom (Y.all.rich H) ((48 * c)⁻¹ • h) (n • G) := Dom.of_le (x := n / k * (48 * c)⁻¹) am.nef
    ((dom.smul (x := n / k) (by positivity)).congr (e' := by match_scalars; field_simp)) (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (mod_cast l) k.cast_nonneg))
  have more {D} (s : AreSmall X.self D ((48 * c)⁻¹ • h)) : AreSmall Y D (c⁻¹ • h) := AreSmall.more (Y := Y) (h := h) s am.nef (by simp) (by positivity) (by gcongr; linarith)
  obtain ⟨I, Q, i⟩ := r.exists_images (y := fun _ => (Y.all.cox H).form G) (d := (· • G)) (k := k) (by simp [add_smul]) (fun x y l top => by
    rw [sub_eq_add_neg, ← sub_nsmul _ l]; exact (root (by omega)).of_le am.nef (by gcongr; norm_num)) (r.narrow fine.regular)
  have last := i.last (by rw [prod_const, card_range, form_pow p]; exact (killedByEquation_iff pos).2 (r.kills (more small) fine (.inl rfl)))
  have total := i.sum (additive_value t) le_rfl
  rw [(additive_value t).zero last, sub_zero] at total
  have half j : C * (2 * θ j) ≤ 1 / 24 := by have := w.pos j; grw [c1, w.le j]; field_simp; norm_num
  have w' : Weighs b (θ · / k) (1 / 2) := ⟨w.1, fun j => div_pos (w.pos j) (by positivity), fun j => (div_le_self (w.pos j).le (mod_cast k0)).trans (by nlinarith [half j, w.pos j])⟩
  have thin : ∑ j ∈ range k, gauges h b (fun x => 2 * (θ x / k)) (Q j) ≤ (2 * sumCost d C + 2 * C ^ 2) * gauges h b (2 * θ ·) E := by
    simp only [gauges, ← mul_div_assoc]; rw [sum_comm, mul_sum]
    exact sum_le_sum fun x _ => by have := w.nonneg x; grw [← mul_sum, sum_gauge_le f i last k0 (mul_pos two_pos (w.pos x)) (half x), mul_left_comm]
  have := size_nonneg h E; have := (w.mul two_pos le_rfl).gauges_nonneg (h := h) (E := E)
  dsimp only
  grw [← total, abs_sum_le_sum_abs, sum_le_sum fun j m => have l := mem_range.1 m; have s := i.cokernel r.1 l
    (r.part (more (Layers.small_insert (fun Z m => small Z (.inr m)) p (by simpa using! root k0))) (fine.fewer (Set.subset_insert ..)) s.1 ((killedByEquation_iff p).1 (i.step j l).2.1)
      ((fine.thick.cut (θ := -(Real.pi / 4)) am r.1 (i.quot j l.le).choose_spec.1 ((i.narrow j l.le).below.mono (by linarith [i.le, Real.two_le_pi])) (i.quot j l.le).choose_spec.2.1).1.cut
        (θ := -(Real.pi / 4)) am r.1 (i.step j l).1 ((i.narrow _ l).below.mono (by linarith [i.le, Real.two_le_pi])) (i.between l).above).2).le w' a0 (by positivity) (Layers.bounded_two am bound),
    sum_add_distrib, ← mul_sum, ← mul_sum, i.sum_size r.1 le_rfl, thin, mul_add K]
  exact add_le_add (by grw [← K2]; linarith) (by grw [← K3]; linarith)

end FormsAsCovers.Summit.Far.Long
