import Gln.GaussianModel.FiniteCovers.Converse.Tubes.TypicalPlace
import Gln.GaussianModel.FiniteCovers.Converse.Tubes.LiouvilleOpposition

noncomputable section
namespace FiniteCoverTheory.Converse.Tubes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Topology Metric

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Scene L Z)

theorem exists_radius {α : Type*} {f : Z → α} (h : IsLocallyConstant f) {N : Set Z} (n : N ∈ 𝓝 1) :
    ∃ r > 0, ball 1 r ⊆ N ∧ ∀ z, Z.pos z ∈ Icc 0 1 → ∀ y ∈ ball z r, f y = f z := by
  obtain ⟨r, p, k⟩ := lebesgue_number_lemma_of_metric (Z.isCompact_preimage_pos (isCompact_Icc (a := 0) (b := 1))) h.isOpen_fiber
    fun z _ => mem_iUnion.2 ⟨f z, rfl⟩
  obtain ⟨s, q, l⟩ := Metric.mem_nhds_iff.1 n
  exact ⟨min r s, lt_min p q, (ball_subset_ball (min_le_right ..)).trans l, fun z m y d =>
    (k z m).elim fun _ e => (e (ball_subset_ball (min_le_left ..) d)).trans (e (mem_ball_self p)).symm⟩

theorem Grid.exists_leaf {J k : ℕ} {x ρ r : ℝ} (g : Grid J x ρ) {Λ : Local Z} {G : Λ.Gauss} {F : Leaf G} {T} (t : F.IsTube T) (p : 0 < size G T)
    (h : k < x) (thin : ∀ x ∈ T, ∀ y ∈ T, G.χ x = G.χ y → dist x y < r) : ∃ z, |Z.pos z| ≤ 1 ∧ ∀ i ≤ J, ∀ y ∈ T ∩ above G (g.strip k i),
      ∃ s : ℂ, ‖s‖ ≤ 1 ∧ |(s / g.e).re| ≤ x⁻¹ ∧ dist (z * F.j (i * g.step + s)) y < r := by
  obtain ⟨z, m, s, -, e⟩ := nonempty_of_measureReal_ne_zero p.ne'
  have c := F.exp_mul e (g.centre k - s)
  have px := g.x_pos
  rw [add_sub_cancel] at c
  have b := (g.isPiece G h J.zero_le).subset ⟨_, by simp [Grid.strip, rect, px], c⟩
  refine ⟨_, abs_le.2 ⟨by linarith [b.1], b.2.le⟩, fun i l y ⟨a, u, n, d⟩ => ?_⟩
  have n := g.strip_subset l n
  refine ⟨u - (g.centre k + i * g.step), by linarith [norm_sub_lt g.unit n, div_le_self (a := (1 / 50 : ℝ)) (by norm_num) g.one_le],
    n.1.le.trans (by rw [← one_div]; gcongr; norm_num), thin _ (t.mul _ (t.mul _ m)) y a ?_⟩
  rw [← F.exp_mul c, ← d]; congr 1; ring

theorem hasTubes : S.HasTubes := by
  refine ⟨fun J e O B unit o ⟨c, mem⟩ small ε pos => ?_⟩
  obtain ⟨M, pM, hM, meets⟩ := exists_meets S J B
  obtain ⟨η, hη, reads⟩ := exists_reads S pM hM pos
  obtain ⟨δ, ⟨pδ, lδ⟩, meets⟩ := meets η hη
  obtain ⟨C, pC, costs⟩ := cost_norm_sq_add_redMap_bound (L := L) B pδ
  obtain ⟨r, pr, ball⟩ := Metric.isOpen_iff.1 o c mem
  have near {f : ℝ → ℝ} {r} (c : Continuous f) (h : f 0 < r) : ∀ᶠ t in 𝓝[>] 0, f t < r :=
    ((c.tendsto 0).eventually_lt_const h).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, narrow, pρ, lρ⟩ := ((near (f := fun ρ => 3 * (J * ρ)) (by fun_prop) (by simpa using pow_pos hη.1 2)).and (Ioo_mem_nhdsGT pr)).exists
  have short {s} (m : s ∈ O) : J * ‖s‖ ≤ 1 / 20 ∧ ‖s‖ ≤ 1 / 20 := by
    have := (small s m).2
    rw [← one_div, lt_div_iff₀ (by positivity)] at this
    constructor <;> linarith [norm_nonneg s, show 0 ≤ J * ‖s‖ by positivity]
  have mass : S.c.κTotal (above S.gauss (rect e c (ρ / 100) (ρ / 100))) ≠ 0 :=
    S.support (Complex.isOpenMap_exp _ isOpen_rect) ⟨_, c, by simpa [rect], rfl⟩ (by simp)
  obtain ⟨δ', cheap, pδ', lδ'⟩ := ((((ENNReal.continuous_ofReal.comp' (f := fun d : ℝ => 5 * (2 * C * d / (ρ * δ ^ 2))) (by fun_prop)).tendsto
    0 |>.eventually_lt_const (u := S.c.κTotal (above S.gauss (rect e c (ρ / 100) (ρ / 100)))) (by simpa using mass.bot_lt)).filter_mono
      nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT pδ)).exists
  refine ⟨δ', pδ', .of_forall fun x V Λ Ξ label P N nhd => ?_⟩
  have px : 0 < x := one_pos.trans_le P.one_le
  obtain ⟨R, one, scores, steps⟩ := P.global.out
  choose f int nonneg total loss using fun j => (costs one scores (fun t => ⟨(steps t).1, (steps t).2.1⟩) (fun t => S.c.C.neutral (P.const j t).1)
    (P.moment j) ((P.opposite j).trans lδ')).le (K := C * δ') (by grw [pow_le_pow_right₀ one (show 2 ≤ 4 by norm_num)]; exact le_of_eq (by field))
  obtain ⟨step, close, v, ⟨loc, per, reg, nonneg, loss⟩, big⟩ := exists_place S unit (c := c) (a := ρ / 100) (by positivity) P.one_le
    (S.c.isLocal.and (S.periods.and (S.regular.and ((ae_all_iff.2 nonneg).and (ae_all_iff.2 loss)))))
    (((int 0).fun_add (int 1)).div_const (ρ * δ ^ 2))
    (by filter_upwards [nonneg 0, nonneg 1] with v a b using div_nonneg (add_nonneg a b) (by positivity))
    (lt_of_le_of_lt (by rw [integral_div, integral_add (int 0) (int 1)]; gcongr; linarith [total 0, total 1]) cheap)
  rw [mem_closedBall] at close
  have inO : step ∈ O := ball (mem_ball.2 (by linarith))
  let g : Grid J x ρ := ⟨e, step, unit, P.one_le, pρ, by nlinarith [hη.1, hη.2], (short inO).1⟩
  obtain ⟨t, -, deep, big⟩ := ENNReal.lt_iff_exists_real_btwn.1 big
  obtain ⟨deep, pt⟩ := ENNReal.ofReal_lt_ofReal_iff'.1 deep
  obtain ⟨γ, even, per⟩ := per (by
    obtain ⟨z, ⟨s, m, k⟩, supp⟩ := Measure.nonempty_inter_support_of_pos big.bot_lt
    have m : s ∈ O := ball (mem_ball.2 (by
      linarith [dist_triangle s step c, dist_eq_norm s step, norm_sub_lt unit m, div_le_self (a := ρ / 100) (by positivity) P.one_le]))
    have p : Z.pos z ∈ Ioo 0 (Real.log 2) := by
      rw [pos_of_exp k]; constructor <;> linarith [(small s m).1, (short m).2, s.re_le_norm, Real.log_two_gt_d9]
    exact ⟨z, (loc.support (by rintro rfl; simp at p)).1 supp, p⟩)
  have colour := P.locally.comp_continuous S.T.galois.continuous
  obtain ⟨r, pr, inN, same⟩ := exists_radius colour nhd
  obtain ⟨T, n, tube, dis, thin, fill⟩ := exists_tubes even pr
  have pa : 0 < ρ * x * t := by positivity
  have reg := reg fun z => by simp [z] at big
  obtain ⟨k, τ, lt, heavy, β, oβ, mβ, meet, neg⟩ := meets (g := g) (F := .conj even) narrow.le P lδ' ⟨reg, loc, fun z a b => by
    obtain ⟨u, rfl⟩ := per z a b
    obtain ⟨s, rfl⟩ := expUnit_surjective u
    exact ⟨s, rfl⟩, pt, big, tube, dis, n, fill⟩ fun j => by
      have : f j v ≤ f 0 v + f 1 v := (Finset.single_le_sum (f := (f · v)) (fun j _ => nonneg j) (Finset.mem_univ j)).trans_eq (Fin.sum_univ_two _)
      rw [div_div, div_lt_iff₀ (by positivity)] at deep
      exact le_of_mul_le_mul_left (by linarith [loss j reg _ pa]) pa
  obtain ⟨z, low, leaf⟩ := g.exists_leaf (tube τ) heavy lt (thin τ)
  obtain ⟨φ, h⟩ := reads (σ := S.T.galois z) P (lδ'.trans lδ) oβ mβ (fun i : Fin (J + 1) => meet i i.is_le) neg fun i y n => by
    have m := mem_of_slab_ne_zero n
    obtain ⟨s, -, -, d⟩ := leaf i i.is_le y m
    exact (same y (Ioo_subset_Icc_self ((g.isPiece _ lt i.is_le).subset m.2)).out _ d).symm.trans
      (((colour.comp_continuous (continuous_const.mul (Leaf.conj even).continuous)).apply_eq_of_preconnectedSpace _ 0).trans (by simp [Leaf.conj]))
  refine ⟨φ, z, γ, step, inO, low, h.zero, h.applyLeNegHalfNoise, h.laws, fun i l y a c m k => h.le ⟨i, by lia⟩ y a c m fun w n => ?_⟩
  obtain ⟨s, p, q, d⟩ := leaf i l.le w (mem_of_slab_ne_zero n)
  simpa only [mul_inv_cancel_left] using k s p q ((z * (γ * S.ι (expUnit (i * step + s)) * γ⁻¹))⁻¹ * w)
    (inN (by rw [mem_ball', ← dist_mul_left (z * (γ * S.ι (expUnit (i * step + s)) * γ⁻¹)), mul_inv_cancel_left, mul_one]; exact d))

end FiniteCoverTheory.Converse.Tubes
