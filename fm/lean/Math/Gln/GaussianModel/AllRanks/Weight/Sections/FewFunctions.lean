import Gln.GaussianModel.AllRanks.Weight.Sections.Heights
import Gln.GaussianModel.MaassForms.Descent.Counting.LinearGrowth
import Gln.GaussianModel.MaassForms.Curve.Ideals
import Gln.GaussianModel.Foundations.Places.Main
import Gln.GaussianModel.Foundations.Sheaves.Main

noncomputable section

namespace Grand.Sections

open GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Filter Topology Finset Sheaf Real

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {B : Ω.Sub Unit} {ε σ : ℝ}

theorem exists_cells [World Ω] [Sheaves Ω] [Places Ω] [IsRich Ω] {C : Maass.Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) (b : Bdl B) (p : 0 < ε) :
    ∃ μ > 0, ∃ J : ℕ → Ω.Place → ℝ, (Pairwise fun x y => ∀ᵐ q, J x q = 0 ∨ J y q = 0) ∧ ∀ x, IsIdeal (J x) ∧ ∫ q, J x q = μ ∧
      ∃ X, Neutral X ∧ rk X = rk B ∧ (∀ S, On S B → On S X) ∧ van (J x) X B ≤ ε * μ := by
  obtain ⟨α, h, q⟩ := ((W.distAt_val B p).and thin_mass_pos).exists
  obtain ⟨y, r, d⟩ := Divisor.exists_disjoint_cells α (p := v.Rational) ((Points.unbounded v.base).mono fun _ ⟨g, e⟩ => e ▸ v.rational_base.smul g)
  refine ⟨_, q, fun x => Places.order (W.div (α.about (y x))), fun x z n => ?_, fun x => ?_⟩
  · filter_upwards [Places.order_inf (W.div_nonneg (α.about (y x))) (W.div_nonneg (α.about (y z))), Places.order_add (le_refl (0 : Ω.Div)) le_rfl] with s e o
    rw [← W.div_inf, show α.about (y x) ⊓ α.about (y z) = 0 from (d n).eq_bot, map_zero] at e
    rw [add_zero] at o
    grind
  have i : IsIdeal (Places.order (W.div (α.about (y x)))) := ⟨Places.integrable_order _, .of_forall (Places.order_nonneg _)⟩
  have deg : ddeg (W.div (α.about (y x))) = α.mass := by simpa using W.divisorDegree_div ((r x).div α)
  have m := (Places.integral_order (W.div_nonneg _)).trans deg
  have k := W.neutral_iff.2 (v.const_val (r x) (W.field B))
  have e : rk (v.val (y x) B) = rk B := (v.val _).rk_eq (W.field B)
  refine ⟨i, m, _, k, e, fun _ => (v.val _).on (W.field B), ?_⟩
  have u := h _ (r x)
  rw [distAt, Places.lenAt_eq_lenMod _ (W.div_nonneg _) (Class.prod _ b k.1), sheaf_prod b k.1, ← Lin.Sub.sup_eq_map, deg, e, sub_sub, sub_le_iff_le_add,
    div_le_iff₀ q] at u
  rw [van_eq i b, m, sup_comm]
  nlinarith

theorem corank_inf_le [Tensor Ω] (K : ℕ → Ω.Sub Unit) (s : Finset ℕ) : 1 - rk (s.inf K) ≤ ∑ a ∈ s, (1 - rk (K a)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [inf_cons, sum_cons]; linarith [rk_sup_add_inf (K a) (s.inf K), rk_le_one (K a ⊔ s.inf K)]

theorem exists_const_excess_join_le [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Maass.Curve Ω G P} {v : C.Var} (top : ∀ ⦃ι : Type⦄ [Finite ι] (A : Ω.Sub ι), v.field A)
    (b : v.Subbundle₃ B) (t : B ≠ ⊤) (p : 0 < σ) : ∀ᶠ n in atTop, ∀ R g, Spaced R g → On R B →
      ∃ K, v.const K ∧ exc K (join g B n) ≤ σ * (1 - rk B) ^ n ∧ 1 - rk K ≤ ((1 + σ) * (1 - rk B)) ^ n := by
  replace top : v.field = ⊤ := top_unique fun _ _ A _ => top A
  let _ := Slopes.world top
  have W : v.IsFunctionFieldOf := Slopes.functionFieldOfVariable top
  have u := unit_pos t
  obtain ⟨δ, (pos : 0 < δ), l₁, l₂, l₃⟩ := (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) |>.and <| nhdsWithin_le_nhds <|
    (eventually_le_nhds one_pos).and <| (eventually_le_nhds (half_pos p)).and <|
      ((by fun_prop : Continuous fun δ => exp (2 * δ)).tendsto 0).eventually_lt_const (u := 1 + σ) (by simpa)).exists
  obtain ⟨ε, q, cell⟩ := Counting.exists_cell (Ω := Ω) u (by simp) pos l₁
  obtain ⟨μ, m, J, dis, h⟩ := exists_cells W (W.bdl_iff.2 b) q
  choose i mass X x r o near using h
  obtain ⟨M, big⟩ := exists_nat_gt (v.ht B / (1 - rk B) / (δ * μ))
  have M0 : (0 : ℝ) < M := lt_of_le_of_lt (by have := v.ht_nonneg b; positivity) big
  rw [div_lt_iff₀ (by positivity)] at big
  filter_upwards [eventually_gt_atTop 0, ((tendsto_self_mul_const_pow_of_lt_one (by positivity) ((div_lt_one (by positivity)).2 l₃)).const_mul (M : ℝ)).eventually_le_const
    (u := 1) (by simp)] with n n0 small R g d ob
  choose K k c z using fun y => cell (fun a => perm (g a) B) (J y) μ n n0 (i y) (fun _ => W.bdl_iff.2 (by simpa)) (by simp) (d.copies.indep ob ob) fun a _ =>
    ⟨perm (g a) (X y), by simpa using x y, by simpa using r y, fun S h => on_perm.2 (o y _ (on_perm.1 h)), by simpa using near y⟩
  have N : Neutral ((range (M * n)).inf K) := Class.finsetInf _ fun y _ => k y
  refine ⟨_, W.neutral_iff.1 N, ?_, ((corank_inf_le ..).trans (sum_le_sum fun y _ => c y)).trans ?_⟩
  · have e := excess_mul_integral_le (IsIdeal.sum (s := range (M * n)) fun y _ => i y) N (W.bdl_iff.2 (bdl_join_of_bdl (g := g) (n := n) b))
    rw [van_sum (fun y _ => i y) (dis.set_pairwise _), W.ht_eq, ht_join b t d ob] at e
    have w := sum_le_sum (s := range (M * n)) fun y m => (van_mono (i y) (k y).1 (inf_le m) _).trans (z y)
    simp only [Finset.sum_apply, MeasureTheory.integral_finsetSum _ fun y _ => (i y).1, mass, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul] at e w
    grw [big] at e
    grw [show σ ≥ 2 * δ by linarith]
    exact le_of_mul_le_mul_right (by unfold join at e ⊢; linarith) (show 0 < M * n * μ by positivity)
  · rw [div_pow, ← mul_assoc, ← mul_div_assoc, div_le_one (by positivity), ← exp_nat_mul, mul_comm _ (2 * δ)] at small
    grw [mul_pow, ← small]
    simp [mul_assoc]

end Grand.Sections
