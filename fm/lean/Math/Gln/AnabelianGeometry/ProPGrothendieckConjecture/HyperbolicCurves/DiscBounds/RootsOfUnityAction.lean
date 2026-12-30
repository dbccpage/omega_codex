import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime]
theorem s3_mul {a b : Qb p} (h : ‖a - 1‖ < 1) (k : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  rw [show a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)))
  rw [norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h k.le
theorem s3_both {a : Qb p} (h : ‖a‖ < 1) : ‖a - 1‖ = 1 := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using h.ne), norm_neg, norm_one, max_eq_right h.le]
theorem s3_n1 {μ : Qb p} (h : μ ^ p = 1) : ‖μ‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg μ) (Fact.out : p.Prime).ne_zero).1 (by rw [← norm_pow, h, norm_one])
theorem exists_pow_eq_of_pow_prime_eq_one {μ ν : Qb p} (h : μ ^ p = 1) (n : μ ≠ 1) (k : ν ^ p = 1) : ∃ i, μ ^ i = ν := by
  have : IsPrimitiveRoot μ p := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime h n)
  obtain ⟨i, -, e⟩ := this.eq_pow_of_pow_eq_one k
  exact ⟨i, e⟩
theorem s3_le {μ ν : Qb p} (h : μ ^ p = 1) (n : μ ≠ 1) (k : ν ^ p = 1) : ‖1 - ν‖ ≤ ‖1 - μ‖ := by
  obtain ⟨i, rfl⟩ := exists_pow_eq_of_pow_prime_eq_one h n k
  clear k
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 1 - μ ^ (i + 1) = (1 - μ ^ i) + μ ^ i * (1 - μ) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by rw [norm_mul, norm_pow, s3_n1 h, one_pow, one_mul]))
theorem s3_poly {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p) : ∃ (q : (Qb p)[X]) (U : Set (Qb p)), 1 ∈ U ∧ (∀ w ∈ U, ‖q.eval w - 1‖ < 1 ∧ ∀ μ, μ ^ p = 1 → μ * w ∈ U → μ = 1) ∧
    ∀ w, ‖w ^ p - 1‖ ^ (p - 1) * p ^ p < 1 → (w ∈ U ∨ ‖q.eval w‖ < 1) ∧ ∃ μ, μ ^ p = 1 ∧ μ * w ∈ U := by
  classical
  have pp : p.Prime := Fact.out
  have z1 : ζ ≠ 1 := hζ.ne_one pp.one_lt
  set l := ‖1 - ζ‖
  have l0 : 0 < l := norm_pos_iff.2 (sub_ne_zero.2 z1.symm)
  have le : ∀ μ : Qb p, μ ^ p = 1 → μ ≠ 1 → ‖1 - μ‖ = l := fun μ h n => (s3_le hζ.pow_eq_one z1 h).antisymm (s3_le h n hζ.pow_eq_one)
  have lp : l ^ (p - 1) * p = 1 := by
    have e : p - 1 + 1 = p := Nat.sub_add_cancel pp.one_le
    have a := congrArg norm (IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := p - 1) (μ := ζ) (by rw [e]; exact hζ))
    rw [norm_prod, Finset.prod_congr rfl (g := fun _ => l) fun k m => le _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
      (hζ.pow_ne_one_of_pos_of_lt k.succ_ne_zero (by have := Finset.mem_range.1 m; omega)), Finset.prod_const, Finset.card_range, ← Nat.cast_add_one, e] at a
    rw [a, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, inv_mul_cancel₀ (by exact_mod_cast pp.ne_zero)]
  let R := (nthRootsFinset p (1 : Qb p)).erase 1
  have hR : ∀ μ ∈ R, μ ^ p = 1 ∧ μ ≠ 1 := fun μ m => ⟨(mem_nthRootsFinset pp.pos 1).1 (Finset.mem_of_mem_erase m), Finset.ne_of_mem_erase m⟩
  refine ⟨∏ μ ∈ R, C (1 - μ)⁻¹ * (X - C μ), {w | ‖w - 1‖ < l}, by simpa using l0, fun w m => ⟨?_, fun μ h k => ?_⟩, fun w h => ?_⟩
  · rw [eval_prod]
    refine Finset.prod_induction _ (fun a => ‖a - 1‖ < 1) (fun _ _ => s3_mul) (by simp) fun μ k => ?_
    have := sub_ne_zero.2 (hR μ k).2.symm
    rw [show eval w (C (1 - μ)⁻¹ * (X - C μ)) - 1 = (w - 1) / (1 - μ) by simp; field_simp; ring, norm_div, le μ (hR μ k).1 (hR μ k).2]
    exact (div_lt_one l0).2 m
  · by_contra n
    refine (le μ h n).not_lt ?_
    rw [show 1 - μ = -(μ * w - 1) + μ * (w - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_neg]) (by rwa [norm_mul, s3_n1 h, one_mul]))
  obtain ⟨μ, a, b⟩ : ∃ μ : Qb p, μ ^ p = 1 ∧ ‖w - μ‖ < l := by
    by_contra! n
    refine h.not_ge ?_
    have e := congrArg (fun r => ‖eval w r‖) (X_pow_sub_one_eq_prod pp.pos hζ)
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C, norm_prod] at e
    have : l ^ p ≤ ‖w ^ p - 1‖ := by
      rw [e]
      conv_lhs => rw [← hζ.card_nthRootsFinset, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => l0.le) fun μ m => n μ ((mem_nthRootsFinset pp.pos 1).1 m)
    calc (1 : ℝ) = (l ^ p) ^ (p - 1) * p ^ p := by rw [← pow_mul, mul_comm p, pow_mul, ← mul_pow, lp, one_pow]
      _ ≤ _ := by gcongr
  have m0 : μ ≠ 0 := norm_pos_iff.1 (by rw [s3_n1 a]; exact one_pos)
  refine ⟨(eq_or_ne μ 1).imp (fun e => by subst e; exact b) fun n => ?_, μ⁻¹, by rw [inv_pow, a, inv_one], ?_⟩
  · have m : μ ∈ R := Finset.mem_erase.2 ⟨n, (mem_nthRootsFinset pp.pos 1).2 a⟩
    have f : ∀ ν ∈ R, ‖eval w (C (1 - ν)⁻¹ * (X - C ν))‖ = ‖w - ν‖ / l := fun ν k => by
      rw [← le ν (hR ν k).1 (hR ν k).2]; simp [div_eq_inv_mul]
    rw [eval_prod, norm_prod, ← Finset.mul_prod_erase _ _ m]
    refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (by rwa [f μ m, div_lt_one l0]) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ν k => ?_)
    have k := Finset.mem_of_mem_erase k
    rw [f ν k, div_le_one l0, show w - ν = (w - μ) + (-(1 - μ) + (1 - ν)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le b.le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_neg, le μ a n]) (le ν (hR ν k).1 (hR ν k).2).le)))
  · change ‖μ⁻¹ * w - 1‖ < l
    rwa [show μ⁻¹ * w - 1 = μ⁻¹ * (w - μ) by field_simp, norm_mul, norm_inv, s3_n1 a, inv_one, one_mul]
variable {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {V : X.ValuationRings}
theorem s3_kill (hp : p ≠ 2) (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) {ρ : Qb p} {b f : X.Ω} (sh : IsSheetOverDisc X t B J V ρ b) (gr : ∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), f ∈ W) :
    ∃ n : ℕ, ∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), ‖X.ev W b‖ < 1 → ‖X.ev W b ^ n * X.ev W f‖ < 1 := by
  obtain ⟨c, ec, z, g⟩ := rankOnePlace_chart rc.1 (X.ev V t) sh.1 1 rankOnePlace_un1
  have h : PadicSimpsonCocycles.IsChartInSheetDisc t B J c V ρ b := ⟨sh, ft, rc, _, _, by simp, le_rfl, ec⟩
  have r0 := norm_pos_iff.2 sh.1
  have eT : c.τ 0 = X.c ρ⁻¹ * (t - X.c (X.ev V t)) := by
    rw [sub_eq_of_eq_add' ec, ← mul_assoc, ← map_mul, inv_mul_cancel₀ sh.1, map_one, one_mul]
  have Y : ∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), W ∈ c.Y := fun W m => by
    have a := sub_mem m.2.1 (c_mem_valuationSubring m.1 (X.ev V t))
    refine ⟨m.1, eT ▸ mul_mem (c_mem_valuationSubring m.1 _) a, by simp [z], ?_, by simp [g]⟩
    rw [eT, place_ev_c_mul m.1 _ a, place_ev_sub m.1 m.2.1 (c_mem_valuationSubring m.1 _), placeValue_const m.1, norm_mul, norm_inv, inv_mul_le_one₀ r0]
    exact mem_closedBall_iff_norm.1 m.2.2
  obtain ⟨K, hK⟩ := rankOnePlace_bd padicSimpson_w0.gm hp z (fun W (m : W ∈ c.Y) => gr W (chartPlaces_subset_placesOver_closedBall h m)) padicSimpson_w0.ev
  obtain ⟨δ, d1, hd⟩ := exists_norm_eval_sq_sub_le_lt_one h padicSimpson_w0.gm hp
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (hd V (Y V sh.2.1.1))
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one d0 d1).mul_const K).eventually (eventually_lt_nhds (b := 1) (by simp))).exists
  refine ⟨n, fun W m l => lt_of_le_of_lt ?_ hn⟩
  have a := hd W (Y W m)
  rw [show X.ev W b ^ 2 - X.ev W b = X.ev W b * (X.ev W b - 1) by ring, norm_mul, s3_both l, mul_one] at a
  rw [norm_mul, norm_pow]
  gcongr
  exact (hK W (Y W m)).2
theorem s3_root {y : X.Ω} {s : X.Au} (h : s (y ^ p) = y ^ p) : ∃ μ : Qb p, μ ^ p = 1 ∧ s y = X.c μ * y := by
  by_cases y0 : y = 0
  · exact ⟨1, one_pow _, by simp [y0]⟩
  have e : (s y / y) ^ p = 1 := by rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ y0)]
  obtain ⟨μ, k⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (IsAlgebraic.of_pow (R := Qb p) (Fact.out : p.Prime).pos (e ▸ isAlgebraic_one))
  exact ⟨μ, X.c.injective (by rw [map_pow, k, e, map_one]), by rw [k, div_mul_cancel₀ _ y0]⟩
end
end ProPGrothendieck.HyperbolicCurves
