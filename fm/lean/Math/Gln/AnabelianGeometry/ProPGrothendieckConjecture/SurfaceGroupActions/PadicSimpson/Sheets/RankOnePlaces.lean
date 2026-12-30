import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.ApproximateIdempotent
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem rankOnePlace_arch {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {y : X.Ω} (h : V.valuation y < 1) (x : X.Ω) : ∃ N : ℕ, y ^ N * x ∈ V := by
  have m : y ∈ V := (V.valuation_le_one_iff _).1 h.le
  by_cases y0 : y = 0
  · exact ⟨1, by simp [y0]⟩
  let S : Subring X.Ω :=
    { carrier := {x | ∃ N : ℕ, y ^ N * x ∈ V}
      mul_mem' := fun ⟨a, k⟩ ⟨b, l⟩ => ⟨a + b, by convert mul_mem k l using 1; ring⟩
      add_mem' := fun ⟨a, k⟩ ⟨b, l⟩ => ⟨a + b, by convert add_mem (mul_mem k (pow_mem m b)) (mul_mem l (pow_mem m a)) using 1; ring⟩
      one_mem' := ⟨0, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := fun ⟨a, k⟩ => ⟨a, by simpa using k⟩ }
  have le : ∀ x ∈ V, x ∈ S := fun x k => ⟨0, by simpa using k⟩
  let W := V.ofLE S le
  by_contra n
  have w : IsPlaceTrivialOnConstants ℚ_[p] W := Pl_iff_ne_top_and_c_mem.2 ⟨fun e => n (show x ∈ W from e ▸ trivial), fun a => le _ (c_mem_valuationSubring v a)⟩
  have s := valuation_sub_placeValue_lt_one w (show y ∈ W from le y m)
  have e := ev_eq_of_valuation_sub_c_lt_one v (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 ((Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 s).imp_right fun a b => a (le _ b)))
  rw [← e, (ev_eq_zero_iff_valuation_lt_one v m).2 h, map_zero, sub_zero, Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem] at s
  exact s.elim y0 fun a => a ⟨1, by simp [y0]⟩
theorem rankOnePlace_chart {t : X.Ω} (ht : Transcendental (Qb p) t) (z : Qb p) {r : Qb p} (r0 : r ≠ 0) (g : Polynomial ℤ) (un : ∃ i, ¬ (p : ℤ) ∣ g.coeff i) :
    ∃ c : AnnulusChart X, t = X.c z + X.c r * c.τ 0 ∧ c.ϖ = 0 ∧ c.g = g := by
  choose R hR using fun x : X.Ω => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  have e : t = X.c z + X.c r * ((t - X.c z) / X.c r) := by rw [mul_div_cancel₀ _ ((map_ne_zero _).2 r0), add_sub_cancel]
  refine ⟨⟨fun m => R^[m] ((t - X.c z) / X.c r), fun h => ht ?_, fun m => by rw [Function.iterate_succ_apply', hR], 1, le_rfl, 0, .inl rfl, g, un, fun h => absurd rfl h⟩, e, rfl, rfl⟩
  obtain ⟨a, h⟩ := isAlgebraic_Qb_iff_mem_Cs.1 h
  exact isAlgebraic_Qb_iff_mem_Cs.2 ⟨z + r * a, by rw [map_add, map_mul, h]; exact e.symm⟩
theorem rankOnePlace_un1 : ∃ i, ¬ (p : ℤ) ∣ (1 : Polynomial ℤ).coeff i := ⟨0, by simpa using (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_dvd_one⟩
theorem rankOnePlace_unX : ∃ i, ¬ (p : ℤ) ∣ (Polynomial.X : Polynomial ℤ).coeff i := ⟨1, by simpa using (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_dvd_one⟩
variable (gm : MaximumPrinciple₂) (hp : p ≠ 2) {c : AnnulusChart X} (z : c.ϖ = 0) {f : X.Ω} (h : ∀ V ∈ c.Y, f ∈ V)
include gm hp z h
theorem rankOnePlace_bd (ev : PlaceValuesAndConjugacy) : ∃ M, c.Bd f M := by
  have k : ∀ w, c.LiesOverEnd w → w (c.τ 0) = 1 := fun w ⟨_, b, b0, e, l⟩ => by
    simpa [e.resolve_right (z ▸ b0)] using l 0
  have : ∃ M : NNReal, ∀ w, c.LiesOverEnd w → w f ≤ M := by
    by_cases n : ∃ w, c.LiesOverEnd w
    · obtain ⟨w, n⟩ := n
      obtain ⟨M, l⟩ := ((finite_orbit_Fx_singleton ev hp c.tr f).image w).bddAbove
      refine ⟨M, fun w' n' => ?_⟩
      obtain ⟨s, a, b⟩ := (gm p X hp c).2.2 w w' n n' ((k _ n).trans (k _ n').symm)
      exact b f ▸ l ⟨_, ⟨s, tower_H_le_G c (tower_Hg_le_H c a), rfl⟩, rfl⟩
    · exact ⟨0, fun w a => absurd ⟨w, a⟩ n⟩
  obtain ⟨M, l⟩ := this
  exact ⟨M, ((gm p X hp c).1 f M).1.2 ⟨h, l⟩⟩
theorem rankOnePlace_max (g : c.g = 1) {M : ℝ} (M0 : 0 ≤ M) (k : ∀ V ∈ c.Y, ‖X.ev V (c.τ 0)‖ = 1 → ‖X.ev V f‖ ≤ M) : c.Bd f M := by
  lift M to NNReal using M0
  let c' : AnnulusChart X := { c with g := Polynomial.X, un := ⟨rankOnePlace_unX, fun n => absurd z n⟩ }
  have : c'.Bd f M := fun V m => have a : V ∈ c.Y := ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1, by simp [g]⟩
    ⟨h V a, k V a (by simpa [c'] using m.2.2.2.2)⟩
  exact ((gm p X hp c).1 f M).1.2 ⟨h, (((gm p X hp c').1 f M).1.1 this).2⟩
end
theorem zeroOrder_of_hypotheses : W0 → FX → LevelZeroOnSheet → ZeroOrderStatement := by
  rintro ⟨-, -, -, -, -, -, ev, -, gm, -⟩ - - p _ X hp t B J V ρ b G M e rc jt sh gj gr gb gv W₀ w₀
  classical
  obtain ⟨c, ec, z, g⟩ := rankOnePlace_chart rc.1 (X.ev V t) sh.1 1 rankOnePlace_un1
  have h : IsChartInSheetDisc t B J c V ρ b := ⟨sh, jt, rc, _, _, by simp, le_rfl, ec⟩
  have r0 := norm_pos_iff.2 sh.1
  have T0 := tower_tau_ne_zero c 0
  have eT : c.τ 0 = X.c ρ⁻¹ * (t - X.c (X.ev V t)) := by
    rw [sub_eq_of_eq_add' ec, ← mul_assoc, ← map_mul, inv_mul_cancel₀ sh.1, map_one, one_mul]
  have Y : ∀ W ∈ SheetPlacesOverDisc X t V ρ b, W ∈ c.Y := fun W m => by
    have a := sub_mem m.1.2.1 (c_mem_valuationSubring m.1.1 (X.ev V t))
    refine ⟨m.1.1, eT ▸ mul_mem (c_mem_valuationSubring m.1.1 _) a, by simp [z], ?_, by simp [g]⟩
    rw [eT, place_ev_c_mul m.1.1 _ a, place_ev_sub m.1.1 m.1.2.1 (c_mem_valuationSubring m.1.1 _), placeValue_const m.1.1, norm_mul, norm_inv, inv_mul_le_one₀ r0]
    exact mem_closedBall_iff_norm.1 m.1.2.2
  have et := fun W (m : W ∈ c.Y) => (mem_and_eval_affine_parameter ec m.1 m.2.1).2
  have vY := Y V sh.2.1
  have v := vY.1
  have gY := fun W (m : W ∈ c.Y) => gr W (chartPlaces_subset_placesOver_compl h m)
  obtain ⟨K, hK⟩ := rankOnePlace_bd gm hp z gY ev
  obtain ⟨δ, d1, hd⟩ := exists_norm_eval_sq_sub_le_lt_one h gm hp
  have fin : {y | (∃ s ∈ X.PointwiseFixingSubgroup {t}, s b = y) ∧ y ∈ V ∧ ‖X.ev V y‖ < 1}.Finite := (finite_orbit_Fx_singleton ev hp rc.1 b).subset fun _ a => a.1
  choose! N hN using fun y (m : y ∈ V) => rankOnePlace_arch v (valuation_sub_placeValue_lt_one v m) (c.τ 0 ^ e)⁻¹
  let q := ∏ y ∈ fin.toFinset, (b - X.c (X.ev V y)) ^ N y
  have m1 : ∀ W ∈ c.Y, ∀ y, (b - X.c (X.ev V y)) ^ N y ∈ W := fun W m y => pow_mem (sub_mem (eval_near_zero_or_one h m).1 (c_mem_valuationSubring m.1 _)) _
  have mq : ∀ W ∈ c.Y, q ∈ W := fun W m => prod_mem fun y _ => m1 W m y
  have nq : ∀ W ∈ c.Y, ‖X.ev W q‖ = ∏ y ∈ fin.toFinset, ‖X.ev W b - X.ev V y‖ ^ N y := fun W m => by
    rw [place_ev_prod m.1 _ _ fun y _ => m1 W m y, norm_prod]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [place_ev_pow m.1 (sub_mem (eval_near_zero_or_one h m).1 (c_mem_valuationSubring m.1 _)), place_ev_sub m.1 (eval_near_zero_or_one h m).1 (c_mem_valuationSubring m.1 _), placeValue_const m.1, norm_pow]
  have q1 : ∀ W ∈ c.Y, ‖X.ev W q‖ ≤ 1 := fun W m => (nq W m).trans_le <| Finset.prod_le_one₀ (fun _ _ => by positivity) fun y a => pow_le_one₀ (norm_nonneg _) (by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (separatingElement_bounded_one h W m).2 (by rw [norm_neg]; exact (fin.mem_toFinset.1 a).2.2.le)))
  have u1 : ∀ a y : Qb p, ‖a‖ = 1 → ‖y‖ < 1 → ‖a - y‖ = 1 := fun a y k l => by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, k]; exact l.ne'), norm_neg, k, max_eq_left l.le]
  have b0 : ‖X.ev W₀ b‖ = 1 := by
    have := u1 1 (1 - X.ev W₀ b) norm_one ((norm_sub_rev _ _).trans_lt w₀.2)
    rwa [sub_sub_cancel] at this
  have q0 : ‖X.ev W₀ q‖ = 1 := by
    rw [nq _ (Y _ w₀)]
    exact Finset.prod_eq_one fun y a => by rw [u1 _ _ b0 (fin.mem_toFinset.1 a).2.2, one_pow]
  have rg : ∀ W ∈ c.Y, G * q / c.τ 0 ^ e ∈ W := fun W m => by
    by_cases n : X.ev W (c.τ 0) = 0
    swap
    · exact (div_mem_and_ev_div m.1 (mul_mem (gY W m) (mq W m)) (pow_mem m.2.1 e) (by rw [place_ev_pow m.1 m.2.1]; exact pow_ne_zero _ n)).1
    obtain ⟨s, hs, rfl⟩ := (((ev p X hp).2 t rc.1).2.1 (X.ev V t)).2 V ⟨v, sh.2.1.1.2.1, rfl⟩ W ⟨m.1, (chartPlaces_subset_placesOver_closedBall h m).2.1, by simp [et W m, n]⟩
    obtain ⟨sT, sc⟩ := mem_Fx_insert_Cs_iff.1 (fx_insert_eq_fx_insert_tau h ▸ hs)
    rcases (eval_near_zero_or_one h m).2 with l | l
    · have a : s⁻¹ b ∈ V := mem_smul_valuationSubring_iff_inv_apply_mem.1 (eval_near_zero_or_one h m).1
      have sb : s (s⁻¹ b) = b := by simp
      have i : s⁻¹ b ∈ fin.toFinset := fin.mem_toFinset.2 ⟨⟨_, inv_mem (mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 hs).1), rfl⟩, a, by rwa [← ev_smul_apply_of_fixes_c v sc a, sb]⟩
      have k := (apply_mem_smul_valuationSubring_iff (s := s)).2 (hN _ a)
      rw [map_mul, map_pow, map_sub, sb, sc, map_inv₀, map_pow, sT] at k
      convert mul_mem (gY _ m) (mul_mem k (prod_mem fun y (_ : y ∈ fin.toFinset.erase (s⁻¹ b)) => m1 _ m y)) using 1
      rw [mul_right_comm, Finset.mul_prod_erase _ (fun y => (b - X.c (X.ev V y)) ^ N y) i, div_eq_mul_inv, mul_assoc]
    · have a : G / c.τ 0 ^ e ∈ V := by
        rw [sub_eq_of_eq_add' ec, map_mul, valuation_c_eq_one v sh.1, one_mul] at gv
        rw [← V.valuation_le_one_iff, map_div₀, map_pow]
        exact div_le_one_of_le₀ gv zero_le
      have k := (apply_mem_smul_valuationSubring_iff (s := s)).2 a
      rw [map_div₀, map_pow, sT, gj s (sh.2.2.2.2 s hs V sh.2.1 ((mem_Sp_iff_norm_ev_sub_one_lt h m).2 l))] at k
      exact mul_div_right_comm G q _ ▸ mul_mem k (mq _ m)
  have ee : ∀ W ∈ c.Y, ‖X.ev W (G * q / c.τ 0 ^ e)‖ * ‖X.ev W (c.τ 0)‖ ^ e = ‖X.ev W G‖ * ‖X.ev W q‖ := fun W m => by
    rw [← norm_pow, ← norm_mul, ← norm_mul, ← place_ev_pow m.1 m.2.1, ← place_ev_mul m.1 (rg W m) (pow_mem m.2.1 e), div_mul_cancel₀ _ (pow_ne_zero e T0),
      place_ev_mul m.1 (gY W m) (mq W m)]
  have M0 : 0 ≤ M := (norm_nonneg _).trans (gb V sh.2.1)
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (hd V vY)
  have key : ‖X.ev W₀ (G * q / c.τ 0 ^ e)‖ ≤ M := le_of_forall_gt_imp_ge_of_dense fun M' l => by
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one d0 d1).const_mul K).eventually (eventually_le_nhds (b := M') (by simpa using M0.trans_lt l))).exists
    have en : ∀ W ∈ c.Y, ‖X.ev W (G * q / c.τ 0 ^ e * b ^ n)‖ = ‖X.ev W (G * q / c.τ 0 ^ e)‖ * ‖X.ev W b‖ ^ n := fun W m => by
      rw [place_ev_mul m.1 (rg W m) (pow_mem (eval_near_zero_or_one h m).1 n), place_ev_pow m.1 (eval_near_zero_or_one h m).1, norm_mul, norm_pow]
    have := (rankOnePlace_max gm hp z (fun W m => mul_mem (rg W m) (pow_mem (eval_near_zero_or_one h m).1 n)) g (M0.trans l.le) (fun W m o => ?_) W₀ (Y _ w₀)).2
    · rwa [en _ (Y _ w₀), b0, one_pow, mul_one] at this
    have a := ee W m
    rw [o, one_pow, mul_one] at a
    have a := a.trans_le (mul_le_of_le_one_right (norm_nonneg _) (q1 W m))
    rw [en W m]
    rcases (eval_near_zero_or_one h m).2 with k | k
    · have := hd W m
      rw [sq, ← mul_sub_one, norm_mul, norm_sub_rev, u1 _ _ norm_one k, mul_one] at this
      exact (mul_le_mul (a.trans (hK W m).2) (pow_le_pow_left₀ (norm_nonneg _) this n) (by positivity) ((norm_nonneg _).trans (hK W m).2)).trans hn
    · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (separatingElement_bounded_one h W m).2)).trans (a.trans ((gb W ((mem_Sp_iff_norm_ev_sub_one_lt h m).2 k)).trans l.le))
  have a := ee _ (Y _ w₀)
  rw [q0, mul_one] at a
  rw [et _ (Y _ w₀), add_sub_cancel_left, norm_mul, mul_pow, ← a, mul_assoc, mul_comm (‖ρ‖ ^ e)]
  exact mul_le_mul_of_nonneg_right key (by positivity)
end ProPGrothendieck.PadicSimpsonCocycles
