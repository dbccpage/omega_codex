import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.SheetUnits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.SplitCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t b f : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {V W : X.ValuationRings} {ρ : Qb p}
theorem norm_prime_padicAlgClosure : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p]
theorem sl_n1 {n : ℕ} (h : ¬ p ∣ n) : ‖(n : Qb p)‖ = 1 := by rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 h)]
theorem sl_L (hp : p ≠ 2) {n : ℕ} (n0 : n ≠ 0) {x : Qb p} (h : ‖x - 1‖ * p ≤ 1 ∨ ¬ p ∣ n ∧ ‖x - 1‖ < 1) : ‖(n : Qb p)⁻¹ * ∑ i ∈ Finset.range n, x ^ i - 1‖ < 1 := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e {n : ℕ} (n0 : n ≠ 0) (x : Qb p) : (n : Qb p)⁻¹ * ∑ i ∈ Finset.range n, x ^ i - 1 = (n : Qb p)⁻¹ * ∑ i ∈ Finset.range n, (x ^ i - 1 ^ i) := by simp [mul_sub, n0]
  have tm {n : ℕ} (d : ¬ p ∣ n) {x : Qb p} (h : ‖x - 1‖ < 1) : ‖(n : Qb p)⁻¹ * ∑ i ∈ Finset.range n, x ^ i - 1‖ < 1 := by
    rw [e (n := n) (fun z => d (z ▸ dvd_zero p)), norm_mul, norm_inv, sl_n1 d, inv_one, one_mul]
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => norm_pow_sub_pow_le_of_norm_le_one (s0_one h).le norm_one.le i).trans_lt h
  rcases h with h | h
  swap
  · exact tm h.1 h.2
  obtain ⟨k, m, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p (Fact.out : p.Prime).ne_one
  clear n0
  induction k generalizing x with
  | zero => simpa using tm d (by nlinarith [norm_nonneg (x - 1)])
  | succ k ih =>
    have l : ‖x - 1‖ < 1 := by nlinarith [norm_nonneg (x - 1)]
    have pw i : ‖x ^ i - 1‖ ≤ ‖x - 1‖ := by simpa using norm_pow_sub_pow_le_of_norm_le_one (s0_one l).le norm_one.le i
    have q (i : ℕ) : ‖x ^ i - 1 ^ i - i * (x - 1)‖ ≤ ‖x - 1‖ * ‖x - 1‖ := by
      rw [one_pow, ← geom_sum_mul, ← sub_mul, norm_mul, show ∑ j ∈ Finset.range i, x ^ j - i = ∑ j ∈ Finset.range i, (x ^ j - 1) by simp]
      exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => pw j) (norm_nonneg _)
    obtain ⟨c, hc⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    have s : ∑ i ∈ Finset.range p, i = p * c := by have := Finset.sum_range_id_mul_two p; rw [show p - 1 = c * 2 by omega, ← mul_assoc] at this; omega
    have a : ‖(p : Qb p)⁻¹ * ∑ i ∈ Finset.range p, x ^ i - 1‖ < 1 := by
      rw [e (NeZero.ne p), ← sub_add_cancel (Finset.sum _ _) (∑ i ∈ Finset.range p, (i : Qb p) * (x - 1)), ← Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, s, mul_add, Nat.cast_mul, mul_assoc, inv_mul_cancel_left₀ (NeZero.ne _)]
      refine (norm_add_le_of_norm_le₂ ?_ ?_).trans_lt l
      · rw [norm_mul, norm_inv, norm_prime_padicAlgClosure, inv_inv]
        nlinarith [IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range p) (mul_self_nonneg _) fun i _ => q i, norm_nonneg (x - 1)]
      · rw [← nsmul_eq_mul]; exact IsUltrametricDist.norm_nsmul_le _ _
    by_cases x1 : x = 1
    · rw [e (mul_ne_zero (NeZero.ne _) fun z : m = 0 => d (z ▸ dvd_zero p))]; simp [x1]
    convert s0_m1 (ih ((mul_le_mul_of_nonneg_right (pw p) (by positivity)).trans h)) a using 3
    rw [mul_mul_mul_comm, ← mul_inv]
    congr 1
    · push_cast; ring
    · exact mul_right_cancel₀ (sub_ne_zero.2 x1) (by rw [mul_assoc _ _ (x - 1), geom_sum_mul, geom_sum_mul, geom_sum_mul]; ring)
theorem sl_cut (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (h : IsSheetOverDisc X t B J V ρ b) (f0 : f ≠ 0) (m : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, f ∈ W) :
    ∃ q, (∀ s ∈ J, s q = q) ∧ ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), q ∈ W ∧ q * f ∈ W ∧ (W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ‖X.ev W q - 1‖ < 1) ∧ (W ∉ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ‖X.ev W (q * f)‖ < 1) := by
  obtain ⟨q, qj, -, qm, q1⟩ := exists_clearing_poles_off_sheet hp ht le h (Δ := ⊥) f0 (by simp) m
  have n W w := norm_ne_zero_iff.1 ((q1 W w).trans_ne one_ne_zero)
  have j s (k : s ∈ J) : s (X.c (X.ev V q)⁻¹ * q) = X.c (X.ev V q)⁻¹ * q := by rw [map_mul, qj s k, (mem_Fx_insert_Cs_iff.1 (le k)).2]
  obtain ⟨δ, d, l⟩ := exists_lt_one_norm_ev_sub_one_le_on_sheet hp ht le h j (fun W w => by rw [map_mul, valuation_c_eq_one w.1.1 (inv_ne_zero (n V h.2.1)), (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).2 ⟨(qm W w.1).1, n W w⟩, one_mul]) (by rw [place_ev_c_mul h.2.1.1.1 _ (qm V h.2.1.1).1, inv_mul_cancel₀ (n V h.2.1)])
  have qm' W (w : W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖)) : X.c (X.ev V q)⁻¹ * q ∈ W ∧ X.c (X.ev V q)⁻¹ * q * f ∈ W := ⟨mul_mem (c_mem_valuationSubring w.1 _) (qm W w).1, mul_assoc _ q f ▸ mul_mem (c_mem_valuationSubring w.1 _) (qm W w).2⟩
  generalize X.c (X.ev V q)⁻¹ * q = q at j l qm'
  obtain ⟨U, -, -, k⟩ := exists_norm_eval_max_on_circle hp ht h.1 fun W w => (qm' W w).2
  obtain ⟨γ, c, gp⟩ := exists_lt_one_norm_ev_sq_sub_le hp ht h
  obtain ⟨N, hN⟩ := exists_mul_pow_le_of_lt_one (K := ‖X.ev U (q * f)‖) ((norm_nonneg _).trans (gp V h.2.1.1)) c one_half_pos
  refine ⟨b ^ N * q, fun s k => by rw [map_mul, map_pow, j s k, h.2.2.1 s k], fun W w => ?_⟩
  have bm := (s0_val h W w).1
  rw [mul_assoc, place_ev_mul w.1 (pow_mem bm N) (qm' W w).1, place_ev_mul w.1 (pow_mem bm N) (qm' W w).2, place_ev_pow w.1 bm]
  refine ⟨mul_mem (pow_mem bm N) (qm' W w).1, mul_mem (pow_mem bm N) (qm' W w).2, fun s => s0_m1 (lt_of_le_of_lt (by simpa using norm_pow_sub_pow_le_of_norm_le_one (s0_one s.2).le norm_one.le N) s.2) ((l W s).trans_lt d), fun s => ?_⟩
  have := gp W w
  rw [sq, ← mul_sub_one, norm_mul, norm_sub_rev, norm_sub_eq_one_of_norm_lt_one norm_one ((s0_val h W w).2.resolve_right fun a => s ⟨w, a⟩), mul_one] at this
  rw [norm_mul, norm_pow, mul_comm]
  exact ((mul_le_mul (k W w) (pow_le_pow_left₀ (norm_nonneg _) this N) (by positivity) (norm_nonneg _)).trans hN).trans_lt one_half_lt_one
theorem mem_place_of_pow_mem {w : X.Ω} {n : ℕ} (n0 : n ≠ 0) (m : w ^ n ∈ W) : w ∈ W := by rwa [← ValuationSubring.valuation_le_one_iff, map_pow, pow_le_one_iff n0, ValuationSubring.valuation_le_one_iff] at m
theorem sl_mu {w : X.Ω} {n : ℕ} (n0 : n ≠ 0) (w0 : w ≠ 0) {s : X.Au} (e : s (w ^ n) = w ^ n) : ∃ μ, μ ^ n = 1 ∧ s w = X.c μ * w := by
  have o : (s w / w) ^ n = 1 := by rw [div_pow, ← map_pow, e, div_self (pow_ne_zero _ w0)]
  obtain ⟨μ, h⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (IsAlgebraic.of_pow n0.bot_lt (o ▸ isAlgebraic_one))
  exact ⟨μ, X.c.injective (by rw [map_pow, h, o, map_one]), by rw [h, div_mul_cancel₀ _ w0]⟩
theorem sl_holds : SL := by
  intro p _ X hp H v ht le _ h fj w n n0 e o m
  have nn : 0 < ‖(n : Qb p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 n0)
  have wm W (k : W ∈ v.P) : w ∈ W := mem_place_of_pow_mem n0 (e ▸ (m W k).1)
  set L := X.c (n : Qb p)⁻¹ * ∑ i ∈ Finset.range n, w ^ i with hL
  have Lm W (k : W ∈ v.P) : L ∈ W ∧ X.ev W L = (n : Qb p)⁻¹ * ∑ i ∈ Finset.range n, X.ev W w ^ i := by
    have s := fun i (_ : i ∈ Finset.range n) => pow_mem (wm W k) i
    exact ⟨mul_mem (c_mem_valuationSubring k.1.1 _) (sum_mem s), by rw [place_ev_c_mul k.1.1 _ (sum_mem s), place_ev_sum k.1.1 _ _ s, Finset.sum_congr rfl fun i _ => place_ev_pow k.1.1 (wm W k) i]⟩
  have gd W (k : W ∈ v.P) (g : ‖X.ev W w - 1‖ * ‖(n : Qb p)‖ ≤ ‖X.ev W v.y - 1‖) : ‖X.ev W w - 1‖ * p ≤ 1 ∨ ¬ p ∣ n ∧ ‖X.ev W w - 1‖ < 1 := (m W k).2.imp
    (fun a => le_of_mul_le_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) nn) fun a => ⟨a.1, by rw [sl_n1 a.1, mul_one] at g; exact g.trans_lt a.2⟩
  have bd W (k : W ∈ v.P) (g : ¬ ‖X.ev W w - 1‖ * ‖(n : Qb p)‖ ≤ ‖X.ev W v.y - 1‖) : ‖X.ev W L‖ < 1 := by
    rw [← e, place_ev_pow k.1.1 (wm W k), ← mul_geom_sum, norm_mul, not_le] at g
    rw [(Lm W k).2, norm_mul, norm_inv, inv_mul_lt_one₀ nn]
    exact lt_of_mul_lt_mul_left g (norm_nonneg _)
  have gV : ‖X.ev v.V w - 1‖ * ‖(n : Qb p)‖ ≤ ‖X.ev v.V v.y - 1‖ := by simp [o]
  have L1 W k g : ‖X.ev W L - 1‖ < 1 := (Lm W k).2 ▸ sl_L hp n0 (gd W k g)
  obtain ⟨q, qj, hq⟩ := sl_cut hp ht le h (f := L) (fun z => by simpa [z, place_ev_zero h.2.1.1.1] using L1 _ h.2.1 gV) fun W k => (Lm W k).1
  have A W (k : W ∈ v.P) g : ‖X.ev W (q * L) - 1‖ < 1 := place_ev_mul k.1.1 (hq W k.1).1 (Lm W k).1 ▸ s0_m1 ((hq W k.1).2.2.1 k) (L1 W k g)
  have D W (k : W ∈ X.PP v.t (closedBall (X.ev v.V v.t) ‖v.ρ‖)) (g : ¬ (W ∈ v.P ∧ ‖X.ev W w - 1‖ * ‖(n : Qb p)‖ ≤ ‖X.ev W v.y - 1‖)) : ‖X.ev W (q * L)‖ < 1 := by
    by_cases s : W ∈ v.P
    · rw [place_ev_mul k.1 (hq W k).1 (Lm W s).1, norm_mul, s0_one ((hq W k).2.2.1 s), one_mul]; exact bd W s fun a => g ⟨s, a⟩
    · exact (hq W k).2.2.2 s
  have I W : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X v.t v.V v.ρ (q * L) ↔ W ∈ v.P ∧ ‖X.ev W w - 1‖ * ‖(n : Qb p)‖ ≤ ‖X.ev W v.y - 1‖ := ⟨fun k => by_contra fun g => (D W k.1 g).ne (s0_one k.2), fun k => ⟨k.1.1, A W k.1 k.2⟩⟩
  have y W (k : W ∈ X.PP v.t (closedBall (X.ev v.V v.t) ‖v.ρ‖)) : q * L ∈ W ∧ (‖X.ev W (q * L)‖ < 1 ∨ ‖X.ev W (q * L) - 1‖ < 1) := ⟨(hq W k).2.1, (em _).symm.imp (D W k) fun g => A W g.1 g.2⟩
  refine ⟨q * L, ⟨h.1, (I _).2 ⟨h.2.1, gV⟩, fun s k => by simp only [hL, map_mul, map_sum, map_pow, qj s k.1, k.2, (mem_Fx_insert_Cs_iff.1 (le k.1)).2], fun z k => ⟨by simp, ?_, fun W a => y W (PP_mono (Set.singleton_subset_iff.2 k) a)⟩, fun s k W a a' => ?_⟩, I⟩
  · obtain ⟨W, a, c, d⟩ := exists_place_over_disc_norm_ev_sub_one_lt hp ht h.1 y h.2.1.1 (A _ h.2.1 gV) k
    exact ⟨W, ⟨a, d⟩, c⟩
  · obtain ⟨a, g⟩ := (I _).1 a
    obtain ⟨a', g'⟩ := (I _).1 a'
    have j := h.2.2.2.2 s k W a a'
    obtain ⟨μ, u, r⟩ := sl_mu n0 (w := w) (fun z => by simp [z, place_ev_zero h.2.1.1.1] at o) (s := s) (e ▸ fj s j)
    have c := ev_smul_apply_of_fixes_c a.1.1 (mem_Fx_insert_Cs_iff.1 k).2 (wm W a)
    rw [r, place_ev_c_mul a'.1.1 _ (wm _ a')] at c
    have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have lt W k g : ‖X.ev W w - 1‖ < 1 := (gd W k g).elim (fun a => by nlinarith [norm_nonneg (X.ev W w - 1)]) (·.2)
    have d : ‖μ - 1‖ ≤ max ‖X.ev W w - 1‖ ‖X.ev (s • W) w - 1‖ := by
      rw [← mul_one ‖μ - 1‖, ← s0_one (lt _ a' g'), ← norm_mul, sub_one_mul, c, norm_sub_rev (X.ev (s • W) w), ← sub_add_sub_cancel _ 1]; exact IsUltrametricDist.norm_add_le_max _ _
    have := sl_L hp n0 (x := μ) (by
      by_cases z : p ∣ n
      · exact .inl ((mul_le_mul_of_nonneg_right d (by positivity)).trans (by rw [max_mul_of_nonneg _ _ (by positivity)]; exact max_le ((gd _ a g).resolve_right fun x => x.1 z) ((gd _ a' g').resolve_right fun x => x.1 z)))
      · exact .inr ⟨z, d.trans_lt (max_lt (lt _ a g) (lt _ a' g'))⟩)
    refine ⟨j, ?_⟩
    rcases mul_eq_zero.1 ((geom_sum_mul μ n).trans (sub_eq_zero.2 u)) with z | z
    · simp [z] at this
    · rw [r, sub_eq_zero.1 z, map_one, one_mul]
end ProPGrothendieck.CurvesOverTowers
