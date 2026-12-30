import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
def growthWeight (t : X.Ω) (V : X.ValuationRings) : ℝ := 2 * max 1 ‖X.ev V t‖
theorem two_le_growthWeight (t : X.Ω) (V : X.ValuationRings) : 2 ≤ growthWeight t V := le_mul_of_one_le_right two_pos.le (le_max_left _ _)
theorem growthWeight_pow_mono (t : X.Ω) (V : X.ValuationRings) {m n : ℕ} (h : m ≤ n) : growthWeight t V ^ m ≤ growthWeight t V ^ n := pow_le_pow_right₀ (one_le_two.trans (two_le_growthWeight t V)) h
theorem Qb_norm_add_le_of_norm_le {a b : Qb p} {M : ℝ} (h : ‖a‖ ≤ M) (k : ‖b‖ ≤ M) : ‖a + b‖ ≤ M := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
theorem padic_norm_sub_le_of_le {a b : Qb p} {M : ℝ} (h : ‖a‖ ≤ M) (k : ‖b‖ ≤ M) : ‖a - b‖ ≤ M := sub_eq_add_neg a b ▸ Qb_norm_add_le_of_norm_le h (by rwa [norm_neg])
theorem norm_le_of_norm_sub_le_mul {a b : Qb p} {M η : ℝ} (e : η ≤ 1) (h : ‖a‖ ≤ M) (k : ‖a - b‖ ≤ η * M) : ‖b‖ ≤ M := by
  simpa using padic_norm_sub_le_of_le h (k.trans (mul_le_of_le_one_left ((norm_nonneg _).trans h) e))
def approximablePolyGrowthSubring (t : X.Ω) {J : Type} (Y : J → Set X.ValuationRings) (η : J → ℝ) (hY : ∀ j, ∀ V ∈ Y j, IsPlaceTrivialOnConstants ℚ_[p] V) (hη : ∀ j, 0 ≤ η j ∧ η j ≤ 1) : Subring ((X.ValuationRings → Qb p) × (J → X.Ω)) where
  carrier := {x | ∃ m, ∀ j, ∀ V ∈ Y j, x.2 j ∈ V ∧ ‖x.1 V‖ ≤ growthWeight t V ^ m ∧ ‖x.1 V - X.ev V (x.2 j)‖ ≤ η j * growthWeight t V ^ m}
  zero_mem' := ⟨0, fun j V v => ⟨zero_mem _, by simp, by simp [place_ev_zero (hY j V v), (hη j).1]⟩⟩
  one_mem' := ⟨0, fun j V v => ⟨one_mem _, by simp, by simp [placeValue_one (hY j V v), (hη j).1]⟩⟩
  neg_mem' := fun {x} ⟨m, h⟩ => ⟨m, fun j V v => ⟨neg_mem (h j V v).1, by simpa using (h j V v).2.1, by
    show ‖-x.1 V - X.ev V (-x.2 j)‖ ≤ _
    rw [place_ev_neg (hY j V v) (h j V v).1, ← neg_sub', norm_neg]; exact (h j V v).2.2⟩⟩
  add_mem' := fun {x y} ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, fun j V v => by
    obtain ⟨a, b, c⟩ := h j V v
    obtain ⟨a', b', c'⟩ := k j V v
    have l := growthWeight_pow_mono t V (m.le_add_right n)
    have l' := growthWeight_pow_mono t V (n.le_add_left m)
    refine ⟨add_mem a a', Qb_norm_add_le_of_norm_le (b.trans l) (b'.trans l'), ?_⟩
    show ‖x.1 V + y.1 V - X.ev V (x.2 j + y.2 j)‖ ≤ _
    rw [place_ev_add (hY j V v) a a', add_sub_add_comm]
    exact Qb_norm_add_le_of_norm_le (c.trans (mul_le_mul_of_nonneg_left l (hη j).1)) (c'.trans (mul_le_mul_of_nonneg_left l' (hη j).1))⟩
  mul_mem' := fun {x y} ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, fun j V v => by
    obtain ⟨a, b, c⟩ := h j V v
    obtain ⟨a', b', c'⟩ := k j V v
    refine ⟨mul_mem a a', pow_add (growthWeight t V) m n ▸ norm_mul_le_of_le b b', ?_⟩
    show ‖x.1 V * y.1 V - X.ev V (x.2 j * y.2 j)‖ ≤ _
    rw [place_ev_mul (hY j V v) a a', show ∀ a b c d : Qb p, a * b - c * d = (a - c) * d + a * (b - d) from fun _ _ _ _ => by ring]
    exact Qb_norm_add_le_of_norm_le ((norm_mul_le_of_le c (norm_le_of_norm_sub_le_mul (hη j).2 b' c')).trans_eq (by ring)) ((norm_mul_le_of_le b c').trans_eq (by ring))⟩
theorem exists_growthWeight_bound_of_mem_adjoin {t g : X.Ω} (h : g ∈ Algebra.adjoin (Qb p) {t}) : ∃ m, ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → g ∈ V ∧ ‖X.ev V g‖ ≤ growthWeight t V ^ m := by
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    obtain rfl : x = t := h
    exact ⟨1, fun V _ m => ⟨m, by rw [pow_one, growthWeight]; nlinarith [le_max_left 1 ‖X.ev V x‖, le_max_right 1 ‖X.ev V x‖]⟩⟩
  | algebraMap a =>
    obtain ⟨m, h⟩ := pow_unbounded_of_one_lt ‖a‖ one_lt_two
    exact ⟨m, fun V v _ => ⟨c_mem_valuationSubring v a, by rw [← c_eq_algebraMap₂, placeValue_const v]; exact h.le.trans (pow_le_pow_left₀ two_pos.le (two_le_growthWeight t V) m)⟩⟩
  | add x y _ _ h k =>
    obtain ⟨m, h⟩ := h; obtain ⟨n, k⟩ := k
    refine ⟨m + n, fun V v u => ⟨add_mem (h V v u).1 (k V v u).1, ?_⟩⟩
    rw [place_ev_add v (h V v u).1 (k V v u).1]
    exact Qb_norm_add_le_of_norm_le ((h V v u).2.trans (growthWeight_pow_mono t V (m.le_add_right n))) ((k V v u).2.trans (growthWeight_pow_mono t V (n.le_add_left m)))
  | mul x y _ _ h k =>
    obtain ⟨m, h⟩ := h; obtain ⟨n, k⟩ := k
    refine ⟨m + n, fun V v u => ⟨mul_mem (h V v u).1 (k V v u).1, ?_⟩⟩
    rw [place_ev_mul v (h V v u).1 (k V v u).1, pow_add]
    exact norm_mul_le_of_le (h V v u).2 (k V v u).2
theorem exists_growthWeight_bound_of_isIntegral {t g : X.Ω} (h : IsIntegral (Algebra.adjoin (Qb p) {t}) g) : ∃ m, ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → g ∈ V ∧ ‖X.ev V g‖ ≤ growthWeight t V ^ m := by
  obtain ⟨P, mo, h⟩ := h
  choose m hm using fun x : Algebra.adjoin (Qb p) {t} => exists_growthWeight_bound_of_mem_adjoin x.2
  refine ⟨(Finset.range P.natDegree).sup (fun i => m (P.coeff i)) + 1, fun V v u => ?_⟩
  let j : Algebra.adjoin (Qb p) {t} →+* V := (algebraMap _ X.Ω).codRestrict V fun x => (hm x V v u).1
  have e : eval₂ (algebraMap V X.Ω) g (P.map j) = 0 := by rw [eval₂_map]; exact h
  obtain ⟨y, rfl⟩ : ∃ y : V, algebraMap V X.Ω y = g := IsIntegrallyClosed.isIntegral_iff.1 ⟨_, mo.map j, e⟩
  refine ⟨y.2, ?_⟩
  have r : (P.map j).IsRoot y := by rw [eval₂_at_apply] at e; exact Subtype.ext e
  have r' : ((P.map j).map (placeValueRingHom v)).IsRoot (placeValueRingHom v y) := r.map
  have m' := (mo.map j).map (placeValueRingHom v)
  have b := r'.norm_lt_cauchyBound m'.ne_zero
  rw [cauchyBound, m'.leadingCoeff, nnnorm_one, div_one, (mo.map j).natDegree_map, mo.natDegree_map] at b
  set w := growthWeight t V ^ (Finset.range P.natDegree).sup fun i => m (P.coeff i)
  have w1 : 1 ≤ w := growthWeight_pow_mono t V (Nat.zero_le _)
  have : (Finset.range P.natDegree).sup (fun i => ‖((P.map j).map (placeValueRingHom v)).coeff i‖₊) ≤ ⟨w, zero_le_one.trans w1⟩ := Finset.sup_le fun i hi => by
    rw [coeff_map, coeff_map]
    exact (hm _ V v u).2.trans (growthWeight_pow_mono t V (Finset.le_sup (f := fun i => m (P.coeff i)) hi))
  have b' : ‖X.ev V y‖ ≤ w + 1 := b.le.trans (add_le_add_left this 1)
  rw [pow_succ]
  exact b'.trans (by nlinarith [two_le_growthWeight t V])
theorem exists_polynomial_approx_natDegree_le (gl : ChartCoverGluing) (p2 : p ≠ 2) {t : X.Ω} {B n} {c : Fin n → AnnulusChart X} (co : ChartsCoverLine t B c) {hY hη} {x : (X.ValuationRings → Qb p) × (Fin n × ℕ → X.Ω)}
    (h : x ∈ approximablePolyGrowthSubring t (fun j : Fin n × ℕ => (c j.1).Y0) (fun j => 1 / ((j.2 : ℝ) + 1)) hY hη) (k : ∀ j, x.2 j ∈ (Qb p)⟮t⟯) :
    ∃ (m : ℕ) (q : ℕ → (Qb p)[X]), (∀ l, (q l).natDegree ≤ m) ∧ ∀ V ∈ X.PP t Bᶜ, Tendsto (fun l => (q l).eval (X.ev V t)) atTop (𝓝 (x.1 V)) := by
  obtain ⟨m, h⟩ := h
  obtain ⟨M, hM⟩ := co.2.2.2.2
  have : ∀ l : ℕ, ∃ q : (Qb p)[X], q.natDegree ≤ m ∧ ∀ i, ∀ V ∈ (c i).Y0, ‖q.eval (X.ev V t) - X.ev V (x.2 (i, l))‖ ≤ 1 / ((l : ℝ) + 1) * (2 * max 1 M) ^ m := fun l => by
    refine gl p X p2 t B n c (fun i => x.2 (i, l)) m _ (2 ^ m) co (fun i => ⟨k _, fun V v => ⟨(h (i, l) V v).1, ?_⟩⟩) (by positivity) fun i j V v => ?_
    · rw [← mul_pow]; exact norm_le_of_norm_sub_le_mul (hη (i, l)).2 (h (i, l) V v).2.1 (h (i, l) V v).2.2
    · by_cases e : i = j
      · rw [e, sub_self, norm_zero]; positivity
      · have := padic_norm_sub_le_of_le (h (j, l) V v.2).2.2 (h (i, l) V v.1).2.2
        rw [sub_sub_sub_cancel_left] at this
        refine this.trans ?_
        have := hM i j e V v
        unfold growthWeight
        gcongr
  choose q d hq using this
  refine ⟨m, q, d, fun V v => ?_⟩
  rw [← co.2.2.2.1] at v
  obtain ⟨i, v⟩ := Set.mem_iUnion.1 v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ((2 * max 1 M) ^ m + growthWeight t V ^ m)
  rw [zero_mul] at z
  refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) z
  have := (norm_sub_le _ _).trans (add_le_add (hq l i V v) (h (i, l) V v).2.2)
  rwa [sub_sub_sub_cancel_right, ← mul_add] at this
end ProPGrothendieck.SenTheoryCharts
