import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem ab_pol {T : X.Ω} {V : X.ValuationRings} (h : V ∈ X.PP T {0}) {q : (Qb p)[X]} (q0 : q ≠ 0) : ∃ n : ℕ, V.valuation (aeval T q) = V.valuation T ^ n := by
  obtain ⟨r, e, d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q q0 0
  have z : X.ev V T = 0 := h.2.2
  have u : V.valuation (aeval T r) = 1 := (valuation_eq_one_iff_mem_and_ev_ne_zero h.1).2 ⟨(aeval_mem_and_ev_aeval h.1 h.2.1 r).1, by rw [(aeval_mem_and_ev_aeval h.1 h.2.1 r).2, z]; exact fun k => d (dvd_iff_isRoot.2 k)⟩
  refine ⟨q.rootMultiplicity 0, ?_⟩
  conv_lhs => rw [e]
  simp [u]
theorem ab_rat {T b : X.Ω} (ht : Transcendental (Qb p) T) {V : X.ValuationRings} (h : V ∈ X.PP T {0}) (m : b ∈ (Qb p)⟮T⟯) (b0 : b ≠ 0) : ∃ n : ℤ, V.valuation b = V.valuation T ^ n := by
  obtain ⟨P, Q, q, -, rfl⟩ := exists_monic_coprime_aeval_div ht m
  obtain ⟨i, hi⟩ := ab_pol h (q := P) (by rintro rfl; simp at b0)
  obtain ⟨j, hj⟩ := ab_pol h q.ne_zero
  have t0 : V.valuation T ≠ 0 := by simpa using fun e : T = 0 => ht (e ▸ isAlgebraic_zero)
  exact ⟨i - j, by rw [map_div₀, hi, hj, zpow_sub₀ t0]; simp⟩
theorem ab_two {V : X.ValuationRings} {s : Finset ℕ} (f : ℕ → X.Ω) (n : s.Nonempty) (z : ∀ i ∈ s, f i ≠ 0) (h : ∑ i ∈ s, f i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ V.valuation (f i) = V.valuation (f j) := by
  obtain ⟨i, m, k⟩ := s.exists_max_image (fun i => V.valuation (f i)) n
  by_contra o
  have i0 : V.valuation (f i) ≠ 0 := by simpa using z i m
  have : V.valuation (∑ j ∈ s.erase i, f j) < V.valuation (f i) := V.valuation.map_sum_lt i0 fun j a => by
    obtain ⟨a, b⟩ := Finset.mem_erase.1 a
    exact (k j b).lt_of_ne fun e => o (a.lt_or_gt.elim (fun l => ⟨j, b, i, m, l, e⟩) fun l => ⟨i, m, j, b, l, e.symm⟩)
  rw [← Finset.add_sum_erase s f m, add_eq_zero_iff_neg_eq] at h
  simp [← h] at this
theorem ab_val {T y : X.Ω} (ht : Transcendental (Qb p) T) (y0 : y ≠ 0) : ∃ N : ℕ, N ≠ 0 ∧ ∀ V ∈ X.PP T {0}, ∃ k : ℤ, V.valuation y ^ N = V.valuation T ^ k := by
  obtain ⟨q, q0, e⟩ := (isAlgebraic_adjoin_transcendental ht).isAlgebraic y
  refine ⟨q.natDegree.factorial, Nat.factorial_ne_zero _, fun V h => ?_⟩
  have c0 : ∀ i ∈ q.support, (q.coeff i : X.Ω) ≠ 0 := fun i m => by simpa using m
  obtain ⟨i, a, j, b, l, k⟩ := ab_two (V := V) (fun i => (q.coeff i : X.Ω) * y ^ i) (support_nonempty.2 q0) (fun i m => mul_ne_zero (c0 i m) (pow_ne_zero _ y0))
    (by rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def] at e; exact e)
  obtain ⟨n, hn⟩ := ab_rat ht h (div_mem (q.coeff i).2 (q.coeff j).2) (div_ne_zero (c0 i a) (c0 j b))
  obtain ⟨r, hr⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le j i).trans (le_natDegree_of_mem_supp j b))
  have v0 : V.valuation y ≠ 0 := by simpa
  refine ⟨n * r, ?_⟩
  rw [hr, pow_mul, zpow_mul, ← hn, zpow_natCast, pow_sub₀ _ v0 l.le, map_div₀]
  congr 1
  simp only [map_mul, map_pow] at k
  rw [← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ v0) (by simpa using c0 j b), k, mul_comm]
theorem ab_one {t y : X.Ω} {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (t0 : t ≠ 0) {k : ℤ} (h : V.valuation y = V.valuation t ^ k) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (e : s • V = V) :
    s y / y ∈ V ∧ X.ev V (s y / y) = 1 := by
  obtain ⟨a, b⟩ := mem_Fx_insert_Cs_iff.1 hs
  obtain ⟨m, z⟩ := (valuation_eq_one_iff_mem_and_ev_ne_zero v (f := y / t ^ k)).1 (by rw [map_div₀, map_zpow₀, h, div_self (zpow_ne_zero _ (by simpa))])
  have g := ev_smul_apply_of_fixes_c v b m
  have n := (apply_mem_smul_valuationSubring_iff (s := s)).2 m
  rw [e] at g n
  have := div_mem_and_ev_div v n m z
  rwa [g, div_self z, map_div₀, map_zpow₀, a, div_div_div_cancel_right₀ (zpow_ne_zero _ t0)] at this
theorem ab_fix (c : AnnulusChart X) {S : Set X.Ω} (hS : c.IsFiniteStableSet S) : ∃ N : ℕ, N ≠ 0 ∧ ∀ t, t ^ N = c.τ 0 → ∀ V ∈ X.PP (c.τ 0) {0}, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup S := by
  choose! n n0 hn using fun y : X.Ω => ab_val (y := y) c.tr
  have F : ((S - S) \ {0}).Finite := (hS.1.sub hS.1).diff
  have N0 : ∏ y ∈ F.toFinset, n y ≠ 0 := Finset.prod_ne_zero_iff.2 fun y m => n0 y (F.mem_toFinset.1 m).2
  refine ⟨_, N0, fun t ht V h s hs e => mem_Fx_iff_forall_apply_eq.2 fun x m => by_contra fun o => ?_⟩
  have g : s ∈ c.G := mem_chartGroup_iff_fixes_coord.2 (by rw [← ht, map_pow, (mem_Fx_insert_Cs_iff.1 hs).1])
  have y0 := sub_ne_zero.2 o
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem n (F.mem_toFinset.2 ⟨Set.sub_mem_sub (hS.2 s g x m) m, y0⟩)
  obtain ⟨k, hk⟩ := hn _ y0 V h
  have t0 : t ≠ 0 := by rintro rfl; exact tower_tau_ne_zero c 0 (by rw [← ht, zero_pow N0])
  have q : V.valuation (s x - x) = V.valuation t ^ (r * k : ℤ) := by
    refine (pow_left_inj₀ zero_le zero_le (n0 _ y0)).1 ?_
    rw [hk, ← ht, hr, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1; push_cast; ring
  have A := fun i : ℕ => ab_one h.1 t0 q (pow_mem hs i) (MulAction.mem_stabilizer_iff.1 (pow_mem (MulAction.mem_stabilizer_iff.2 e) i))
  obtain ⟨a, b, l, u⟩ := hS.1.exists_lt_map_eq_of_forall_mem (f := fun i : ℕ => (s ^ i) x) fun i => hS.2 _ (pow_mem g i) x m
  have B := place_ev_sum h.1 (Finset.Ico a b) _ fun i _ => (A i).1
  have C : ∑ i ∈ Finset.Ico a b, (s ^ i) (s x - x) = 0 := by
    have := Finset.sum_Ico_sub (fun i : ℕ => (s ^ i) x) l.le
    simp only [u, sub_self] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [map_sub, pow_succ, AlgEquiv.mul_apply]
  rw [← Finset.sum_div, C, zero_div, place_ev_zero h.1, Finset.sum_congr rfl fun i _ => (A i).2] at B
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at B
  exact (Nat.sub_pos_of_lt l).ne' (by exact_mod_cast B.symm)
theorem ab_tower (c : AnnulusChart X) (z : c.ϖ = 0) {e : ℕ} (he : ¬ p ∣ e) : ∃ c' : AnnulusChart X, c'.ϖ = 0 ∧ c'.g = expand ℤ e c.g ∧ (∀ m, c'.τ m ^ e = c.τ m) ∧
    ∀ s : X.Au, s (c'.τ 0) = c'.τ 0 → (∀ m, s (c.τ m) = c.τ m) → ∀ m, s (c'.τ m) = c'.τ m := by
  have e0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
  obtain ⟨u, v, b⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 he)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (c.τ 0) e0
  let τ : ℕ → X.Ω := fun m => Nat.rec t (fun m x => x ^ u * c.τ (m + 1) ^ v) m
  have st : ∀ m, τ (m + 1) = τ m ^ u * c.τ (m + 1) ^ v := fun _ => rfl
  have K : ∀ x : X.Ω, x ≠ 0 → (x ^ p) ^ u * (x ^ e) ^ v = x := fun x o => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ o, mul_comm _ u, mul_comm _ v, b, zpow_one]
  have L : ∀ (x : X.Ω) (a : ℤ) (n : ℕ), (x ^ a) ^ n = (x ^ n) ^ a := fun x a n => by rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have A : ∀ m, τ m ^ e = c.τ m := fun m => by
    induction m with
    | zero => exact ht
    | succ m ih => rw [st, mul_pow, L, L, ih, ← c.rt m, K _ (tower_tau_ne_zero c _)]
  obtain ⟨i, hi⟩ := c.un.1
  refine ⟨⟨τ, fun h => c.tr (A 0 ▸ h.pow e), fun m => ?_, c.a, c.pos, 0, .inl rfl, expand ℤ e c.g, ⟨i * e, by rwa [coeff_expand_mul e0]⟩, fun h => (h rfl).elim⟩, rfl, rfl, A, fun s h k m => ?_⟩
  · rw [st, mul_pow, L, L, c.rt, ← A, K]
    exact fun h => tower_tau_ne_zero c m (by rw [← A, h, zero_pow e0.ne'])
  · change s (τ m) = τ m
    induction m with
    | zero => exact h
    | succ m ih => rw [st, map_mul, map_zpow₀, map_zpow₀, ih, k]
end ProPGrothendieck.SenTheoryCharts
