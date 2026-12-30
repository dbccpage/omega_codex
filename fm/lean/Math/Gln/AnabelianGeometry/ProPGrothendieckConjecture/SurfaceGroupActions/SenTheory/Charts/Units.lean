import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
theorem norm_aeval_int_le_one_of_ultrametric (g : ℤ[X]) {z : K} (h : ‖z‖ ≤ 1) : ‖aeval z g‖ ≤ 1 := by
  rw [← eval_map_algebraMap]
  refine norm_eval_le_of_coeff_mul_pow_le _ _ fun i => mul_le_one₀ ?_ (by positivity) (pow_le_one₀ (norm_nonneg _) h)
  simpa using IsUltrametricDist.norm_intCast_le_one K _
theorem lipschitz_norm_aeval_int_sub_le_of_ultrametric (g : ℤ[X]) {z a : K} (h : ‖z‖ ≤ 1) (k : ‖a‖ ≤ 1) : ‖aeval z g - aeval a g‖ ≤ ‖z - a‖ := by
  induction g using Polynomial.recOnHorner with
  | M0 => simp
  | MC q b _ _ ih => simpa using ih
  | MX q _ ih =>
    rw [map_mul, map_mul, aeval_X, aeval_X, show ∀ u v : K, u * z - v * a = (u - v) * z + v * (z - a) from fun u v => by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _) h).trans ih
    · exact mul_le_of_le_one_left (norm_nonneg _) (norm_aeval_int_le_one_of_ultrametric q k)
theorem norm_eq_of_norm_sub_lt₂ {u v : K} (h : ‖u - v‖ < ‖u‖) : ‖v‖ = ‖u‖ :=
  by_contra fun n => (norm_sub_eq_max_of_norm_ne_norm (Ne.symm n) ▸ h).not_ge (le_max_left _ _)
theorem norm_aeval_eq_one_of_norm_sub_lt_one (g : ℤ[X]) {z a : K} (h : ‖z‖ ≤ 1) (k : ‖a‖ ≤ 1) (d : ‖z - a‖ < 1) (e : ‖aeval z g‖ = 1) : ‖aeval a g‖ = 1 :=
  e ▸ norm_eq_of_norm_sub_lt₂ (e ▸ (lipschitz_norm_aeval_int_sub_le_of_ultrametric g h k).trans_lt d)
variable [IsAlgClosed K]
theorem gauss_norm_coeff_mul_le_norm_laurent_generic (a : ℤ →₀ K) : ∃ A : Set K, A.Finite ∧ ∀ z : K, z ≠ 0 → (∀ x ∈ A, ‖z‖ ≤ ‖z - x‖) → ∀ i, ‖a i‖ * ‖z‖ ^ i ≤ ‖a.sum fun i x => x * z ^ i‖ := by
  classical
  obtain ⟨N, hN⟩ := a.support.bddBelow
  let P : K[X] := ∑ i ∈ a.support, monomial (i - N).toNat (a i)
  refine ⟨P.roots.toFinset, Finset.finite_toSet _, fun z z0 h i => ?_⟩
  by_cases m : i ∈ a.support
  swap
  · simp [Finsupp.notMem_support_iff.1 m]
  have l := gauss_norm_coeff_mul_pow_le_norm_eval_of_generic P z (fun x m => h x (by simpa using m)) (i - N).toNat
  have e1 : P.coeff (i - N).toNat = a i := by
    rw [finsetSum_coeff, Finset.sum_eq_single i (fun j hj n => ?_) (fun n => (n m).elim), coeff_monomial_same]
    have := hN hj
    have := hN m
    exact coeff_monomial_of_ne _ (by omega)
  have e2 : P.eval z = (a.sum fun i x => x * z ^ i) / z ^ N := by
    rw [eval_finsetSum, Finsupp.sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eval_monomial, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (hN hj)), zpow_sub₀ z0, mul_div_assoc]
  have n0 := norm_pos_iff.2 z0
  rwa [e1, e2, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (hN m)), zpow_sub₀ n0.ne', norm_div, norm_zpow, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at l
omit [IsUltrametricDist K] in
theorem exists_norm_eval_eq_mul_pow_of_roots (Q : K[X]) (Z : Set K) (h : ∀ a ∈ Q.roots, (∀ z ∈ Z, ‖z - a‖ = ‖z‖) ∨ ∀ z ∈ Z, ‖z - a‖ = ‖a‖) : ∃ (n : ℕ) (r : ℝ), ∀ z ∈ Z, ‖Q.eval z‖ = r * ‖z‖ ^ n := by
  rw [(IsAlgClosed.splits Q).eq_prod_roots]
  generalize Q.leadingCoeff = l
  generalize Q.roots = s at h
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, ‖l‖, by simp⟩
  | cons a s ih =>
    obtain ⟨n, r, e⟩ := ih fun b m => h b (Multiset.mem_cons_of_mem m)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    rcases h a (Multiset.mem_cons_self _ _) with k | k
    · exact ⟨n + 1, r, fun z m => by rw [eval_mul, norm_mul, e z m, eval_sub, eval_X, eval_C, k z m]; ring⟩
    · exact ⟨n, ‖a‖ * r, fun z m => by rw [eval_mul, norm_mul, e z m, eval_sub, eval_X, eval_C, k z m]; ring⟩
end
theorem exists_coprime_aeval_div_of_mem_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L] {t f : L} (ht : Transcendental K t) (h : f ∈ K⟮t⟯) : ∃ P Q : K[X], Q ≠ 0 ∧ IsCoprime P Q ∧ f = aeval t P / aeval t Q := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 h
  by_cases s0 : s = 0
  · exact ⟨0, 1, one_ne_zero, isCoprime_one_right, by simp [s0]⟩
  let u : RatFunc K := algebraMap _ _ r / algebraMap _ _ s
  refine ⟨u.num, u.denom, u.denom_ne_zero, u.isCoprime_num_denom, ?_⟩
  rw [div_eq_div_iff (fun e => ht ⟨_, s0, e⟩) (fun e => ht ⟨_, u.denom_ne_zero, e⟩), ← map_mul, ← map_mul, (RatFunc.num_mul_eq_mul_denom_iff s0).2 rfl]
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X}
theorem exists_generic_point_chart {z b : Qb p} (h : z ∈ c.Z) (l : ‖z‖ ≤ ‖b‖) (u : ‖b‖ ≤ 1) (b0 : b ≠ 0) {A : Set (Qb p)} (hA : A.Finite) : ∃ y ∈ c.Z, ‖y‖ = ‖b‖ ∧ ∀ x ∈ A, ‖y‖ ≤ ‖y - x‖ := by
  classical
  obtain ⟨y, e, k⟩ := exists_generic_point_on_circle (hA.union (c.g.map (algebraMap ℤ (Qb p))).roots.toFinset.finite_toSet) 0 b0
  rw [sub_zero] at e
  have k' := fun x m => (e.le.trans (le_max_left _ _)).trans (k x m).ge
  refine ⟨y, ⟨h.1.trans (e ▸ l), e ▸ u, le_antisymm (norm_aeval_int_le_one_of_ultrametric _ (e ▸ u)) ?_⟩, e, fun x m => k' x (.inl m)⟩
  rw [← h.2.2, ← eval_map_algebraMap, ← eval_map_algebraMap]
  refine norm_eval_le_of_coeff_mul_pow_le _ _ fun i => le_trans ?_ (gauss_norm_coeff_mul_pow_le_norm_eval_of_generic _ y (fun x m => k' x (.inr (by simpa using m))) i)
  rw [e]; gcongr
theorem norm_le_norm_sub_of_notMem_chart {z a : Qb p} (h : z ∈ c.Z) (n : a ∉ c.Z) : ‖z‖ ≤ ‖z - a‖ := not_lt.1 fun l =>
  have e := norm_eq_of_norm_sub_lt₂ l
  n ⟨e ▸ h.1, e ▸ h.2.1, norm_aeval_eq_one_of_norm_sub_lt_one _ h.2.1 (e ▸ h.2.1) (l.trans_le h.2.1) h.2.2⟩
theorem norm_sub_eq_or_of_notMem_chart {a : Qb p} (n : a ∉ c.Z) : (∀ z ∈ c.Z, ‖z - a‖ = ‖z‖) ∨ ∀ z ∈ c.Z, ‖z - a‖ = ‖a‖ := by
  rcases le_or_gt 1 ‖a‖ with l | l
  · exact .inr fun z m => by rw [norm_sub_eq_max_of_norm_le_norm_sub (norm_le_norm_sub_of_notMem_chart m n), max_eq_right (m.2.1.trans l)]
  refine .inl fun z m => by_contra fun k => ?_
  rw [norm_sub_eq_max_of_norm_le_norm_sub (norm_le_norm_sub_of_notMem_chart m n), max_eq_left_iff, not_le] at k
  exact n ⟨m.1.trans k.le, l.le, norm_aeval_eq_one_of_norm_sub_lt_one _ m.2.1 l.le (by rw [norm_sub_eq_max_of_norm_ne_norm k.ne]; exact max_lt (k.trans l) l) m.2.2⟩
theorem exists_norm_eval_eq_norm_coeff_mul_pow₂ (Q : (Qb p)[X]) (h : ∀ z ∈ c.Z, Q.eval z ≠ 0) : ∃ n i : ℕ, ∀ z ∈ c.Z, ‖Q.eval z‖ = ‖Q.coeff i‖ * ‖z‖ ^ n := by
  have r : ∀ a ∈ Q.roots, a ∉ c.Z := fun a m k => h a k (isRoot_of_mem_roots m)
  obtain ⟨n, s, e⟩ := exists_norm_eval_eq_mul_pow_of_roots Q c.Z fun a m => norm_sub_eq_or_of_notMem_chart (r a m)
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, ‖Q.coeff j‖ ≤ ‖Q.coeff i‖ := by
    obtain ⟨i, -, hi⟩ := (Finset.range (Q.natDegree + 1)).exists_max_image (‖Q.coeff ·‖) ⟨0, by simp⟩
    refine ⟨i, fun j => (lt_or_ge Q.natDegree j).elim (fun l => ?_) fun l => hi j (by simpa using l)⟩
    simp [coeff_eq_zero_of_natDegree_lt l]
  refine ⟨n, i, fun z m => ?_⟩
  obtain ⟨y, k, o, -⟩ := exists_generic_point_chart m (b := 1) (by simpa using m.2.1) (by simp) one_ne_zero Set.finite_empty
  have u := norm_eval_le_of_coeff_mul_pow_le Q y (M := ‖Q.coeff i‖) fun j => by simpa [o] using hi j
  have l := gauss_norm_coeff_mul_pow_le_norm_eval_of_generic Q y (fun a m => norm_le_norm_sub_of_notMem_chart k (r a m)) i
  rw [e y k, o] at u l
  rw [e z m, le_antisymm (a := s) (b := ‖Q.coeff i‖) (by simpa using u) (by simpa using l)]
theorem value_laurent_sum {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {t : X.Ω} (m : t ∈ V) (n : X.ev V t ≠ 0) (a : ℤ →₀ Qb p) : X.ev V (a.sum fun i x => X.c x * t ^ i) = a.sum fun i x => x * X.ev V t ^ i :=
  (place_ev_sum v _ _ fun i _ => mul_mem (c_mem_valuationSubring v _) (zpow_mem_and_ev_zpow v m n i).1).trans (Finset.sum_congr rfl fun i _ => by rw [place_ev_c_mul v _ (zpow_mem_and_ev_zpow v m n i).1, (zpow_mem_and_ev_zpow v m n i).2])
theorem bounded_laurent_term (E : ∀ z, (X.PP (c.τ 0) {z}).Nonempty) (a : ℤ →₀ Qb p) {M : ℝ} (h : c.Bd (a.sum fun i x => X.c x * c.τ 0 ^ i) M) (i : ℤ) : c.Bd (X.c (a i) * c.τ 0 ^ i) M := by
  obtain ⟨A, hA, k⟩ := gauss_norm_coeff_mul_le_norm_laurent_generic a
  intro V m
  have b : ∀ b : Qb p, ‖X.ev V (c.τ 0)‖ ≤ ‖b‖ → ‖b‖ ≤ 1 → b ≠ 0 → ‖a i‖ * ‖b‖ ^ i ≤ M := fun b l u b0 => by
    obtain ⟨y, hy, e, g⟩ := exists_generic_point_chart m.2.2 l u b0 hA
    obtain ⟨W, v, w, rfl⟩ := E y
    have y0 := norm_ne_zero_iff.1 (e ▸ norm_ne_zero_iff.2 b0)
    exact e ▸ (k _ y0 g i).trans (value_laurent_sum v w y0 a ▸ (h W ⟨v, w, hy⟩).2)
  have b1 : ‖a i‖ ≤ M := by simpa using b 1 (by simpa using m.2.2.2.1) (by simp) one_ne_zero
  by_cases z0 : X.ev V (c.τ 0) = 0
  swap
  · have := zpow_mem_and_ev_zpow m.1 m.2.1 z0 i
    refine ⟨mul_mem (c_mem_valuationSubring m.1 _) this.1, ?_⟩
    rw [place_ev_c_mul m.1 _ this.1, this.2, norm_mul, norm_zpow]
    exact b _ le_rfl m.2.2.2.1 z0
  rcases le_or_gt 0 i with l | l
  · lift i to ℕ using l
    rw [zpow_natCast]
    exact chart_Bd_mono (chart_Bd_mul (chart_Bd_c_norm _) (chart_Bd_pow chart_Bd_tau_zero_one i)) (by simpa using b1) V m
  have : a i = 0 := by_contra fun n => by
    have n := norm_pos_iff.2 n
    have M0 := n.trans_le b1
    obtain ⟨y, y0, y1⟩ := NormedField.exists_norm_lt (Qb p) (div_pos n M0)
    have u := y1.le.trans ((div_le_one M0).2 b1)
    have := b y (by simp [z0]) u (norm_pos_iff.1 y0)
    have w : ‖y‖ ^ (-1 : ℤ) ≤ ‖y‖ ^ i := zpow_le_zpow_right_of_le_one₀ y0 u (by omega)
    have := (mul_le_mul_of_nonneg_left w n.le).trans this
    rw [zpow_neg_one, ← div_eq_mul_inv, div_le_comm₀ y0 M0] at this
    exact y1.not_ge this
  rw [this, map_zero, zero_mul]
  exact chart_Bd_zero ((norm_nonneg _).trans b1) V m
theorem exists_laurent_eq_monomial_mul_aeval (k : IntermediateField ℚ_[p] (Qb p)) {t : X.Ω} (t0 : t ≠ 0) (n : ℤ) (d : k) (P : k[X]) :
    ∃ a : ℤ →₀ Qb p, (∀ i, a i ∈ k) ∧ (a.sum fun i x => X.c x * t ^ i) = X.c d * t ^ n * aeval t (P.map (algebraMap k (Qb p))) := by
  classical
  induction P using Polynomial.induction_on' with
  | add P Q h l =>
    obtain ⟨a, h, e⟩ := h
    obtain ⟨b, l, f⟩ := l
    refine ⟨a + b, fun i => add_mem (h i) (l i), ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), e, f, Polynomial.map_add, map_add, mul_add]
  | monomial j x =>
    refine ⟨.single (n + j) (d * x), fun i => ?_, ?_⟩
    · rw [Finsupp.single_apply]; split_ifs; exacts [(d * x).2, zero_mem _]
    · rw [Finsupp.sum_single_index (by simp), Polynomial.map_monomial, aeval_monomial, zpow_add₀ t0, map_mul, zpow_natCast, mul_mul_mul_comm]; rfl
theorem exists_coprime_aeval_map_div (k : IntermediateField ℚ_[p] (Qb p)) {t f : X.Ω} (ht : Transcendental (Qb p) t) (hf : f ∈ adjoin ℚ_[p] (insert t (X.c '' k))) :
    ∃ P Q : k[X], Q ≠ 0 ∧ IsCoprime P Q ∧ f = aeval t (P.map (algebraMap k (Qb p))) / aeval t (Q.map (algebraMap k (Qb p))) := by
  have m : f ∈ k⟮t⟯ := by
    induction hf using adjoin_induction with
    | mem x h =>
      rcases h with rfl | ⟨y, hy, rfl⟩
      exacts [mem_adjoin_simple_self k _, k⟮t⟯.algebraMap_mem ⟨y, hy⟩]
    | algebraMap x => rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p)]; exact k⟮t⟯.algebraMap_mem ⟨_, k.algebraMap_mem x⟩
    | add x y _ _ h k => exact add_mem h k
    | inv x _ h => exact inv_mem h
    | mul x y _ _ h k => exact mul_mem h k
  simp only [aeval_map_algebraMap]
  exact exists_coprime_aeval_div_of_mem_adjoin (ht.restrictScalars (algebraMap k (Qb p)).injective) m
theorem bounded_and_inv_bounded_normalized_polynomial {Q : (Qb p)[X]} {d : Qb p} {n : ℕ} (nz : ∀ z ∈ c.Z, Q.eval z ≠ 0) (d0 : d ≠ 0) (e : ∀ z ∈ c.Z, ‖Q.eval z‖ = ‖d‖ * ‖z‖ ^ n) {q : X.Ω}
    (hq : q = X.c d⁻¹ * c.τ 0 ^ (-n : ℤ) * aeval (c.τ 0) Q) : c.Bd q 1 ∧ c.Bd q⁻¹ 1 := by
  have u : ∀ V ∈ c.Y, q ∈ V ∧ ‖X.ev V q‖ = 1 := fun V m => by
    have e := e _ m.2.2
    have z0 : X.ev V (c.τ 0) ^ n ≠ 0 := fun o => nz _ m.2.2 (norm_eq_zero.1 (by rw [e, ← norm_pow, o, norm_zero, mul_zero]))
    have i := inv_mem_and_ev_inv m.1 (pow_mem m.2.1 n) (by rwa [place_ev_pow m.1 m.2.1 n])
    have j := aeval_mem_and_ev_aeval m.1 m.2.1 Q
    rw [hq, zpow_neg, zpow_natCast, mul_assoc, place_ev_c_mul m.1 _ (mul_mem i.1 j.1), place_ev_mul m.1 i.1 j.1, i.2, j.2, place_ev_pow m.1 m.2.1, norm_mul, norm_mul, e, ← norm_pow]
    refine ⟨mul_mem (c_mem_valuationSubring m.1 _) (mul_mem i.1 j.1), ?_⟩
    rw [← norm_ne_zero_iff] at z0 d0
    rw [norm_inv, norm_inv]; field_simp
  refine ⟨fun V m => ⟨(u V m).1, (u V m).2.le⟩, fun V m => ?_⟩
  have i := inv_mem_and_ev_inv m.1 (u V m).1 (norm_ne_zero_iff.1 (by rw [(u V m).2]; exact one_ne_zero))
  exact ⟨i.1, by rw [i.2, norm_inv, (u V m).2, inv_one]⟩
end ProPGrothendieck.SenTheoryCharts
