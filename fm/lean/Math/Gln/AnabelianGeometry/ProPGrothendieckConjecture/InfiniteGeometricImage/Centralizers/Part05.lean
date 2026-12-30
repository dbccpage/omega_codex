import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_p_padicComplex : 0 < ‖(p : ℂ_[p])‖ ∧ ‖(p : ℂ_[p])‖ < 1 ∧ ‖(p : ℂ_[p])‖ * p = 1 := by
  have : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  rw [← map_natCast (zC p), norm_zC, PadicInt.norm_p]
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ this, inv_mul_cancel₀ (by positivity)⟩
theorem norm_eq_of_norm_sub_lt₄ {a b : ℂ_[p]} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by rw [← sub_add_cancel a b, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]
theorem norm_pow_pPow_sub_one {z : ℂ_[p]} (h : ‖z - 1‖ < ‖(p : ℂ_[p])‖) (k : ℕ) : ‖z ^ p ^ k - 1‖ = ‖(p : ℂ_[p])‖ ^ k * ‖z - 1‖ := by
  induction k with
  | zero => simp
  | succ k q =>
    have a := q.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ norm_p_padicComplex.1.le norm_p_padicComplex.2.1.le)).trans_lt h)
    rw [pow_succ, pow_mul, pow_succ', mul_assoc, ← q, ← geom_sum_mul, norm_mul]
    generalize z ^ p ^ k = w at a
    have b := norm_eq_of_norm_sub_lt₄ (a.trans (norm_p_padicComplex.2.1.trans_eq norm_one.symm))
    refine congrArg (· * _) (norm_eq_of_norm_sub_lt₄ (lt_of_le_of_lt ?_ a))
    rw [show ∑ i ∈ Finset.range p, w ^ i - p = ∑ i ∈ Finset.range p, (w ^ i - 1) by simp]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ => by simp [b])
theorem eventually_norm_p_pow_lt {ε : ℝ} (e : 0 < ε) : ∀ᶠ k in atTop, ‖(p : ℂ_[p])‖ ^ k < ε := (tendsto_pow_atTop_nhds_zero_of_lt_one norm_p_padicComplex.1.le norm_p_padicComplex.2.1).eventually_lt_const e
theorem coeff_eq_zero_of_power_sums_small (S : Finset ℂ_[p]) (c : ℂ_[p] → ℂ_[p]) (b : ∀ z ∈ S, ‖z - 1‖ < ‖(p : ℂ_[p])‖) (h : ∀ n j : ℕ, ∀ᶠ k in atTop, ‖∑ z ∈ S, c z * (z ^ p ^ k) ^ (n + 1)‖ ≤ ‖(p : ℂ_[p])‖ ^ (j * k)) : ∀ z ∈ S, c z = 0 := fun w m => by_contra fun c0 => by
  classical
  have n1 : ∀ z ∈ S, ‖z‖ = 1 := fun z o => (norm_eq_of_norm_sub_lt₄ ((b z o).trans (norm_p_padicComplex.2.1.trans_eq norm_one.symm))).trans norm_one
  have a : ∀ T ⊆ S, ∀ n j : ℕ, ∀ᶠ k in atTop, ‖∑ z ∈ S, c z * (∏ y ∈ T, (z ^ p ^ k - y ^ p ^ k)) * (z ^ p ^ k) ^ (n + 1)‖ ≤ ‖(p : ℂ_[p])‖ ^ (j * k) := fun T => by
    induction T using Finset.induction_on with
    | empty => simpa using h
    | insert y T o ih =>
      intro u n j
      obtain ⟨u, v⟩ := Finset.insert_subset_iff.1 u
      filter_upwards [ih v n j, ih v (n + 1) j] with k d e
      refine le_of_eq_of_le (congrArg _ ?_) ((IsUltrametricDist.norm_add_le_max _ (-y ^ p ^ k * _)).trans (max_le e ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (by simp [n1 y u])).trans d))))
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by rw [Finset.prod_insert o]; ring
  obtain ⟨k, d, e⟩ := ((a _ (S.erase_subset w) 0 ((S.erase w).card + 1)).and (eventually_norm_p_pow_lt (p := p) (mul_pos (norm_pos_iff.2 c0) (Finset.prod_pos (s := S.erase w) fun y o => norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_erase.1 o).1.symm))))).exists
  rw [Finset.sum_eq_single_of_mem w m fun z o n => by rw [Finset.prod_eq_zero (f := fun y => z ^ p ^ k - y ^ p ^ k) (Finset.mem_erase.2 ⟨n, o⟩) (sub_self _), mul_zero, zero_mul], norm_mul, norm_mul, norm_pow, norm_pow, n1 w m, one_pow, one_pow, mul_one, norm_prod,
    Finset.prod_congr rfl (g := fun y => ‖(p : ℂ_[p])‖ ^ k * ‖w - y‖) fun y o => by
      have u := n1 y (Finset.mem_of_mem_erase o)
      have y0 : y ≠ 0 := norm_pos_iff.1 (u ▸ one_pos)
      have v : ‖w / y - 1‖ = ‖w - y‖ := by rw [div_sub_one y0, norm_div, u, div_one]
      have := norm_pow_pPow_sub_one (v.trans_lt (sub_add_sub_cancel w 1 y ▸ (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (b w m) ((norm_sub_rev _ _).trans_lt (b y (Finset.mem_of_mem_erase o)))))) k
      rwa [v, div_pow, div_sub_one (pow_ne_zero _ y0), norm_div, norm_pow, u, one_pow, div_one] at this, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul', add_mul, pow_add, one_mul, mul_left_comm] at d
  exact e.not_ge (le_of_mul_le_mul_left d (pow_pos norm_p_padicComplex.1 _))
theorem eventually_pPow_trivial_mod {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {k : MulAut Y.Q} (c : IsOpenCharacteristicSubgroup O) (h : IsFrattiniTrivial p k) : ∀ᶠ j in atTop, ∀ (n : ℕ) y, y⁻¹ * (k ^ (p ^ j * n)) y ∈ O := by
  have := normal_of_Cr c
  obtain ⟨_, -, f, g⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr c h.1)
  obtain ⟨a, rfl⟩ := g (proP_surfaceGroup Y) h
  refine eventually_atTop.2 ⟨a, fun j o n y => QuotientGroup.eq.1 ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le o
  rw [pow_add, mul_assoc, pow_mul]
  exact (congrFun (comp_pow_eq_of_comp_eq (l := QuotientGroup.mk) (_root_.funext fun y => (QuotientGroup.eq.2 (f y)).symm) _) y).symm
theorem No_of_Cr {Y : ClosedProPSurfaceGroup p} {O U : Subgroup Y.Q} (c : IsOpenCharacteristicSubgroup O) (e : O ≤ U) : IsNormalIn U O := ⟨e, le_top.trans_eq (@Subgroup.normalizer_eq_top _ _ O (normal_of_Cr c)).symm⟩
theorem eventually_norm_lefschetz_le (rm : LefschetzNumbersIntegralSum) (od : LongOrbits) (es : IndependentMotionEstimate) (k2 : K2) : ForallCommutingPairs fun p _ _ _ t => ∀ O, IsOpenCharacteristicSubgroup O → ∀ x ∉ O, ∀ j, ∀ᶠ k in atTop, ‖2 - tr p (conj x * t ^ p ^ k) O‖ ≤ ‖(p : ℂ_[p])‖ ^ (j * k) := by
  intro p hp Y s t q hs hq ht cm ps pt O c x xO j
  have h1 : ∀ n : ℕ, HasMultiplier₂ (t ^ n) 1 := fun n => one_pow (M := ℤ_[p]ˣ) n ▸ hasMultiplier_pow ht n
  have loc : ∀ y ≠ 1, ∃ W : Subgroup Y.Q, IsOpen (W : Set Y.Q) ∧ ∀ N ≤ W, IsOpenCharacteristicSubgroup N → ∀ w, y⁻¹ * w ∈ W → ∀ᶠ k in atTop, ‖2 - tr p (conj w * t ^ p ^ k) N‖ ≤ ‖(p : ℂ_[p])‖ ^ ((j + 1) * k) := fun y y1 => by
    obtain ⟨U, f, n, a, b, d, e, g⟩ := k2 p Y s t q hs hq ht cm ps pt y y1
    obtain ⟨W, hW⟩ := es p Y _ _ _ (hasMultiplier_pow hs _) (fun o => hq (o.of_pow (pow_ne_zero n hp.1.ne_zero))) (h1 _) (cm.pow_pow _ _) (ps.pow _) (pt.pow _) U f y a b d e g
    refine ⟨W ⊓ U, W.isOpen.inter a.1, fun N le cN w m => ?_⟩
    obtain ⟨i, hi⟩ := (eventually_pPow_trivial_mod cN (ps.pow (p ^ n))).exists
    rw [← map_add_atTop_eq_nat n, eventually_map]
    filter_upwards [hW (j + 2), eventually_pPow_trivial_mod cN (pt.pow (p ^ n)), eventually_ge_atTop (i + (j + 1) * n)] with k u v z
    obtain ⟨M, r⟩ := Nat.exists_eq_add_of_le (show i ≤ (j + 2) * k by nlinarith)
    have := od p Y _ _ U N 1 N.one_mem w (by simpa using U.mul_mem (by_contra fun o => e.ne_zero (d.2.1 y o)) m.2) M (by simpa using hasMultiplier_pow (h1 _) (p ^ k * 1)) ((ps.pow _).pow _) cN.1 (No_of_Cr cN fun _ o => (le o).2)
      (fun y _ => ⟨v 1 y, hi 1 y⟩) (by simpa using ((cm.pow_pow _ _).pow_pow _ _).eq) fun o o1 g g1 => by simpa only [mul_one, ← mul_assoc, mul_inv_cancel, one_mul, r, pow_add, pow_mul] using u _ (W.mul_mem m.1 (le o1).1) g g1
    rw [pow_add, pow_mul' t]
    refine (le_of_mul_le_mul_right (mul_one (p ^ k) ▸ this.trans_eq ?_) (pow_pos (Nat.cast_pos.2 hp.1.pos) M)).trans (pow_le_pow_of_le_one norm_p_padicComplex.1.le norm_p_padicComplex.2.1.le (by nlinarith))
    rw [← mul_pow, norm_p_padicComplex.2.2, one_pow]
  choose! W o hW using loc
  have n1 : ∀ y ∈ (O : Set Y.Q)ᶜ, y ≠ 1 := fun y m e => m (e ▸ O.one_mem)
  obtain ⟨T, a, b⟩ := c.1.isClosed_compl.isCompact.elim_nhds_subcover (fun y => {w | y⁻¹ * w ∈ W y}) fun y m => ((o y (n1 y m)).preimage (continuous_const_mul _)).mem_nhds (by simp)
  obtain ⟨N, cN, le⟩ := exists_Cr_subset_of_isOpen Y (c.1.inter (isOpen_biInter_finset fun y m => o y (n1 y (a y m)))) (by simp)
  have := N.quotient_finite_of_isOpen cN.1
  have := N.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (O ⧸ N.subgroupOf O)
  have i0 := norm_pos_iff.2 (Nat.cast_ne_zero (R := ℂ_[p]).2 (Subgroup.FiniteIndex.index_ne_zero (H := N.subgroupOf O)))
  filter_upwards [eventually_norm_p_pow_lt (p := p) i0, eventually_all.2 fun g : O ⧸ N.subgroupOf O => (Set.mem_iUnion₂.1 (b (show g.out.1 * x ∈ _ from mt (O.mul_mem_cancel_left g.out.2).1 xO))).elim fun y m => m.elim fun m w =>
    hW y (n1 y (a y m)) N (fun z u => Set.mem_iInter₂.1 (le u).2 y m) cN _ w] with k u v
  have h2 : HasMultiplier₂ (conj x * t ^ p ^ k) 1 := one_mul (1 : ℤ_[p]ˣ) ▸ multiplier_Hm_mul (hasMultiplier_conj_one x) (h1 _)
  refine le_of_mul_le_mul_left (((norm_mul _ _).symm.trans (congrArg _ ((finsum_lefschetz_conj_eq_relIndex_mul rm h2 (Ke_of_Cr c h2.1) (Ke_of_Cr cN h2.1) (No_of_Cr cN fun _ m => (le m).1)).symm.trans (finsum_eq_sum_of_fintype _)))).trans_le
    ((IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_pos (norm_p_padicComplex (p := p)).1 ((j + 1) * k)).le fun g _ => by rw [← mul_assoc, ← map_mul]; exact v g).trans ?_)) i0
  rw [add_mul, pow_add, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right u.le (by positivity)
set_option maxHeartbeats 500000 in
theorem commutingPairUniform_of_longOrbits (rm : LefschetzNumbersIntegralSum) (od : LongOrbits) (es : IndependentMotionEstimate) (s1 : S1) (k2 : K2) : CommutingPairUniform := by
  intro p hp Y s t q hs hq ht cm ps pt V oV
  classical
  have h1 : ∀ n : ℕ, HasMultiplier₂ (t ^ n) 1 := fun n => one_pow (M := ℤ_[p]ˣ) n ▸ hasMultiplier_pow ht n
  obtain ⟨O, c, le⟩ := exists_Cr_subset_of_isOpen Y oV V.one_mem
  obtain ⟨h, x, l, -, B⟩ := exists_surface_generators_dual_basis Y c.1
  obtain ⟨N, cN, hN⟩ := exists_Cr_subset_of_isOpen Y (c.1.inter (isOpen_iInter_of_finite fun i => isOpen_lt (B.1 i).1.1.norm continuous_const)) ⟨O.one_mem, Set.mem_iInter.2 fun i =>
    (norm_eq_zero.2 (by simpa using (B.1 i).1.2.2 1 (one_mem _) 1 (one_mem _))).trans_lt (half_pos (norm_p_padicComplex (p := p)).1)⟩
  filter_upwards [eventually_pPow_trivial_mod cN pt] with j tv n
  have cu := (h1 (p ^ j)).1
  let A := (zC p).mapMatrix (mx l (Subtype.val ∘ x) (t ^ p ^ j))
  obtain ⟨P, a, b⟩ := exists_separable_annihilator_pb_pow ht.1 (s1 p Y s t q hs hq ht cm ps pt) (pow_ne_zero j hp.1.ne_zero) (Ke_of_Cr c cu)
  have sp := a.of_dvd (minpoly.dvd _ A ((Eo_aeval_pb_iff_aeval_matrix B cu (Ke_of_Cr c cu) P).1 b))
  let S := insert 1 (minpoly ℂ_[p] A).roots.toFinset
  have z : ∀ y ∉ O, 2 - tr p (conj y * t ^ (p ^ j * n)) O = 0 := fun y yO => by
    let φ : ℂ_[p][X] →ₗ[ℂ_[p]] ℂ_[p] := (2 : ℂ_[p]) • leval 1 - Matrix.traceLinearMap _ _ _ ∘ₗ LinearMap.mulLeft _ ((zC p).mapMatrix (mx l (Subtype.val ∘ x) (conj y))) ∘ₗ (aeval A).toLinearMap
    have e : ∀ m : ℕ, 2 - tr p (conj y * (t ^ p ^ j) ^ m) O = ∑ z ∈ S, φ (Lagrange.basis S id z) * z ^ m := fun m => by
      have v : ∀ z ∈ S, (X ^ m - Lagrange.interpolate S id (· ^ m)).eval z = 0 := fun z o => by rw [eval_sub, show eval z _ = _ from Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) o]; simp
      have : φ (X ^ m - Lagrange.interpolate S id (· ^ m)) = 0 := by
        generalize X ^ m - Lagrange.interpolate S id (· ^ m) = f at v
        simp [φ, v 1 (Finset.mem_insert_self _ _), aeval_eq_zero_of_dvd_aeval_eq_zero ((eq_or_ne f 0).elim (fun o => o ▸ dvd_zero _) fun o => (IsAlgClosed.splits _).dvd_of_roots_le_roots sp.ne_zero
          ((Multiset.le_iff_subset (nodup_roots sp)).2 fun z w => (mem_roots o).2 (v z (Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 w))))) (minpoly.aeval _ A)]
      rw [map_sub, sub_eq_zero, Lagrange.interpolate_apply, map_sum] at this
      rw [B.tr (k := conj y * _) ((hasMultiplier_conj_one y).1.comp (continuous_coe_pow cu m)) (Ke_of_Cr c ((hasMultiplier_conj_one y).1.comp (continuous_coe_pow cu m))), B.mul (hasMultiplier_conj_one y).1 (Ke_of_Cr c (hasMultiplier_conj_one y).1), B.pow cu (Ke_of_Cr c cu), AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_mul, map_pow]
      exact Eq.trans (by simp [φ, A]) (this.trans (Finset.sum_congr rfl fun z _ => by rw [C_mul', map_smul, smul_eq_mul, mul_comm]))
    rw [pow_mul, e]
    refine Finset.sum_eq_zero fun w m => mul_eq_zero_of_left (coeff_eq_zero_of_power_sums_small S (fun z => φ (Lagrange.basis S id z)) (fun z o => (Finset.mem_insert.1 o).elim (fun o => by simpa [o] using hp.1.ne_zero) fun o => ?_) (fun n i => ?_) w m) _
    · obtain ⟨v, v0, w⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((A.eval_charpoly z).symm.trans (((mem_roots sp.ne_zero).1 (Multiset.mem_toFinset.1 o)).dvd A.minpoly_dvd_charpoly))
      refine lt_of_le_of_lt (le_of_mul_le_mul_right ((norm_smul _ v).symm.trans_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)) (norm_pos_iff.2 v0)) (half_lt_self norm_p_padicComplex.1)
      rw [show (z - 1) • v = (A - 1).mulVec v by rw [Matrix.sub_mulVec, sub_eq_zero] at w; rw [Matrix.sub_mulVec, ← w, sub_smul]; ext; simp]
      change ‖∑ r, (A - 1) i r * v r‖ ≤ _
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun r _ => (norm_mul _ _).trans_le (mul_le_mul (le_of_eq_of_le ?_ (le_of_lt (Set.mem_iInter.1 (hN (tv 1 (x r))).2 i))) (norm_le_pi_norm v r) (norm_nonneg _) (by positivity))
      rw [← map_one (zC p).mapMatrix, ← map_sub, ← B.one, mul_one]
      exact (norm_zC _).trans (congrArg _ (sub_eq_iff_eq_add'.2 ((congrArg (l i) (mul_inv_cancel_left (x r).1 ((t ^ p ^ j) (x r))).symm).trans ((B.1 i).1.2.2 _ (x r).2 _ (by simpa using (hN (tv 1 (x r))).1)))))
    · filter_upwards [eventually_norm_lefschetz_le rm od es k2 p Y s _ q hs hq (h1 (p ^ j * (n + 1))) (cm.pow_right _) ps (pt.pow _) O c y yO i] with k u
      rwa [pow_mul t, ← pow_mul, e, Finset.sum_congr rfl fun z _ => congrArg (_ * ·) (pow_mul' z _ _)] at u
  have := O.quotient_finite_of_isOpen c.1
  have := O.finiteIndex_of_finite_quotient
  have w : ∀ W, O ≤ W → 2 - tr p (t ^ (p ^ j * n)) O = O.relIndex W * (2 - tr p (t ^ (p ^ j * n)) W) := fun W e => by
    have i1 : ∀ g : W ⧸ O.subgroupOf W, g.out.1 ∈ O ↔ g = (1 : W) := fun g => by
      conv_rhs => rw [← g.out_eq', eq_comm, QuotientGroup.eq]
      simp [Subgroup.mem_subgroupOf]
    rw [← finsum_lefschetz_conj_eq_relIndex_mul rm (h1 _) ⟨Subgroup.isOpen_mono e c.1, fun y => by rw [← mul_inv_cancel_left y ((t ^ _) y), W.mul_mem_cancel_right (e (hN (tv n y)).1)]⟩ (Ke_of_Cr c (h1 _).1) (No_of_Cr c e),
      finsum_eq_single _ _ fun g o => z _ (mt (i1 g).1 o), tr_conj_mul (h1 _).1 (Ke_of_Cr c (h1 _).1) ((i1 _).2 rfl)]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero (H := O.subgroupOf V))) ((w V le).symm.trans ((w ⊤ le_top).trans ?_))
  rw [Subgroup.relIndex_top_right, ← Subgroup.relIndex_mul_index le, Nat.cast_mul, mul_assoc]; rfl
end ProPGrothendieck.SO.C
