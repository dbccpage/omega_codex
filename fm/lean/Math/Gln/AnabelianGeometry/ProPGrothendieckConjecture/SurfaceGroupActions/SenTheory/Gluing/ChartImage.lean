import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open IntermediateField Polynomial Filter
variable {p : ℕ} [Fact p.Prime]
theorem isAffinoidOrLineDomain_univ : IsAffinoidOrLineDomain p Set.univ := ⟨∅, ∅, by simp, by simp⟩
theorem isAffinoidOrLineDomain_compl_ball (a : Qb p) {b : Qb p} (h : b ≠ 0) : IsAffinoidOrLineDomain p {z | ‖b‖ ≤ ‖z - a‖} := ⟨{(a, b)}, ∅, by simpa, by simp⟩
theorem isAffinoidOrLineDomain_closedBall (a : Qb p) {b : Qb p} (h : b ≠ 0) : IsAffinoidOrLineDomain p {z | ‖z - a‖ ≤ ‖b‖} := ⟨∅, {(a, b)}, by simpa, by simp⟩
theorem isAffinoidOrLineDomain_inter {Y Z : Set (Qb p)} (h : IsAffinoidOrLineDomain p Y) (k : IsAffinoidOrLineDomain p Z) : IsAffinoidOrLineDomain p (Y ∩ Z) := by
  classical
  obtain ⟨S, T, a, rfl⟩ := h
  obtain ⟨S', T', b, rfl⟩ := k
  refine ⟨S ∪ S', T ∪ T', fun q h => ?_, ?_⟩
  · have := a q; have := b q; simp only [Finset.mem_union] at h; tauto
  · ext z; simp only [Finset.forall_mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
theorem isAffinoidOrLineDomain_forall_mem_multiset (s : Multiset (Qb p)) (Y : Qb p → Set (Qb p)) (h : ∀ a, IsAffinoidOrLineDomain p (Y a)) : IsAffinoidOrLineDomain p {z | ∀ a ∈ s, z ∈ Y a} := by
  induction s using Multiset.induction_on with
  | empty => simpa using isAffinoidOrLineDomain_univ
  | cons a s ih => simp only [Multiset.forall_mem_cons]; exact isAffinoidOrLineDomain_inter (h a) ih
theorem isAffinoidOrLineDomain_affine_preimage {Y : Set (Qb p)} (h : IsAffinoidOrLineDomain p Y) (a : Qb p) {b : Qb p} (b0 : b ≠ 0) : IsAffinoidOrLineDomain p {z | (z - a) / b ∈ Y} := by
  classical
  obtain ⟨S, T, h, rfl⟩ := h
  have n := norm_pos_iff.2 b0
  have e : ∀ z c : Qb p, ‖(z - a) / b - c‖ = ‖z - (a + c * b)‖ / ‖b‖ := fun z c => by rw [← norm_div]; congr 1; field_simp; ring
  refine ⟨S.image fun q => (a + q.1 * b, q.2 * b), T.image fun q => (a + q.1 * b, q.2 * b), fun q k => ?_, ?_⟩
  · simp only [Finset.mem_image] at k
    rcases k with ⟨r, m, rfl⟩ | ⟨r, m, rfl⟩
    exacts [mul_ne_zero (h r (.inl m)) b0, mul_ne_zero (h r (.inr m)) b0]
  · ext z; simp only [Finset.forall_mem_image, Set.mem_ofPred_eq, e, norm_mul, le_div_iff₀ n, div_le_iff₀ n]
variable {X : ClosedCurveField p} (c : AnnulusChart X)
theorem norm_aeval_eq_one_iff_roots {w : Qb p} (h : ‖w‖ ≤ 1) : ‖aeval w c.g‖ = 1 ↔ ∀ a ∈ c.g.aroots (Qb p), 1 ≤ ‖w - a‖ := by
  set P := c.g.map (algebraMap ℤ (Qb p))
  have ni : ∀ n : ℤ, ‖(n : Qb p)‖ = ‖(n : ℚ_[p])‖ := fun n => by rw [← PadicAlgCl.norm_extends, map_intCast]
  obtain ⟨z, z1, hz⟩ := exists_generic_point_on_circle (A := {a | a ∈ P.roots}) P.roots.finite_toSet 0 one_ne_zero
  simp only [sub_zero, norm_one] at z1 hz
  have ez : ‖P.eval z‖ = 1 := by
    obtain ⟨i, hi⟩ := c.un.1
    refine le_antisymm (norm_eval_le_of_coeff_mul_pow_le P z fun i => by simpa [P, z1, ni] using Padic.norm_int_le_one _) ?_
    have := gauss_norm_coeff_mul_pow_le_norm_eval_of_generic P z (fun a m => by simp [hz a m, z1]) i
    simp only [P, coeff_map, eq_intCast, z1, one_pow, mul_one, ni] at this
    exact (not_lt.1 fun l => hi ((Padic.norm_intCast_lt_one_iff).1 l)).trans this
  have ev : ∀ x, ‖P.eval x‖ = ‖P.leadingCoeff‖ * (P.roots.map (‖x - ·‖)).prod := fun x => by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul]; congr 1
    simpa using map_multiset_prod (normHom (α := Qb p)) (P.roots.map (x - ·))
  have l0 : ‖P.leadingCoeff‖ ≠ 0 := fun e => by simp [ev, e] at ez
  have le : ∀ a ∈ P.roots, ‖w - a‖ ≤ ‖z - a‖ := fun a m => by
    rw [hz a m, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h (by simp))
  rw [← eval_map_algebraMap, ← ez]
  show _ ↔ ∀ a ∈ P.roots, _
  rw [ev, ev, mul_right_inj' l0, ← ev, ez]
  refine ⟨fun e a m => not_lt.1 fun l => ?_, fun k => congrArg _ (Multiset.map_congr rfl fun a m => ?_)⟩
  · obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem m
    have pz : 0 < (s.map (‖z - ·‖)).prod := Multiset.prod_pos fun x k => by
      obtain ⟨b, n, rfl⟩ := Multiset.mem_map.1 k
      rw [hz b (by simp [hs, n])]; simp
    have := Multiset.prod_map_le_prod_map₀ (s := s) (‖w - ·‖) (‖z - ·‖) (fun _ _ => norm_nonneg _) fun b n => le b (by simp [hs, n])
    rw [hs, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at e
    have a1 : 1 ≤ ‖z - a‖ := by rw [hz a m]; simp
    nlinarith [norm_nonneg (w - a)]
  · refine (le a m).antisymm ?_
    rw [hz a m]
    exact max_le (k a m) (by rw [norm_sub_eq_max_of_norm_le_norm_sub (h.trans (k a m))]; simp)
theorem isAffinoidOrLineDomain_chartDomain : IsAffinoidOrLineDomain p c.Z := by
  have a : IsAffinoidOrLineDomain p {z | ‖c.ϖ‖ ≤ ‖z‖} := by
    by_cases h : c.ϖ = 0
    · simpa [h] using isAffinoidOrLineDomain_univ
    · simpa using isAffinoidOrLineDomain_compl_ball 0 h
  convert isAffinoidOrLineDomain_inter a (isAffinoidOrLineDomain_inter (isAffinoidOrLineDomain_closedBall 0 one_ne_zero) (isAffinoidOrLineDomain_forall_mem_multiset (c.g.aroots (Qb p)) _ fun a => isAffinoidOrLineDomain_compl_ball a one_ne_zero))
  ext z
  simp only [AnnulusChart.Z, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_zero, norm_one]
  exact and_congr_right fun _ => and_congr_right fun h => norm_aeval_eq_one_iff_roots c h
theorem exists_Af_mem_iff_inv_mem_Z : ∃ Y, IsAffinoidOrLineDomain p Y ∧ ∀ z ≠ 0, z ∈ Y ↔ z⁻¹ ∈ c.Z := by
  have a : ∃ Y, IsAffinoidOrLineDomain p Y ∧ ∀ z : Qb p, z ≠ 0 → (z ∈ Y ↔ ‖c.ϖ‖ ≤ ‖z⁻¹‖) := by
    by_cases h : c.ϖ = 0
    · exact ⟨_, isAffinoidOrLineDomain_univ, by simp [h]⟩
    · exact ⟨_, isAffinoidOrLineDomain_closedBall 0 (inv_ne_zero h), fun z z0 => by simpa using le_inv_comm₀ (norm_pos_iff.2 z0) (norm_pos_iff.2 h)⟩
  have b : ∀ a : Qb p, ∃ Y, IsAffinoidOrLineDomain p Y ∧ ∀ z : Qb p, 1 ≤ ‖z‖ → (z ∈ Y ↔ 1 ≤ ‖z⁻¹ - a‖) := fun a => by
    have i1 : ∀ z : Qb p, 1 ≤ ‖z‖ → ‖z⁻¹‖ ≤ 1 := fun z h => by rw [norm_inv]; exact inv_le_one_of_one_le₀ h
    rcases lt_trichotomy ‖a‖ 1 with l | l | l
    · refine ⟨_, isAffinoidOrLineDomain_closedBall 0 one_ne_zero, fun z h => ⟨fun k => ?_, fun k => ?_⟩⟩
      · have : ‖z⁻¹‖ = 1 := by rw [norm_inv, le_antisymm (by simpa using k) h, inv_one]
        rw [norm_sub_eq_max_of_norm_ne_norm (this ▸ l.ne'), this]; simp
      · rw [norm_sub_eq_max_of_norm_le_norm_sub ((i1 z h).trans k), le_max_iff, norm_inv, one_le_inv₀ (one_pos.trans_le h)] at k
        simpa using k.resolve_right l.not_ge
    · refine ⟨_, isAffinoidOrLineDomain_compl_ball a⁻¹ one_ne_zero, fun z h => ?_⟩
      have z0 := one_pos.trans_le h
      have a0 : a ≠ 0 := norm_pos_iff.1 (l ▸ one_pos)
      have e : ‖z⁻¹ - a‖ = ‖z - a⁻¹‖ / ‖z‖ := by
        rw [← mul_one ‖z - _‖, ← l, ← norm_mul, ← norm_div, norm_sub_rev]; congr 1
        have := norm_pos_iff.1 z0; field_simp
      rw [e, one_le_div z0, Set.mem_ofPred_eq, norm_one]
      refine ⟨fun k => h.eq_or_lt.elim (· ▸ k) fun n => ?_, h.trans⟩
      rw [norm_sub_eq_max_of_norm_ne_norm (by rw [norm_inv, l, inv_one]; exact n.ne')]; simp
    · exact ⟨_, isAffinoidOrLineDomain_univ, fun z h => by rw [norm_sub_eq_max_of_norm_ne_norm ((i1 z h).trans_lt l).ne]; simp [l.le]⟩
  obtain ⟨A, hA, eA⟩ := a
  choose B hB eB using b
  refine ⟨_, isAffinoidOrLineDomain_inter hA (isAffinoidOrLineDomain_inter (isAffinoidOrLineDomain_compl_ball 0 one_ne_zero) (isAffinoidOrLineDomain_forall_mem_multiset (c.g.aroots (Qb p)) B hB)), fun z z0 => ?_⟩
  have e : ‖z⁻¹‖ ≤ 1 ↔ 1 ≤ ‖z‖ := by rw [norm_inv, inv_le_one₀ (norm_pos_iff.2 z0)]
  simp only [AnnulusChart.Z, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_zero, norm_one, eA z z0, e]
  exact and_congr_right fun _ => and_congr_right fun h => by rw [norm_aeval_eq_one_iff_roots c (e.2 h)]; exact forall₂_congr fun a _ => eB a z h
theorem exists_chart_image_line {t : X.Ω} (ht : Transcendental (Qb p) t) (h : ∃ a b : Qb p, t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) :
    ∃ (Y : Set (Qb p)) (φ : Qb p → Qb p) (a : Qb p), IsAffinoidOrLineDomain p Y ∧ φ.Injective ∧ (∀ V ∈ c.Y0, t ∈ V ∧ X.ev V t = φ (X.ev V (c.τ 0)) ∧ X.ev V t ∈ Y) ∧
      ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → X.ev V t ≠ a → X.ev V t ∈ Y → V ∈ c.Y0 := by
  obtain ⟨a, b, h⟩ := h
  have b0 : b ≠ 0 := fun e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, by simpa [e, eq_comm] using h⟩)
  have cb : X.c b ≠ 0 := (_root_.map_ne_zero _).2 b0
  have u : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → (t - X.c a) / X.c b ∈ V ∧ X.ev V ((t - X.c a) / X.c b) = (X.ev V t - a) / b := fun V v m => by
    have := div_mem_and_ev_div v (sub_mem m (c_mem_valuationSubring v a)) (c_mem_valuationSubring v b) (by rwa [placeValue_const v])
    rwa [place_ev_sub v m (c_mem_valuationSubring v a), placeValue_const v, placeValue_const v] at this
  have w : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ x ∈ V, t = X.c a + X.c b * x → t ∈ V ∧ X.ev V t = a + b * X.ev V x := fun V v x m e => by
    have := mul_mem (c_mem_valuationSubring v b) m
    rw [e, place_ev_add v (c_mem_valuationSubring v a) this, placeValue_const v, place_ev_c_mul v _ m]; exact ⟨add_mem (c_mem_valuationSubring v a) this, rfl⟩
  have r : ∀ x : Qb p, (a + b * x - a) / b = x := fun x => by field_simp; ring
  rcases h with h | h
  · have e : (t - X.c a) / X.c b = c.τ 0 := by rw [h]; field_simp; ring
    refine ⟨_, fun x => a + b * x, a, isAffinoidOrLineDomain_affine_preimage (isAffinoidOrLineDomain_chartDomain c) a b0, fun x y k => by simpa [b0] using k, fun V m => ?_, fun V v m n k => ?_⟩
    · obtain ⟨i, j⟩ := w V m.1 _ m.2.1 h
      exact ⟨i, j, by rw [j, Set.mem_ofPred_eq, r]; exact m.2.2.1⟩
    · obtain ⟨i, j⟩ := u V v m
      rw [e] at i j
      exact ⟨v, i, j ▸ ⟨k, div_ne_zero (sub_ne_zero.2 n) b0⟩⟩
  · have e : ((t - X.c a) / X.c b)⁻¹ = c.τ 0 := by rw [h, add_sub_cancel_left, div_right_comm, div_self cb, one_div, inv_inv]
    obtain ⟨Y, hY, eY⟩ := exists_Af_mem_iff_inv_mem_Z c
    refine ⟨_, fun x => a + b * x⁻¹, a, isAffinoidOrLineDomain_affine_preimage hY a b0, fun x y k => by simpa [b0] using k, fun V m => ?_, fun V v m n k => ?_⟩
    · obtain ⟨i', j'⟩ := inv_mem_and_ev_inv m.1 m.2.1 m.2.2.2
      obtain ⟨i, j⟩ := w V m.1 _ i' (div_eq_mul_inv (X.c b) _ ▸ h)
      rw [j'] at j
      exact ⟨i, j, by rw [j, Set.mem_ofPred_eq, r, eY _ (inv_ne_zero m.2.2.2), inv_inv]; exact m.2.2.1⟩
    · obtain ⟨i', j'⟩ := u V v m
      have n' := div_ne_zero (sub_ne_zero.2 n) b0
      obtain ⟨i, j⟩ := inv_mem_and_ev_inv v i' (j' ▸ n')
      rw [e] at i j
      rw [j'] at j
      exact ⟨v, i, j ▸ ⟨(eY _ n').1 k, inv_ne_zero n'⟩⟩
end ProPGrothendieck.SenTheoryCharts
