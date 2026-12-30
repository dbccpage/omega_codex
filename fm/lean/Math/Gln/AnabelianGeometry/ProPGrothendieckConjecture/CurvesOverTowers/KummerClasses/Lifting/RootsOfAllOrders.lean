import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Lifting.FiniteOrderMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PadicInt Topology Multiplicative
open scoped Pointwise
variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {t b : X.Ω} {V : X.ValuationRings} {ρ : Qb p} {s g : X.Au} {η : ℕ → Qb p} {e : X.Au → ℤ_[r]}
theorem kernel_le_curveGroup_roots : A.K ≤ A.J := sInf_le ⟨le_rfl, (l1_cs A).2, fun _ _ _ _ j _ => j⟩
theorem k1_z (h : A.IsPadicClass r e) (k : ∀ H, A.IsCoveringGroup H → s ∈ H) : e s = 0 := by_contra fun n =>
  (h.2.2 _ (compl_singleton_mem_nhds (Ne.symm n))).elim fun H o => o.2 s (k H o.1) rfl
theorem k1_K (h : A.IsPadicClass r e) : ∀ k ∈ A.K, e k = 0 := fun _ m => k1_z h (Subgroup.mem_sInf.1 m)
theorem k1_Z0 (h : A.IsPadicClass r e) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (n : V ∉ A.C) : A.Z0 V e := fun s j q => k1_z h fun _ o => o.2.2 V v n s j q
theorem class_surjective_of_isUnit_apply (hp : p ≠ 2) (h : A.IsPadicClass r e) (j : s ∈ A.J) (u : IsUnit (e s)) : e.Surjective := by
  obtain ⟨S, -, q, t, m, ht⟩ := A.lv
  let F := IntermediateField.adjoin ℚ_[p] (S ∪ X.ConstantField₃)
  have := isGalois_intermediateField_of_mem ev_holds₂ hp ht (F := F) (IntermediateField.subset_adjoin _ _ (.inl m))
  rw [← Fx_adjoin_eq] at q
  let φ : (X.Ω ≃ₐ[F] X.Ω) →* Multiplicative ℤ_[r] := .mk' (fun a => ofAdd (e (galEquivFixingSubgroup F a))) fun a c => by
    rw [map_mul, Subgroup.coe_mul, h.1 _ (q.ge (galEquivFixingSubgroup F a).2) _ (q.ge (galEquivFixingSubgroup F c).2), ofAdd_add]
  have c : Continuous φ := continuous_of_continuousAt_one φ (by
    rw [ContinuousAt, map_one]
    intro W w
    obtain ⟨H, ⟨-, ⟨T, fT, o⟩, -⟩, k⟩ := h.2.2 W w
    refine mem_map.2 (mem_of_superset ((isOpen_setOf_fixes_of_finite fT).mem_nhds fun _ _ => rfl) fun a y => k (galEquivFixingSubgroup F a).1 (o _ ?_))
    rw [Fx_union_eq_inf]
    exact ⟨mem_Fx_iff_forall_apply_eq.2 y, (l1_cs A).1 (q.ge (galEquivFixingSubgroup F a).2)⟩)
  obtain ⟨u, hu⟩ := u
  intro x
  have : ∀ y : ℤ_[r], ofAdd (y * u) ∈ Set.range φ := fun y => denseRange_natCast.induction_on (p := fun y => ofAdd (y * u.1) ∈ Set.range φ) y
    ((isCompact_range c).isClosed.preimage (continuous_ofAdd.comp (continuous_mul_const _))) fun n => ⟨(galEquivFixingSubgroup F).symm ⟨s, q.le j⟩ ^ n, by
      rw [map_pow, hu, ← nsmul_eq_mul, ofAdd_nsmul]
      exact congrArg (fun a => ofAdd (e a.1) ^ n) ((galEquivFixingSubgroup F).apply_symm_apply _)⟩
  obtain ⟨a, y⟩ := this (x * u⁻¹.1)
  exact ⟨_, (ofAdd.injective y).trans (u.inv_mul_cancel_right x)⟩
def k1_R (τ : ℕ → X.Ω) : Prop := (∀ m ≠ 0, ∀ n, τ (n * m) ^ m = τ n) ∧ τ 0 = 1
theorem exists_root_system_apply_one_eq (t : X.Ω) : ∃ τ, k1_R τ ∧ τ 1 = t := by
  choose F hF using fun (k : ℕ) (a : X.Ω) => IsAlgClosed.exists_pow_nat_eq a k.succ_pos
  let u : ℕ → X.Ω := Nat.rec t F
  have h j d : ∃ c, u (j + d) ^ c = u j ∧ c * j.factorial = (j + d).factorial := by
    induction d with
    | zero => exact ⟨1, by simp⟩
    | succ d ih =>
      obtain ⟨c, a, k⟩ := ih
      exact ⟨(j + d + 1) * c, by rw [pow_mul, ← a]; exact congrArg (· ^ c) (hF _ _), by rw [mul_assoc, k]; rfl⟩
  refine ⟨fun n => u n ^ (n.factorial / n), ⟨fun m m0 n => ?_, by simp⟩, hF 0 t⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · simp
  obtain ⟨d, k⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right n m0.bot_lt)
  obtain ⟨c, a, q⟩ := h n d
  rw [← k] at a q
  simp only
  rw [← a, ← pow_mul, ← pow_mul]
  congr 1
  refine Nat.eq_of_mul_eq_mul_right n0 ?_
  rw [mul_assoc, mul_assoc, mul_comm m, Nat.div_mul_cancel (Nat.dvd_factorial (Nat.mul_pos n0 m0.bot_lt) le_rfl), Nat.div_mul_cancel (Nat.dvd_factorial n0 le_rfl), q]
theorem class_apply_eq_of_fixes_place_and_roots (z : IsCompatibleRootsOfUnity₃ r η) {τ : ℕ → X.Ω} (hτ : k1_R τ) {c R} (h : A.IsKummerClassOnSheet (τ 1) V ρ b η e c R) {u u' : X.Au} (j : u ∈ A.J) (j' : u' ∈ A.J)
    (k : (u⁻¹ * g) • V = V ∧ ∀ n, (u⁻¹ * g) (τ n) = τ n) (k' : (u'⁻¹ * g) • V = V ∧ ∀ n, (u'⁻¹ * g) (τ n) = τ n) : e u = e u' := by
  have q : u'⁻¹ * u = u'⁻¹ * g * (u⁻¹ * g)⁻¹ := by group
  have i := mul_mem (inv_mem j') j
  have := (l1_z z h).2 _ i 0 (by rw [q, mul_smul, inv_smul_eq_iff.2 k.1.symm, k'.1]) fun m y w => by
    have a := hτ.1 _ (NeZero.ne (r ^ m)) 1
    have t0 : τ 1 ≠ 0 := fun z => h.1.1 (z ▸ isAlgebraic_zero)
    obtain ⟨n, -, o⟩ := ((z m).1.map_of_injective X.c.injective).eq_pow_of_pow_eq_one (ξ := y / τ (1 * r ^ m)) (by rw [div_pow, w, a, div_self t0])
    rw [eq_div_iff fun z => t0 (by rw [← a, z, zero_pow (NeZero.ne _)])] at o
    rw [← o, map_mul, map_pow, mem_Fx_Cs_iff.1 ((l1_cs A).1 i), q, AlgEquiv.mul_apply, show (u⁻¹ * g)⁻¹ _ = _ from (u⁻¹ * g).symm_apply_eq.2 (k.2 _).symm, k'.2]
    simp [l1_ap]
  rw [← mul_inv_cancel_left u' u, h.2.1.1 _ j' _ i, this, mul_zero, add_zero]
theorem isUnit_of_class_apply_eq_one (z : IsCompatibleRootsOfUnity₃ r η) {c R} (h : A.IsKummerClassOnSheet t V ρ b η e c R) (j : s ∈ A.J) (a : s • V = V) (o : e s = 1) : IsUnit c := by_contra fun n => by
  have w := h.1.2.2.2.1.2.1
  have t0 : t ≠ 0 := fun z => h.1.1 (z ▸ isAlgebraic_zero)
  obtain ⟨τ, q⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (r ^ 1))
  obtain ⟨μ, -, d⟩ := sl_mu (NeZero.ne _) (w := τ) (fun e => t0 (by rw [← q, e, zero_pow (NeZero.ne _)])) (s := s) (q.symm ▸ mem_Fx_singleton_iff.1 (h.1.2.1 j))
  obtain ⟨y, f, e1, o1, ei, u⟩ := h.2.2 1
  have k := multiplier_eq_pow_of_ev_eq_one (NeZero.ne _) t0 w.1.1 e1 q (u V w).1 o1 ((l1_cs A).1 j) a (map_pow X.c _ _ ▸ ei s j) d
  have c0 : toZModPow 1 c = 0 := (ker_toZModPow 1).ge (by rw [pow_one, ← maximalIdeal_eq_span_p]; exact n)
  rw [l1_ap c, c0, ZMod.val_zero, pow_zero, ← pow_zero (η 1), compatibleRoot_pow_eq_pow_iff_natCast_eq z, natCast_appr_eq_toZModPow₂, o, map_one, Nat.cast_zero] at k
  have : Fact (1 < r ^ 1) := ⟨by simpa using (Fact.out : r.Prime).one_lt⟩
  exact one_ne_zero k
theorem k1_e0 (eu : EulerRankExistsUnique) (hp : p ≠ 2) (c4 : A.C4) (v : V ∈ A.C) : ∃ e, A.IsPadicClass r e ∧ ∃ s ∈ A.J, s • V = V ∧ e s = 1 := by
  let B : CurveWithCusps X := ⟨A.J, {W ∈ A.C | ∀ s ∈ A.J, s • V ≠ W}, A.lv, fun W w => ⟨(A.st W w.1).1, fun s j => ⟨(A.st W w.1).2 s j, fun u k q =>
    w.2 _ (mul_mem (inv_mem j) k) (by rw [mul_smul, q, inv_smul_smul])⟩⟩, A.fin.imp fun _ a => ⟨a.1, fun W w => a.2 W w.1⟩⟩
  obtain ⟨W, h⟩ := c4
  refine ((eu p X hp B (by_contra fun n => ?_)).2 A V rfl (fun n => n.2 1 (one_mem _) (one_smul _ _)) fun W => ⟨fun w => ?_, ?_⟩).2 r
  · have k i : ∃ s ∈ A.J, s • V = W i := by_contra fun o => n ⟨W i, (h i).1, fun s j q => o ⟨s, j, q⟩⟩
    obtain ⟨s, j, q⟩ := k 0
    obtain ⟨s', j', q'⟩ := k 1
    exact absurd ((h 0).2 1 _ (mul_mem j' (inv_mem j)) (by rw [mul_smul, ← q, inv_smul_smul, q'])) (by decide)
  · exact or_iff_not_imp_right.2 fun o => ⟨w, fun s j q => o ⟨s, j, q⟩⟩
  · rintro (w | ⟨s, j, rfl⟩)
    exacts [w.1, (A.st V v).2 s j]
theorem conjAction_eq_self_iff {M : Type} [AddCommGroup M] {e : X.Au → M} : cj M g e = e ↔ ∀ s, e (g⁻¹ * s * g) = e s := funext_iff
theorem conj_mem_group_iff_of_normalizes (h : A.NormalisesGroupAndCusps g) : g⁻¹ * s * g ∈ A.J ↔ s ∈ A.J := by rw [← h.1]; simp [mul_assoc]
theorem k1_tr {n R} (P : A.IsClosedIsomorphismGraph₂ A' n R) {g : X.Au × X'.Au} (m : g ∈ R) {e' : X'.Au → ℤ_[r]} (h : A'.IsPadicClass r e') (k : MatchAlongGraph A R e e') (c : cj ℤ_[r] g.1 e = e) : cj ℤ_[r] g.2 e' = e' := conjAction_eq_self_iff.2 fun s' => by
  have o : A'.NormalisesGroupAndCusps g.2 := (P.2.1.nm _ ⟨g, m, rfl⟩).1
  by_cases j' : s' ∈ A'.J
  · obtain ⟨s, q⟩ := P.2.1.su s' j'
    have j : s ∈ A.J := ((P.2.1.nm _ q).2 (res_eq_one_iff_fixes_Cs.2 ((l1_cs A').1 j'))).2
    obtain ⟨y, q, ⟨⟩⟩ := q
    exact (k _ (mul_mem (mul_mem (inv_mem m) q) m) ((conj_mem_group_iff_of_normalizes (P.1.nm g m).1).2 j)).symm.trans ((conjAction_eq_self_iff.1 c _).trans (k _ q j))
  · rw [h.2.1 _ j', h.2.1 _ (mt (conj_mem_group_iff_of_normalizes o).1 j')]
def k1_C {M : Type} [AddCommGroup M] (e : X.Au → M) : Subgroup X.Au where
  carrier := {g | cj M g e = e}
  one_mem' := conjAction_eq_self_iff.2 (by simp)
  mul_mem' {g h} a c := conjAction_eq_self_iff.2 fun s => by rw [← conjAction_eq_self_iff.1 a s, ← conjAction_eq_self_iff.1 c (g⁻¹ * s * g)]; simp [mul_assoc]
  inv_mem' {g} a := conjAction_eq_self_iff.2 fun s => by rw [← conjAction_eq_self_iff.1 a]; simp [mul_assoc]
theorem curveGroup_le_of_class (h : A.IsPadicClass r e) : A.J ≤ k1_C e := fun g m => conjAction_eq_self_iff.2 fun s => by
  by_cases j : s ∈ A.J
  · have := h.1 _ (inv_mem m) _ m
    rw [inv_mul_cancel, k1_K h 1 (one_mem _)] at this
    rw [h.1 _ (mul_mem (inv_mem m) j) _ m, h.1 _ (inv_mem m) _ j]
    linear_combination -this
  · rw [h.2.1 _ j, h.2.1 _ fun o => j ((mul_mem_cancel_left (inv_mem m)).1 ((mul_mem_cancel_right m).1 o))]
def k1_H (X : ClosedCurveField p) : Subgroup X.Au := (padicInertiaSubgroup p ⊓ ⨅ m, MulAction.stabilizer _ (X.ζ m)).comap X.res
theorem mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta : g ∈ k1_H X ↔ X.res g ∈ padicInertiaSubgroup p ∧ ∀ m, X.res g (X.ζ m) = X.ζ m := and_congr_right' Subgroup.mem_iInf
theorem exists_pow_mul_of_Nr (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (h : g t = t) {P} (k : HyperbolicCurves.HoldsNearIdentity₃ X P) : ∃ n ≠ 0, ∀ m, P (g ^ (n * m)) := by
  obtain ⟨S, f, k⟩ := k
  obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (finiteIndex_Fx_subgroupOf ev_holds₂ hp ht le_rfl f).index_ne_zero (mem_Fx_singleton_iff.2 h)
  exact ⟨n, n0.ne', fun j => k _ (pow_mul g n j ▸ pow_mem m.1 j)⟩
theorem k1_lift (ba : ClassBasesAndAction) (hp : p ≠ 2) (ne : r ≠ p) (c4 : A.C4) (v : V ∈ A.C) (sh : A.IsDiscSheet₂ t V ρ b) {γ : padicAbsGaloisGroup p} (h : Tendsto (fun k => γ ^ r ^ k) atTop (𝓝 1)) :
    ∃ j ≠ 0, (∀ m, (γ ^ j) (X.ζ m) = X.ζ m) ∧ ∃ g, X.res g = γ ^ j ∧ FixesParameterAndClasses A t V g := by
  obtain ⟨k, U, π, c, q⟩ := (ba p X hp A t ρ b V v c4 sh).2
  obtain ⟨i, m⟩ := (h.eventually U.mem_nhds_one).exists
  let σ : U := ⟨_, m⟩
  have a : Tendsto (fun k => σ ^ r ^ k) atTop (𝓝 1) := tendsto_subtype_rng.2 (by simpa [σ, ← pow_mul, ← pow_add, add_comm] using (tendsto_add_atTop_iff_nat i).2 h)
  obtain ⟨j, o⟩ := k1_gl ne (π σ).1 (by simpa [Function.comp_def] using ((Units.continuous_val.comp c).tendsto 1).comp a)
  have o : π (σ ^ r ^ j) = 1 := Units.ext (by simpa using o)
  obtain ⟨⟨g, g1, g2, g3, g4⟩, q1, q2⟩ := q (σ ^ r ^ j)
  refine ⟨r ^ i * r ^ j, NeZero.ne _, ?_⟩
  rw [pow_mul]
  exact ⟨q1 o, g, g1, (q2 g g1 g2 ⟨1, one_mem _, by rwa [one_mul]⟩ g4).1 o⟩
end ProPGrothendieck.CurvesOverTowers
