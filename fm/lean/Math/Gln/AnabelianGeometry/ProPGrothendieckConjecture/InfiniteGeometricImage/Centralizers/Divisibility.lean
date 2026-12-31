import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime]
theorem prime_pow_dvd_sum_of_long_orbits {X : Type} [Fintype X] (σ : X → X) {a M : ℕ} (h : σ^[p ^ a] = id) (R : X → ℤ_[p]) (i : ∀ c, R (σ c) = R c) (z : ∀ c, σ^[p ^ M] c = c → R c = 0) : (p : ℤ_[p]) ^ M ∣ ∑ c, R c := by
  classical
  let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 (.of_comp (f := σ^[(p ^ a).pred]) (by rw [Function.iterate_pred_comp_of_pos _ (pow_pos hp.1.pos a), h]; exact Function.injective_id)))
  rw [← Finset.sum_fiberwise .univ (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) X))]
  refine Finset.dvd_sum (Quotient.ind fun c _ => ?_)
  have e : ∀ g ∈ Subgroup.zpowers τ, ∀ c, R (g c) = R c := fun g m => by
    obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers.2 m : g ∈ Submonoid.powers τ)
    exact n.rec (fun _ => rfl) fun n q c => (congrArg (fun g : Equiv.Perm X => R (g c)) (pow_succ τ n)).trans ((q _).trans (i c))
  rw [Finset.sum_congr rfl (g := fun _ => R c) fun d m => (show d ∈ MulAction.orbit (Subgroup.zpowers τ) c from Quotient.exact (Finset.mem_filter.1 m).2).elim fun g o => o ▸ e g g.2 c, Finset.sum_const, nsmul_eq_mul]
  refine (em (σ^[p ^ M] c = c)).elim (fun o => by simp [z c o]) fun o => Dvd.dvd.mul_right ?_ _
  obtain ⟨j, -, w⟩ := (Nat.dvd_prime_pow hp.1).1 (Function.IsPeriodicPt.minimalPeriod_dvd (f := σ) (congrFun h c))
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight (q := (· ∈ MulAction.orbit (Subgroup.zpowers τ) c)) fun _ => Quotient.eq), ← MulAction.minimalPeriod_eq_card τ c, show Function.minimalPeriod (τ • ·) c = p ^ j from w]
  exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) (pow_dvd_pow p (le_of_not_ge fun l => o (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 (w ▸ pow_dvd_pow p l))))
section
variable {Q : Type} [Group Q] {U O : Subgroup Q} {u : MulAut Q}
theorem natCard_quotient_subtype_congr (e : U ≃ U) (P P' : Q → Prop) (c : ∀ a b : U, (a.1⁻¹ * b ∈ O ↔ (e a).1⁻¹ * e b ∈ O)) (i : ∀ a b : U, a.1⁻¹ * b ∈ O → P' a → P' b) (h : ∀ a : U, P a ↔ P' (e a)) :
    Nat.card {y : U ⧸ O.subgroupOf U // P y.out} = Nat.card {y : U ⧸ O.subgroupOf U // P' y.out} := by
  let E : U ⧸ O.subgroupOf U ≃ U ⧸ O.subgroupOf U := Quotient.congr e fun a b => QuotientGroup.leftRel_apply.trans ((c a b).trans (QuotientGroup.leftRel_apply (s := O.subgroupOf U) (x := e a) (y := e b)).symm)
  refine Nat.card_congr (E.subtypeEquiv fun y => (h _).trans ?_)
  have t : QuotientGroup.mk (e y.out) = QuotientGroup.mk (E y).out := (congrArg E y.out_eq).trans (E y).out_eq.symm
  exact ⟨i _ _ (QuotientGroup.eq.1 t :), i _ _ (QuotientGroup.eq.1 t.symm :)⟩
variable (U O u) in
def cn (w v : Q) : ℕ := Nat.card {y : U ⧸ O.subgroupOf U // y.out.1⁻¹ * w * u y.out * v⁻¹ ∈ O}
variable (n : IsNormalIn U O) (k : ∀ y ∈ O, u y ∈ O)
include n k
theorem twisted_mem_of_inv_mul_mem {w v a b : Q} (m : v ∈ U) (h : a⁻¹ * b ∈ O) (o : a⁻¹ * w * u a * v⁻¹ ∈ O) : b⁻¹ * w * u b * v⁻¹ ∈ O := by
  convert O.mul_mem (O.mul_mem (O.inv_mem h) o) ((n.2 m _).1 (k _ h)) using 1
  simp only [map_mul, map_inv]; group
theorem cn_eq_of_twisted_conj_mem (w : Q) {v v' y : Q} (m : v' ∈ U) (m' : y ∈ U) (h : y⁻¹ * v * u y * v'⁻¹ ∈ O) : cn U O u w v = cn U O u w v' :=
  natCard_quotient_subtype_congr (.mulRight ⟨y, m'⟩) (fun a => a⁻¹ * w * u a * v⁻¹ ∈ O) (fun a => a⁻¹ * w * u a * v'⁻¹ ∈ O) (fun a b => (n.2 (U.inv_mem m') _).trans (iff_of_eq (congrArg (· ∈ O) (by simp [mul_assoc])))) (fun _ _ => twisted_mem_of_inv_mul_mem n k m)
    fun a => (n.2 (U.inv_mem m') _).trans ((O.mul_mem_cancel_right h).symm.trans (iff_of_eq (congrArg (· ∈ O) (by simp [mul_assoc]))))
end
theorem Ke_of_Ke_normal_of_maps_to {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {U N : Subgroup Q} {k : MulAut Q} [N.Normal] (e : IsOpenInvariant k N) (l : N ≤ U) (h : ∀ y ∈ U, k y ∈ U) : IsOpenInvariant k U := by
  obtain ⟨n, n0, f, -⟩ := exists_pow_trivial_on_level (p := 2) e
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
  have : ∀ (n : ℕ), ∀ y ∈ U, (k ^ n) y ∈ U := fun n => n.rec (fun _ => id) fun n q y m => by rw [pow_succ]; exact q _ (h y m)
  exact ⟨Subgroup.isOpen_mono l e.1, fun y => ⟨fun m => by simpa using U.inv_mem (U.mul_mem (l (f y)) (U.inv_mem (show (k ^ n.succ) y ∈ U by rw [pow_succ]; exact this n _ m))), h y⟩⟩
theorem longOrbits_of_hypothesis (rm : LefschetzNumbersIntegralSum) : LongOrbits := by
  intro p _ Y u s U O z zo x xu M hu hs oo no tv cm nc
  classical
  let S : Y.Q → Y.Q := fun w => s w * z
  have c1 : ∀ y, s (u y) = z * u (s y) * z⁻¹ := DFunLike.congr_fun cm
  have c2 : ∀ (n : ℕ) w, conj (S^[n] w) * u * s ^ n = s ^ n * (conj w * u) ∧ S^[n] w = (s ^ n) w * S^[n] 1 := fun n w => by
    induction n with
    | zero => simp
    | succ n q =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc s, ← q.1]
      exact ⟨MulEquiv.ext fun y => by simp [S, c1, mul_assoc], by simp only [S, MulAut.mul_apply]; rw [← mul_assoc, ← map_mul, ← q.2]⟩
  have ou := Subgroup.isOpen_mono no.1 oo
  have cu := hu.1
  have cs := continuous_coe_pow hs.1 (p ^ M)
  obtain ⟨N, cr, hN⟩ := exists_Cr_subset_of_isOpen Y (oo.inter (((O.isClosed_of_isOpen oo).isCompact.prod (U.isClosed_of_isOpen ou).isCompact).image
    (f := fun a => a.2⁻¹ * ((s ^ p ^ M) (x * a.1) * S^[p ^ M] 1) * u a.2 * (x * a.1)⁻¹) (by fun_prop)).isClosed.isOpen_compl) ⟨O.one_mem, fun ⟨⟨o, y⟩, m, e⟩ => nc o m.1 y⁻¹ (U.inv_mem m.2) (by
      rw [Commute, SemiconjBy, mul_assoc (conj y⁻¹), ← (c2 _ _).1, (c2 _ _).2]
      nth_rw 1 [← mul_inv_eq_one.1 e]
      exact MulEquiv.ext fun v => by simp [mul_assoc])⟩
  have := normal_of_Cr cr
  have le : N ≤ O := fun y m => (hN m).1
  have nn : IsNormalIn U N := ⟨le.trans no.1, le_top.trans_eq (Subgroup.normalizer_eq_top N).symm⟩
  have uN := Ke_of_Cr cr cu
  have sN := Ke_of_Cr cr hs.1
  have uU := Ke_of_Ke_normal_of_maps_to uN nn.1 fun y m => by simpa using U.mul_mem m (no.1 (tv y m).1)
  have sU := Ke_of_Ke_normal_of_maps_to sN nn.1 fun y m => by simpa using U.mul_mem m (no.1 (tv y m).2)
  have uO := Ke_of_Ke_normal_of_maps_to uN le fun y m => by simpa using O.mul_mem m (tv y (no.1 m)).1
  obtain ⟨a, ha⟩ := rm p Y u U N hu uU cr.1
  let r : Setoid U := ⟨fun w v => ∃ y ∈ U, y⁻¹ * w * u y * v.1⁻¹ ∈ N, fun w => ⟨1, U.one_mem, by simp⟩, fun ⟨y, m, o⟩ => ⟨y⁻¹, U.inv_mem m, by convert this.conj_mem _ (N.inv_mem o) y using 1; simp [mul_assoc]⟩,
    fun ⟨y, m, o⟩ ⟨y', m', o'⟩ => ⟨y * y', U.mul_mem m m', by convert N.mul_mem (this.conj_mem' _ o y') o' using 1; simp [mul_assoc]⟩⟩
  have fn : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → Finite (U ⧸ V.subgroupOf U) := fun V o => by
    have := V.quotient_finite_of_isOpen o
    have := V.finiteIndex_of_finite_quotient
    infer_instance
  have := fn N cr.1
  have rn : ∀ w v : U, w.1 * v.1⁻¹ ∈ N → Quotient.mk r w = Quotient.mk r v := fun w v o => Quotient.sound ⟨1, U.one_mem, by simpa using o⟩
  have : Finite (Quotient r) := .of_surjective (fun y : U ⧸ N.subgroupOf U => Quotient.mk r y.out) (Quotient.ind fun w => ⟨w, (rn _ _ (Subgroup.Normal.mem_comm ‹_› (QuotientGroup.eq.1 (QuotientGroup.out_eq' (w : U ⧸ N.subgroupOf U)) :))).symm⟩)
  have := Fintype.ofFinite (Quotient r)
  let S' : U → U := fun w => ⟨S w, U.mul_mem ((sU.2 _).2 w.2) (no.1 zo)⟩
  have c3 : ∀ y w v, s (y⁻¹ * w * u y * v⁻¹) = (s y)⁻¹ * S w * u (s y) * (S v)⁻¹ := fun y w v => by simp [S, c1, mul_assoc]
  let σ : Quotient r → Quotient r := Quotient.map S' fun w v ⟨y, m, o⟩ => ⟨s y, (sU.2 y).2 m, c3 y w v ▸ (sN.2 _).2 o⟩
  have si : ∀ n w, σ^[n] (Quotient.mk r w) = Quotient.mk r (S'^[n] w) ∧ (S'^[n] w).1 = S^[n] w := fun n w =>
    ⟨(Function.Semiconj.iterate_right (f := Quotient.mk r) (fun _ => rfl) n w).symm, Function.Semiconj.iterate_right (f := Subtype.val) (fun _ => rfl) n w⟩
  let φ : Quotient r → ℕ := Quotient.lift (fun v => cn U O u x v) fun w v ⟨y, m, o⟩ => cn_eq_of_twisted_conj_mem no (fun y => (uO.2 y).2) x v.2 m (le o)
  let R : Quotient r → ℤ_[p] := fun c => a.sum fun h b => if Quotient.mk r h⁻¹ = c then b else 0
  have l1 : ∀ w : U, 2 - tr p (conj w.1 * u) N = zC p (R (Quotient.mk r w)) * cn U N u w w := fun w => by
    rw [ha N le_rfl nn uN w w.2, map_finsuppSum, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun h _ => ?_
    split_ifs with o
    · obtain ⟨y, m, o⟩ := Quotient.exact o
      rw [← cn_eq_of_twisted_conj_mem nn (fun y => (uN.2 y).2) w w.2 m o]; simp [cn]
    · rw [Nat.card_eq_zero.2 (.inl ⟨fun ⟨y, m⟩ => o (Quotient.sound (s := r) ⟨_, y.out.2, by simpa using m⟩).symm⟩)]; simp
  have l2 : ∀ w : U, R (Quotient.mk r (S' w)) = R (Quotient.mk r w) := fun w => by
    have e : cn U N u w w = cn U N u (S w) (S w) := natCard_quotient_subtype_congr (s.toEquiv.subtypeEquiv fun y => (sU.2 y).symm) (fun a => a⁻¹ * w * u a * w.1⁻¹ ∈ N) (fun a => a⁻¹ * S w * u a * (S w)⁻¹ ∈ N)
      (fun a b => (sN.2 _).symm.trans (by simp)) (fun _ _ => twisted_mem_of_inv_mul_mem nn (fun y => (uN.2 y).2) (S' w).2) fun a => (sN.2 _).symm.trans (by rw [c3]; rfl)
    have n0 : cn U N u w w ≠ 0 := Nat.card_ne_zero.2 ⟨⟨⟨((1 : U) : U ⧸ N.subgroupOf U), twisted_mem_of_inv_mul_mem nn (fun y => (uN.2 y).2) (a := 1) w.2 (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : U) : U ⧸ N.subgroupOf U)).symm :) (by simp)⟩⟩, inferInstance⟩
    refine zC_injective (mul_right_cancel₀ (Nat.cast_ne_zero.2 n0) ?_)
    rw [← l1, e, ← l1 (S' w), ← trace_conj_of_isOpenInvariant (k := conj w.1 * u) (by change Continuous fun y => w * u y * w.1⁻¹; fun_prop) hs.1 ((nn.ke cr.1 w.2).mul uN) sN, mul_inv_eq_of_eq_mul (by simpa using (c2 1 w).1.symm)]
  obtain ⟨_, -, f, g⟩ := exists_pow_trivial_on_level (p := p) sN
  obtain ⟨e, rfl⟩ := g (proP_surfaceGroup Y) hs
  obtain ⟨b, hb⟩ := proP_surfaceGroup Y N cr.1 ‹_›
  obtain ⟨t, ht⟩ := prime_pow_dvd_sum_of_long_orbits σ (a := e + b) (M := M) (funext (Quotient.ind fun w => (si _ w).1.trans (rn _ _ (by
    have q : ∀ j : ℕ, ((S^[p ^ e * j] w : Y.Q) : Y.Q ⧸ N) = w.1 * (S^[p ^ e] 1) ^ j := fun j => j.rec (by simp) fun j q => by
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, (c2 _ _).2, QuotientGroup.mk_mul, ← QuotientGroup.eq.2 (f _), q, pow_succ, mul_assoc]
    rw [(si _ w).2, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, pow_add, q, ← hb, Subgroup.index, pow_card_eq_one']; simp)))) (fun c => (φ c : ℤ_[p]) * R c)
    (Quotient.ind fun w => congrArg₂ (fun (i : ℕ) (j : ℤ_[p]) => (i : ℤ_[p]) * j) (cn_eq_of_twisted_conj_mem no (fun y => (uO.2 y).2) x w.2 U.one_mem (by simpa [S', S, mul_assoc] using (no.2 w.2 _).1 (O.mul_mem (tv w w.2).2 zo))) (l2 w))
    (Quotient.ind fun w o => mul_eq_zero_of_left (Nat.cast_eq_zero.2 (show cn U O u x w = 0 from Nat.card_eq_zero.2 (.inl ⟨fun ⟨y, m⟩ => by
      generalize y.out = y at m
      have m' : x⁻¹ * (y * w * (u y)⁻¹) ∈ O := by simpa [mul_assoc] using (no.2 (U.mul_mem (U.inv_mem xu) y.2) _).1 (O.inv_mem m)
      rw [← Quotient.sound (s := r) (a := ⟨_, U.mul_mem xu (no.1 m')⟩) (b := w) ⟨y, y.2, by simp [mul_assoc]⟩, (si _ _).1] at o
      obtain ⟨v, a, b⟩ := Quotient.exact o
      exact (hN b).2 ⟨(_, v), ⟨m', a⟩, by rw [(si _ _).2, (c2 _ (Subtype.val _)).2]⟩⟩))) _)
  rw [show 2 - tr p (conj x * u) O = zC p (∑ c, (φ c : ℤ_[p]) * R c) by
    rw [ha O le no uO x xu]
    simp only [R, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, Finset.sum_comm (s := Finset.univ), Finset.sum_ite_eq, Finset.mem_univ, if_true, map_sum, map_mul, map_natCast]
    exact Finset.sum_congr rfl fun h _ => by rw [mul_comm, show φ (Quotient.mk r h⁻¹) = cn U O u x h.1⁻¹ from rfl, cn, inv_inv], ht, norm_zC, norm_mul, PadicInt.norm_p_pow, mul_right_comm, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne _)), one_mul]
  exact t.2
end ProPGrothendieck.SO.C
