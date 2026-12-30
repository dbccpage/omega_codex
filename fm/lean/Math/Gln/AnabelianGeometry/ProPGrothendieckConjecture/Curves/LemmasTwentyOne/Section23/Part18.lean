import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Polynomial IntermediateField Finset ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.V
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {V V' V'' : ValuationSubring T.KK} {U K : Subgroup Y.Q}
theorem w3_mv (g) (a) : a ∈ mv T g V ↔ T.af g⁻¹ a ∈ V := by rw [map_inv]; rfl
theorem translate_translate₂ (g g') : mv T g (mv T g' V) = mv T (g * g') V := SetLike.ext fun a => by rw [w3_mv, w3_mv, w3_mv, mul_inv_rev, map_mul]; rfl
theorem w3_m1 : mv T 1 V = V := SetLike.ext fun a => by rw [w3_mv, inv_one, map_one]; rfl
theorem isPlace_translate_of_isPlace (g) (h : IsPlaceTrivialOnConstants (Qb p) V) : IsPlaceTrivialOnConstants (Qb p) (mv T g V) := ⟨fun o => h.1 (by rw [← w3_m1 (V := V), ← inv_mul_cancel g, ← translate_translate₂, o]; rfl),
  fun a o => (w3_mv ..).2 (h.2 _ (o.algHom (AlgEquiv.ofRingEquiv (f := T.af g⁻¹) (T.lin.1 _)).toAlgHom))⟩
theorem w3_k (h : IsPlaceTrivialOnConstants (Qb p) V) (c) : algebraMap (Qb p) _ c ∈ V := h.2 _ (isAlgebraic_algebraMap c)
theorem w3_tr {g a} {c : Qb p} (r : hasValueAtPlace₃ (mv T g⁻¹ V) a c) : hasValueAtPlace₃ V (T.af g a) c := by
  rw [hasValueAtPlace₃, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at r ⊢
  rwa [← T.lin.1 g, ← map_sub, ← map_inv₀, _root_.map_eq_zero, ← inv_inv g, ← w3_mv]
theorem conjugate_trans (a : PlaceRelationOverLayer T U V V') (b : PlaceRelationOverLayer T U V' V'') : PlaceRelationOverLayer T U V V'' := let ⟨g, m, e⟩ := a; let ⟨g', m', e'⟩ := b; ⟨g' * g, mul_mem m' m, by rw [← translate_translate₂, e, e']⟩
theorem w3_cs (a : PlaceRelationOverLayer T U V V') : PlaceRelationOverLayer T U V' V := let ⟨g, m, e⟩ := a; ⟨g⁻¹, inv_mem m, by rw [← e, translate_translate₂, inv_mul_cancel, w3_m1]⟩
theorem action_eq_of_mem_fixed {z} (h : z ∈ fx (Qb p) T.af U) : ∀ g ∈ U, T.af g z = z := fun g m =>
  (adjoin_le_iff (S := {z | ∀ d ∈ U, T.af d z = z}) (T := ((T.af g).toRingHom.eqLocusField (.id _)).toIntermediateField (T.lin.1 g))).2 (fun _ o => o g m) h
theorem exists_eq_linear_in_x_of_valuation_le {e : El T} (ok : e.EllipticSubgroupCondition K) (U : OpenSubgroup Y.Q) (l : K ≤ U) (P : ∀ u w, LiesOnCubicCurve (e.f U) u w → ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ ¬ PlaceRelationOverLayer T U e.O V ∧ e.u U V = u ∧ e.w U V = w) :
    (∀ g ∈ U, T.af g (e.x U) = e.x U ∧ T.af g (e.y U) = e.y U) ∧ e.D (e.x U) = 2 * e.y U ∧ e.y U ^ 2 = ∏ j, (e.x U - algebraMap (Qb p) _ (e.u U (e.E j))) ∧ e.O.valuation (e.y U) ^ 2 = e.O.valuation (e.x U) ^ 3 ∧
    hasValueAtPlace₃ e.O (e.y U ^ 2 / e.x U ^ 3) (1 : Qb p) ∧ ∀ a, (∀ g ∈ U, T.af g a = a) → (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U e.O V → a ∈ V) →
      e.O.valuation a ≤ e.O.valuation (e.x U) ∨ e.O.valuation a ^ 3 ≤ e.O.valuation (e.D a) ^ 2 → ∃ α β : Qb p, a = algebraMap _ _ α + algebraMap _ _ β * e.x U := by
  obtain ⟨ad, ⟨-, ds, on⟩, xO, e0, -, val⟩ := ok.2.2 U l
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have h := w3_k ok.1
  have n : 1 < e.O.valuation (e.x U) := not_le.1 (mt (e.O.valuation_le_one_iff _).1 xO)
  rw [Cubic.map_toPoly, eval_map_algebraMap] at on
  have f3 : (e.f U).toPoly.natDegree = 3 := Cubic.natDegree_of_a_ne_zero one_ne_zero
  have dx : e.D (e.x U) = 2 * e.y U := (mul_div_cancel₀ _ two_ne_zero).symm
  have q : e.y U ^ 2 = ∏ j, (e.x U - algebraMap (Qb p) _ (e.u U (e.E j))) := by
    rw [on, Fin.prod_univ_three, e0]
    simp only [El.f, Cubic.toPoly, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, map_zero, map_sub, map_neg]
    ring
  replace ds : (e.f U).discr ≠ 0 := fun o => ds (by
    have := congrArg (algebraMap (Qb p) T.KK) o
    simpa only [Cubic.discr, Cubic.map, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] using this)
  have x0 : e.x U ≠ 0 := fun o => xO (o ▸ zero_mem _)
  refine ⟨fun g m => ⟨action_eq_of_mem_fixed (ad.le (subset_adjoin _ _ (by simp))) g m, action_eq_of_mem_fixed (ad.le (subset_adjoin _ _ (by simp))) g m⟩, dx, q, w3_y h n f3 on, ?_, fun a a1 a2 =>
    w3_lin h n f3 on (fun u u1 u2 => ds ?_) (ad.ge (subset_adjoin _ _ a1)) (fun u w o => ?_) e.D dx⟩
  · have := w3_prod h univ (z := fun j => (e.x U - algebraMap (Qb p) _ (e.u U (e.E j))) / e.x U) (t := fun _ => (1 : Qb p)) fun j _ => w3_lead xO (by
      rw [mul_div_cancel₀ _ x0, map_one, one_mul, sub_sub_cancel_left]; exact neg_mem (h _))
    rwa [prod_div_distrib, ← q, prod_const, prod_const_one] at this
  · have f1 : (e.f U).a = 1 := rfl
    generalize e.f U = f at u1 u2 f1
    obtain ⟨a, b, c, d⟩ := f
    obtain rfl : a = 1 := f1
    simp [Cubic.toPoly] at u1 u2
    obtain rfl : c = -3 * u ^ 2 - 2 * b * u := by linear_combination u2
    obtain rfl : d = 2 * u ^ 3 + b * u ^ 2 := by linear_combination u1
    simp only [Cubic.discr]
    ring
  · obtain ⟨V, v1, v2, rfl, rfl⟩ := P u w ⟨rfl, ds, o⟩
    exact ⟨V, w3_k v1, a2 V v1 v2, val V v1 v2⟩
end
set_option maxHeartbeats 800000 in
theorem w3_of (w2 : W2) : W3 := by
  rintro p _ Y T t t' e ab ok U l d n _ n0 dn rfl
  let U' : OpenSubgroup Y.Q := ⟨U.toSubgroup ⊔ Subgroup.zpowers d, Subgroup.isOpen_mono le_sup_left U.isOpen⟩
  have l' : t.ker ⊓ t'.ker ≤ U' := l.trans le_sup_left
  obtain ⟨p1, p2, p3⟩ := w2 p Y T t t' e ab ok U l
  obtain ⟨fi, dx, q, vy, r1, -⟩ := exists_eq_linear_in_x_of_valuation_le ok U l fun u w => (p1 u w).1
  obtain ⟨-, dx', q', vy', r1', lin⟩ := exists_eq_linear_in_x_of_valuation_le ok U' l' fun u w => ((w2 p Y T t t' e ab ok U' l').1 u w).1
  obtain ⟨-, -, xO, -, -, val⟩ := ok.2.2 U l
  obtain ⟨-, -, xO', -, pE, val'⟩ := ok.2.2 U' l'
  change EllipticElementCondition T (_ - e.x U') ∧ _ = _ • e.y U' ∧ ∀ V, _ → EllipticElementCondition T (_ - e.φ U' V) ∧ (¬ PlaceRelationOverLayer T U' e.O V → _ = _ • (e.x U' - algebraMap _ _ (e.u U' V)))
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have h := w3_k ok.1
  have cm : ∀ a b : Y.Q, (a * b)⁻¹ * (b * a) ∈ U := fun a b => l ⟨show t _ = 1 by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (t b), inv_mul_cancel], show t' _ = 1 by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (t' b), inv_mul_cancel]⟩
  have nU : U.toSubgroup.Normal := ⟨fun u m g => by simpa [mul_assoc] using mul_mem m (cm g⁻¹ u)⟩
  have dn' := (dn n).2 dvd_rfl
  have dU : ∀ i, d ^ i ∈ U' := fun i => Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers d i)
  have nd : ∀ i ∈ Ico 1 n, d ^ i ∉ U.toSubgroup := fun i m o => (mem_Ico.1 m).2.not_ge (Nat.le_of_dvd (mem_Ico.1 m).1 ((dn i).1 o))
  have af : ∀ g g' a, T.af (g * g') a = T.af g (T.af g' a) := fun g g' a => by rw [map_mul]; rfl
  have sx : ∀ a, (∀ g ∈ U, T.af g a = a) → ∀ g ∈ U', T.af g (∑ i ∈ range n, T.af (d ^ i) a) = ∑ i ∈ range n, T.af (d ^ i) a := fun a o g m => by
    simpa only [map_sum, af] using w3_sum nU n0 dn' (T.af · a) (fun g u m => by rw [af, o u m]) g m
  have sp : ∀ z : ℕ → T.KK, ∏ i ∈ range n, z i = z 0 * ∏ i ∈ Ico 1 n, z i := fun z => by rw [range_eq_Ico, prod_eq_prod_Ico_succ_bot (Nat.pos_of_ne_zero n0)]
  have ss : ∀ a, ∑ i ∈ range n, T.af (d ^ i) a = a + ∑ i ∈ Ico 1 n, T.af (d ^ i) a := fun a => by rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero n0), pow_zero, map_one]; rfl
  have nc : ∀ V, ¬ PlaceRelationOverLayer T U' e.O V → ¬ PlaceRelationOverLayer T U e.O V := fun V o ⟨g, m, a⟩ => o ⟨g, Subgroup.mem_sup_left m, a⟩
  have rg : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U' e.O V → ∀ i, T.af (d ^ i) (e.x U) ∈ V ∧ T.af (d ^ i) (e.y U) ∈ V := fun V v o i =>
    (val _ (isPlace_translate_of_isPlace (d ^ i)⁻¹ v) (nc _ fun c => o (conjugate_trans c (w3_cs ⟨_, inv_mem (dU i), rfl⟩)))).imp (fun r => w3_mem (w3_k v) (w3_tr r)) fun r => w3_mem (w3_k v) (w3_tr r)
  have rO : ∀ i ∈ Ico 1 n, hasValueAtPlace₃ e.O (T.af (d ^ i) (e.x U)) (e.u U (mv T (d ^ i) e.O)) ∧ hasValueAtPlace₃ e.O (T.af (d ^ i) (e.y U)) (-e.w U (mv T (d ^ i) e.O)) := fun i m => by
    obtain ⟨a, b, -⟩ := (p3 _).2 (nd i m) _ rfl
    rw [← a, ← b]
    exact (val _ (isPlace_translate_of_isPlace _ ok.1) fun c => nd i m (inv_mem_iff.1 (((p3 _).1 _ ok.1).1.1 c))).imp w3_tr w3_tr
  have ve : ∀ {a b}, a ∉ e.O → b ∈ e.O → e.O.valuation (a + b) = e.O.valuation a := fun a b =>
    e.O.valuation.map_add_eq_of_lt_left (((e.O.valuation_le_one_iff _).2 b).trans_lt (not_le.1 (mt (e.O.valuation_le_one_iff _).1 a)))
  have yn : ∀ {x y}, x ∉ e.O → e.O.valuation y ^ 2 = e.O.valuation x ^ 3 → y ∉ e.O := fun a b c =>
    (b ▸ pow_le_one' ((e.O.valuation_le_one_iff _).2 c) 2).not_gt (one_lt_pow₀ (not_le.1 (mt (e.O.valuation_le_one_iff _).1 a)) three_ne_zero)
  have yO := yn xO vy
  have yO' := yn xO' vy'
  have o1 := sum_mem fun i m => w3_mem h (rO i m).1
  have o2 := sum_mem fun i m => w3_mem h (rO i m).2
  have dd : ∀ g, e.D (T.af g (e.x U)) = 2 * T.af g (e.y U) := fun g => by rw [ok.2.1, dx, map_mul, map_ofNat]
  have ds : e.D (∑ i ∈ range n, T.af (d ^ i) (e.x U)) = 2 * ∑ i ∈ range n, T.af (d ^ i) (e.y U) := by simp only [map_sum, dd, mul_sum]
  obtain ⟨α, β, hX⟩ := lin _ (sx _ fun g m => (fi g m).1) (fun V v o => sum_mem fun i _ => (rg V v o i).1) (.inr (by
    rw [ds, map_mul, show e.O.valuation 2 = 1 by simpa only [map_ofNat] using w3_one h (c := 2) two_ne_zero, one_mul, ss, ss, ve xO o1, ve yO o2, vy]))
  have hY : ∑ i ∈ range n, T.af (d ^ i) (e.y U) = algebraMap _ _ β * e.y U' := mul_left_cancel₀ two_ne_zero (by
    rw [← ds, hX, map_add, ← Algebra.smul_def, e.D.map_algebraMap, e.D.map_smul, dx', Algebra.smul_def]; ring)
  have xx : e.x U - algebraMap _ _ β * e.x U' ∈ e.O := by rw [show _ - _ = _ - _ from sub_eq_sub_iff_add_eq_add.2 ((ss _).symm.trans hX)]; exact sub_mem (h α) o1
  have yy : e.y U - algebraMap _ _ β * e.y U' ∈ e.O := by rw [← hY, ss, sub_add_cancel_left]; exact neg_mem o2
  have z0 : ∀ {a}, a ∉ e.O → a ≠ 0 := fun a o => a (o ▸ zero_mem _)
  obtain rfl : β = 1 := by
    have a := w3_lead (a := e.x U / e.x U') xO' (by rwa [mul_div_cancel₀ _ (z0 xO')])
    have b := w3_lead (a := e.y U / e.y U') yO' (by rwa [mul_div_cancel₀ _ (z0 yO')])
    have b0 : β ≠ 0 := fun o => xO (by simpa [o] using xx)
    have := hasValueAtPlace_unique h (w3_mul h (w3_mul h (w3_mul h r1 a) a) a) (by
      convert w3_mul h (w3_mul h r1' b) b using 1
      have := z0 xO
      have := z0 xO'
      have := z0 yO'
      field_simp)
    exact (mul_eq_left₀ (by simpa using b0)).1 this
  rw [map_one, one_mul] at hX xx yy
  have vx : e.O.valuation (e.x U) = e.O.valuation (e.x U') := by rw [← ve xO' xx, add_sub_cancel]
  have c4 : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U' e.O V → ∏ i ∈ range n, (T.af (d ^ i) (e.x U) - algebraMap _ _ (e.u U V)) =
      (∏ i ∈ Ico 1 n, (e.u U (mv T (d ^ i) e.O) - e.u U V)) • (e.x U' - algebraMap _ _ (e.u U' V)) := fun V v o => by
    have r := w3_prod h (Ico 1 n) fun i m => w3_add (rO i m).1 (w3_c (-e.u U V))
    simp only [map_neg, ← sub_eq_add_neg] at r
    obtain ⟨a, b, hN⟩ := lin (∏ i ∈ range n, (T.af (d ^ i) (e.x U) - algebraMap _ _ (e.u U V))) (fun g m => by
      simpa only [map_prod, map_sub, af, T.lin.1] using w3_inv nU n0 dn' (T.af · (e.x U) - algebraMap _ _ (e.u U V)) (fun g u m => by rw [af, (fi u m).1]) g m)
      (fun W w o => prod_mem fun i _ => sub_mem (rg W w o i).1 (w3_k w _)) (.inl (by
        rw [sp, map_mul, pow_zero, map_one, RingAut.one_apply, sub_eq_add_neg, ve xO (neg_mem (h _)), vx]
        exact mul_le_of_le_one_right' ((e.O.valuation_le_one_iff _).2 (w3_mem h r))))
    have k := (sp _).symm.trans hN
    rw [pow_zero, map_one, RingAut.one_apply] at k
    have k1 := hasValueAtPlace_unique h r (w3_lead (c := b) (x := e.x U - algebraMap _ _ (e.u U V)) (fun m => xO (by simpa using add_mem m (h (e.u U V)))) (by
      rw [k]
      convert sub_mem (h (a + b * e.u U V)) (mul_mem (h b) xx) using 1
      rw [map_add, map_mul]; ring))
    have k2 := hasValueAtPlace_unique (w3_k v) (w3_add (w3_c a) (w3_mul (w3_k v) (w3_c b) (val' V v o).1)) (c' := 0) (by
      rw [← k, hasValueAtPlace₃, map_zero, sub_zero, mul_comm]
      exact w3_lt (prod_mem fun i _ => sub_mem (rg V v o i).1 (w3_k v _)) (val V v (nc V o)).1)
    rw [hN, k1, eq_neg_of_add_eq_zero_left k2, map_neg, map_mul, Algebra.smul_def]
    ring
  refine ⟨⟨α, by rw [hX, add_sub_cancel_right]⟩, ?_, fun V v => ⟨?_, c4 V v⟩⟩
  · obtain ⟨c, hc⟩ : ∃ c : Qb p, ∏ i ∈ range n, T.af (d ^ i) (e.y U) = algebraMap _ _ c * e.y U' := by
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (∏ j, ∏ i ∈ Ico 1 n, (e.u U (mv T (d ^ i) e.O) - e.u U (e.E j))) two_pos
      refine (sq_eq_sq_iff_eq_or_eq_neg.1 (?_ : _ = (algebraMap _ _ c * e.y U') ^ 2)).elim (⟨c, ·⟩) fun o => ⟨-c, by rw [o, map_neg, neg_mul]⟩
      rw [mul_pow, ← map_pow, hc, q', map_prod, ← prod_mul_distrib, ← prod_pow]
      simp only [← map_pow (T.af _), q, map_prod (T.af _), map_sub (T.af _), T.lin.1]
      rw [prod_comm]
      exact prod_congr rfl fun j _ => (c4 _ (pE j).1 (pE j).2).trans (Algebra.smul_def _ _)
    have k := (sp _).symm.trans hc
    rw [pow_zero, map_one, RingAut.one_apply] at k
    have k1 := hasValueAtPlace_unique h (w3_prod h _ fun i m => (rO i m).2) (w3_lead (c := c) yO (by
      rw [k]
      convert neg_mem (mul_mem (h c) yy) using 1
      ring))
    obtain ⟨s, hs⟩ := Y.pro U
    have od : Odd n := (((Fact.out : p.Prime).odd_of_ne_two Y.odd).pow (n := s)).of_dvd_nat ((dn _).1 (hs ▸ U.toSubgroup.pow_index_mem d))
    rw [prod_neg, Nat.card_Ico, (od.tsub_odd odd_one).neg_one_pow, one_mul] at k1
    rw [hc, k1, Algebra.smul_def]
  by_cases o : PlaceRelationOverLayer T U' e.O V
  · rw [show e.φ U' V = 0 from if_pos o, sub_zero]
    obtain ⟨g, m, rfl⟩ := o
    have cl : ∀ g, ∀ u ∈ U.toSubgroup, e.φ U (mv T (g * u) e.O) = e.φ U (mv T g e.O) := fun g u m => by
      have c : PlaceRelationOverLayer T U (mv T g e.O) (mv T (g * u) e.O) := ⟨_, nU.conj_mem u m g, by rw [translate_translate₂, inv_mul_cancel_right]⟩
      by_cases o : PlaceRelationOverLayer T U e.O (mv T g e.O)
      · exact (if_pos (conjugate_trans o c)).trans (if_pos o).symm
      have o' := mt (conjugate_trans · (w3_cs c)) o
      obtain ⟨a, b⟩ := (p2 _ _ (isPlace_translate_of_isPlace _ ok.1) (isPlace_translate_of_isPlace _ ok.1) o o').1 c
      rw [El.φ, El.φ, if_neg o, if_neg o', a, b]
    choose c hc using fun i : ℕ => ((p3 (d ^ i)).1 _ v).2
    refine ⟨∑ i ∈ range n, c i, ?_⟩
    simp only [map_sum, ← hc, sum_add_distrib, sum_sub_distrib]
    rw [← w3_sum nU n0 dn' (fun g => e.φ U (mv T g e.O)) cl g m, sum_congr rfl fun i _ => show e.φ U (mv T (d ^ i) (mv T g e.O)) = e.φ U (mv T (g * d ^ i) e.O) by
      rw [translate_translate₂, ← cl (g * d ^ i) _ (cm g (d ^ i)), mul_inv_cancel_left], sub_add_cancel]
  have k := c4 V v o
  rw [El.φ, El.φ, if_neg o, if_neg (nc V o)]
  have zO : e.x U - algebraMap _ _ (e.u U V) ∉ e.O := fun m => xO (by simpa using add_mem m (h (e.u U V)))
  obtain ⟨z, hz⟩ : ∃ z : ℕ → T.KK, ∀ i, z i = T.af (d ^ i) (e.x U - algebraMap _ _ (e.u U V)) := ⟨_, fun _ => rfl⟩
  have hz' : ∀ i, T.af (d ^ i) (e.x U) - algebraMap _ _ (e.u U V) = z i := fun i => by rw [hz, map_sub, T.lin.1]
  have zz : ∀ i, z i ≠ 0 := fun i => hz i ▸ (_root_.map_ne_zero _).2 (z0 zO)
  simp only [hz', Algebra.smul_def] at k
  have N0 := k ▸ prod_ne_zero_iff.2 fun i (_ : i ∈ range n) => zz i
  have c0 := (_root_.map_ne_zero _).1 (left_ne_zero_of_mul N0)
  have lg := w3_log e.D (range n) zz
  rw [k, e.D.leibniz, e.D.map_algebraMap, map_sub, e.D.map_algebraMap, dx', sum_congr rfl fun i _ => show e.D (z i) / z i = 2 * (T.af (d ^ i) (e.y U) * (z i)⁻¹) by
    rw [← hz', map_sub, e.D.map_algebraMap, dd, sub_zero, mul_div_assoc, div_eq_mul_inv], ← mul_sum, smul_zero, smul_eq_mul] at lg
  have er : ∀ i ∈ range n, (∏ j ∈ range n, z j) * (z i)⁻¹ = ∏ j ∈ (range n).erase i, z j := fun i m => by rw [← prod_erase_mul _ _ m, mul_inv_cancel_right₀ (zz i)]
  have zW : ∀ W, IsPlaceTrivialOnConstants (Qb p) W → ¬ PlaceRelationOverLayer T U' e.O W → ∀ s : Finset ℕ, ∏ j ∈ s, z j ∈ W := fun W w o s => prod_mem fun i _ => hz' i ▸ sub_mem (rg W w o i).1 (w3_k w _)
  have zi : ∑ i ∈ range n, (z i)⁻¹ = ∑ i ∈ range n, T.af (d ^ i) (e.x U - algebraMap _ _ (e.u U V))⁻¹ := by simp only [hz, map_inv₀]
  obtain ⟨a, b, hM⟩ := lin ((∏ j ∈ range n, z j) * ∑ i ∈ range n, (z i)⁻¹) (fun g m => by
      rw [map_mul, zi, sx _ (fun u m => by rw [map_inv₀, map_sub, T.lin.1, (fi u m).1]) g m, k, map_mul, map_sub, T.lin.1, T.lin.1, eq_sub_of_add_eq' hX.symm, map_sub, T.lin.1, sx _ (fun g m => (fi g m).1) g m])
    (fun W w o => by rw [mul_sum]; exact sum_mem fun i m => er i m ▸ zW W w o _) (.inl (by
      rw [k, map_mul, map_mul, w3_one h c0, one_mul, sub_eq_add_neg, ve xO' (neg_mem (h _))]
      refine mul_le_of_le_one_right' ((e.O.valuation_le_one_iff _).2 ?_)
      rw [zi, ss]
      refine add_mem ((e.O.mem_or_inv_mem _).resolve_left zO) (sum_mem fun i m => by_contra fun c => prod_ne_zero_iff.1 c0 i m (sub_eq_zero.2 (hasValueAtPlace_unique h (rO i m).1 ?_)))
      rw [hasValueAtPlace₃, hz', hz]
      exact e.O.mem_nonunits_iff.1 (e.O.mem_nonunits_iff_or.2 (.inr (by rwa [map_inv₀] at c)))))
  generalize ∏ i ∈ Ico 1 n, (e.u U (mv T (d ^ i) e.O) - e.u U V) = c at k c0 lg N0
  have hv := w3_k v
  have k2 := hasValueAtPlace_unique hv (w3_add (w3_mul hv (w3_c c) (val' V v o).2) (w3_mul hv (w3_c (-e.w U V)) (w3_add (w3_c a) (w3_mul hv (w3_c b) (val' V v o).1)))) (c' := 0) (by
    rw [← hM, hasValueAtPlace₃, map_zero, sub_zero, show _ + _ = ∑ i ∈ range n, (T.af (d ^ i) (e.y U) - algebraMap _ _ (e.w U V)) * ((∏ j ∈ range n, z j) * (z i)⁻¹) by
      simp only [mul_left_comm _ (∏ j ∈ range n, z j), sub_mul, ← mul_sum, sum_sub_distrib]
      rw [map_neg, k]
      linear_combination lg / 2]
    refine V.valuation.map_sum_lt one_ne_zero fun i m => ?_
    rw [er i m]
    by_cases i0 : i = 0
    · rw [i0, pow_zero, map_one, mul_comm]
      exact w3_lt (zW V v o _) (val V v (nc V o)).2
    rw [← prod_erase_mul _ _ (mem_erase.2 ⟨Ne.symm i0, mem_range.2 (Nat.pos_of_ne_zero n0)⟩), hz 0, pow_zero, map_one]
    exact w3_lt (sub_mem (rg V v o i).2 (hv _)) (w3_lt (zW V v o _) (val V v (nc V o)).1))
  refine ⟨e.w U V * b / c, mul_left_cancel₀ N0 ?_⟩
  replace k2 := congrArg (algebraMap (Qb p) T.KK) k2
  have c1 := mul_inv_cancel₀ (left_ne_zero_of_mul N0)
  have c2 := mul_inv_cancel₀ (right_ne_zero_of_mul N0)
  rw [k] at hM
  simp only [ph, div_eq_mul_inv, map_mul, map_add, map_inv₀, map_neg, map_zero, ← hz, T.lin.1, add_mul, sum_add_distrib, ← mul_sum] at k2 ⊢
  linear_combination -lg / 2 + algebraMap _ _ (e.w U V) * hM - k2 - algebraMap _ _ c * (e.y U' + algebraMap _ _ (e.w U' V)) * c2 - (e.x U' - algebraMap _ _ (e.u U' V)) * algebraMap _ _ (e.w U V) * algebraMap _ _ b * c1
end ProPGrothendieck.CurveTowers.U
