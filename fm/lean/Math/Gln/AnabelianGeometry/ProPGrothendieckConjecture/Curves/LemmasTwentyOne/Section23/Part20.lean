import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.W
open IntermediateField ProPGrothendieck.CurveTowers.U.V Multiplicative Classical
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
theorem discr_ne_zero_and_equation_of_d_eq_zero {K : Type} [Field K] {f : Cubic K} {x y : K} (h : LiesOnCubicCurve f x y) (d : f.d = 0) : f.c ^ 2 * (f.b ^ 2 - 4 * f.c) ≠ 0 ∧ y ^ 2 = x ^ 3 + f.b * x ^ 2 + f.c * x :=
  ⟨fun o => h.2.1 (by rw [Cubic.discr, h.1, d]; linear_combination o), by simpa [Cubic.toPoly, h.1, d] using h.2.2⟩
theorem exists_algebraMap_eq_of_mem_all_places {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {a : F} (h : ∀ V, IsPlaceTrivialOnConstants k V → a ∈ V) : ∃ c, algebraMap k F c = a := by
  refine minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (isIntegral_trans (A := integralClosure k F) a ?_)))
  have := (iInf_valuationSubring_superset (s := (integralClosure k F).toSubring)).le (Subring.mem_iInf.2 fun V => _root_.by_cases (fun o : V.1 = ⊤ => show a ∈ V.1 from o ▸ trivial) fun o => h V ⟨o, fun x m => V.2 m.isIntegral⟩)
  rwa [Subring.closure_eq] at this
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q}
theorem mem_translate_iff_inv_action_mem {d V a} : a ∈ mv T d V ↔ T.af d⁻¹ a ∈ V := by rw [map_inv]; rfl
theorem translate_mul_comp (d d' V) : mv T (d * d') V = mv T d (mv T d' V) := ValuationSubring.ext _ _ fun a => by rw [mem_translate_iff_inv_action_mem, mem_translate_iff_inv_action_mem, mem_translate_iff_inv_action_mem, mul_inv_rev, map_mul]; rfl
theorem place_translate (d) {V} (h : IsPlaceTrivialOnConstants (Qb p) V) : IsPlaceTrivialOnConstants (Qb p) (mv T d V) := ⟨fun o => h.1 (eq_top_iff.2 fun a _ => by
  have : T.af d a ∈ mv T d V := o ▸ trivial
  exact (T.af d).symm_apply_apply a ▸ this), fun a m => by
  obtain ⟨c, rfl⟩ := exists_algebraMap_eq_of_mem_all_places fun V o => o.2 a m
  rw [mem_translate_iff_inv_action_mem, T.lin.1]
  exact h.2 _ m⟩
theorem w4_key (w2 : W2) {t t'} {e : El T} (ab : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)) (U U' : OpenSubgroup Y.Q) (le : t.ker ⊓ t'.ker ≤ U') (pw : ∀ d, d ^ p ∈ U'.toSubgroup ↔ d ∈ U.toSubgroup)
    (f : Fin p × Fin p → Y.Q) (f1 : ∀ i, f i ∈ U.toSubgroup) (f2 : ∀ i j, (f i)⁻¹ * f j ∈ U'.toSubgroup → i = j) : (∀ i, e.u U (e.E i) = p ^ 2 * e.u U' (e.E i)) ∧
    ∀ d ∉ U.toSubgroup, e.u U (mv T d e.O) = p ^ 2 * e.u U' (mv T (d ^ p) e.O) ∧ e.w U (mv T d e.O) = p ^ 3 * e.w U' (mv T (d ^ p) e.O) := by
  have uu : U'.toSubgroup ≤ U.toSubgroup := fun d m => (pw d).1 (pow_mem m p)
  obtain ⟨z1, z2, z3⟩ := w2 p Y T t t' e ab ok U' le
  have z4 := fun d => (((w2 p Y T t t' e ab ok U (le.trans uu)).2.2 d).1 _ ok.1).1
  obtain ⟨pO, -, ok⟩ := ok
  obtain ⟨l1, o1, n1, s1, e1, v1⟩ := ok U (le.trans uu)
  obtain ⟨l2, o2, n2, s2, e2, v2⟩ := ok U' le
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have hk : ∀ {V : ValuationSubring T.KK}, IsPlaceTrivialOnConstants (Qb p) V → ∀ a, algebraMap (Qb p) T.KK a ∈ V := fun h a => h.2 _ (isAlgebraic_algebraMap a)
  have dx : ∀ U, e.D (e.x U) = 2 * e.y U := fun U => (mul_div_cancel₀ _ two_ne_zero).symm
  replace o1 := (discr_ne_zero_and_equation_of_d_eq_zero o1 (map_zero _)).2
  obtain ⟨ds, o2⟩ := discr_ne_zero_and_equation_of_d_eq_zero o2 (map_zero _)
  have oc := fun V a b => (discr_ne_zero_and_equation_of_d_eq_zero ((z1 _ _).2 ⟨V, a, b, rfl, rfl⟩) rfl).2
  have w0 : ∀ i, e.w U' (e.E i) = 0 := fun i => pow_eq_zero_iff two_ne_zero |>.1 ((oc _ (e2 i).1 (e2 i).2).trans (by fin_cases i <;> simp [El.f, s2] <;> ring))
  change (algebraMap _ T.KK (e.f U').c) ^ 2 * ((algebraMap _ T.KK (e.f U').b) ^ 2 - 4 * algebraMap _ T.KK (e.f U').c) ≠ 0 at ds
  change _ = _ + algebraMap _ T.KK (e.f U').b * _ + algebraMap _ T.KK (e.f U').c * _ at o2
  generalize (e.f U').b = b, (e.f U').c = c at ds o2 oc z3
  obtain ⟨P, hP⟩ := exists_point_pointCoordinateRelation ds o2
  have der : ∀ n : ℕ, n ≠ 0 → ∃ A B, pointCoordinateRelation (n • P) A B ∧ e.D A = 2 * n * B := fun n o => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero o
    obtain ⟨A, B, a, a', -⟩ := derivation_coordinates_nsmul e.D (e.D.map_algebraMap _) (e.D.map_algebraMap _) hP (dx _) (fun o => n2 (by
      have := valuation_y_sq_eq_x_cube (hk pO b) (hk pO c) o2 n2
      rw [o, map_zero, zero_pow two_ne_zero, eq_comm, pow_eq_zero_iff three_ne_zero] at this
      exact mem_of_valuation_le_one_self (this.trans_le zero_le))) n
    exact ⟨A, B, a, by exact_mod_cast a'⟩
  obtain ⟨A, B, hA, dA⟩ := der p hp.1.ne_zero
  have cp : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U' e.O V → ∃ C : (affineCurveOfCoefficients (algebraMap _ T.KK b) (algebraMap _ T.KK c)).Point, pointCoordinateRelation C (algebraMap _ _ (e.u U' V)) (algebraMap _ _ (e.w U' V)) ∧
      ∀ r s, pointCoordinateRelation (p • C) r s → r ∈ V → V.valuation (A - r) < 1 ∧ V.valuation (B - s) < 1 := fun V a n => by
    obtain ⟨C, hC⟩ := exists_point_pointCoordinateRelation (X := algebraMap _ _ (e.u U' V)) (Y := algebraMap _ _ (e.w U' V)) ds (by simpa using congrArg (algebraMap _ T.KK) (oc V a n))
    have un : ∀ z, V.valuation (algebraMap (Qb p) T.KK z) < 1 → algebraMap (Qb p) T.KK z = 0 := fun z o => by_contra fun m => o.ne (valuation_algebraMap_eq_one_of_ne_zero₂ (hk a) fun o => m (by rw [o, map_zero]))
    have u1 := un (2 * e.w U' V)
    have u2 := un (3 * e.u U' V ^ 2 + 2 * b * e.u U' V + c)
    simp only [map_add, map_mul (algebraMap (Qb p) T.KK), map_pow (algebraMap (Qb p) T.KK), map_ofNat] at u1 u2
    refine ⟨C, hC, fun r s h m => ?_⟩
    obtain ⟨_, _, q, l⟩ := add_coordinates_valuation_sub_lt_one (hk a b) (hk a c) (inKernelOfReduction_nsmul (hk a b) (hk a c) (inKernelOfReduction_add_neg (hk a b) hP hC (hk a _) (fun i j => (affineCurveOfCoefficients_nonsingular_iff.1 hC.1).2.elim (· (u2 j)) (· (u1 i))) (v2 V a n).1 (v2 V a n).2) p) h m
    rw [← nsmul_add, neg_add_cancel_right] at q
    obtain ⟨rfl, rfl⟩ := q.inj hA
    exact l
  choose M hM using fun d => exists_pointMap_pointCoordinateRelation b c { (T.af d : T.KK →+* T.KK) with commutes' := T.lin.1 d }
  replace hM : ∀ d {Q X Y}, pointCoordinateRelation Q X Y → pointCoordinateRelation (M d Q) (T.af d X) (T.af d Y) := fun d _ _ _ h => hM d _ _ _ h
  obtain ⟨τ, hτ⟩ : ∃ τ : Y.Q → _, ∀ d, τ d = P - M d P := ⟨_, fun _ => rfl⟩
  have t1 : ∀ d ∈ U'.toSubgroup, τ d = 0 := fun d m => by
    have := hM d hP
    rw [(tower_mem_fixedField_iff T _ _).1 (l2.le (subset_adjoin _ _ (.inl rfl))) d m, (tower_mem_fixedField_iff T _ _).1 (l2.le (subset_adjoin _ _ (.inr rfl))) d m] at this
    rw [hτ, this.ext hP, sub_self]
  have nc : ∀ d ∉ U'.toSubgroup, ¬ PlaceRelationOverLayer T U' e.O (mv T d e.O) := fun d => mt (((z3 d).1 _ pO).1).1
  have t2 : ∀ d ∉ U'.toSubgroup, pointCoordinateRelation (τ d) (algebraMap _ _ (e.u U' (mv T d e.O))) (algebraMap _ _ (e.w U' (mv T d e.O))) := fun d m => by
    obtain ⟨C, hC, -⟩ := cp _ (place_translate d pO) (nc d m)
    obtain ⟨-, -, a1, a2⟩ := (z3 d).2 m _ rfl
    have ne : e.x U' - algebraMap _ _ (e.u U' (mv T d e.O)) ≠ 0 := fun o => n2 (sub_eq_zero.1 o ▸ hk pO _)
    obtain ⟨l, Z, z, s, r, -⟩ := hP.add hC.neg fun o => ne (sub_eq_zero.2 (hP.inj ((add_neg_eq_zero.1 o).symm ▸ hC :)).1)
    rw [El.φ, if_neg (nc d m), ph, ← sub_neg_eq_add, ← eq_div_of_mul_eq ne r] at a1 a2
    obtain rfl : Z = T.af d (e.x U') := by rw [a1, z, map_add]; ring
    rw [neg_add_rev, ← sub_eq_add_neg (-e.y _), ← a2] at s
    rwa [hτ, (hM d hP).ext s, sub_add_cancel_left, neg_neg]
  have t3 : ∀ d d', τ (d * d') = τ d + τ d' := fun d d' => by
    have a : M d (τ d') = τ d' := by
      by_cases m : d' ∈ U'.toSubgroup
      · rw [t1 d' m, map_zero]
      · exact pointCoordinateRelation.ext (by simpa only [T.lin.1] using hM d (t2 d' m)) (t2 d' m)
    rw [← a, hτ, hτ, hτ, map_sub, sub_add_sub_cancel, (hM _ hP).ext (by rw [map_mul]; exact hM d (hM d' hP))]
  have t4 : ∀ d (n : ℕ), τ (d ^ n) = n • τ d := fun d n => by
    induction n with
    | zero => rw [pow_zero, t1 _ (one_mem _), zero_nsmul]
    | succ n i => rw [pow_succ, t3, i, succ_nsmul]
  have t5 : ∀ d, τ d⁻¹ = -τ d := fun d => eq_neg_of_add_eq_zero_left (by rw [← t3, inv_mul_cancel, t1 _ (one_mem _)])
  have tor : ∀ Q, p • Q = 0 → ∃ d ∈ U.toSubgroup, τ d = Q := fun Q => torsion_mem_of_subgroup_card_prime_sq hP (fun n o => let ⟨_, _, a, _⟩ := der n o; a.ne)
    ⟨⟨⟨{Q | ∃ d ∈ U.toSubgroup, τ d = Q}, fun ⟨d, m, a⟩ ⟨d', m', a'⟩ => ⟨_, mul_mem m m', by rw [t3, a, a']⟩⟩, 1, one_mem _, t1 _ (one_mem _)⟩, fun ⟨d, m, a⟩ => ⟨_, inv_mem m, by rw [t5, a]⟩⟩
    (by rintro _ ⟨d, m, rfl⟩; rw [← t4, t1 _ ((pw d).2 m)]) (fun i => ⟨_, _, f1 i, rfl⟩) fun i j o => f2 i j (by_contra fun m => (t2 _ m).ne (by
      rw [t3, t5, show τ (f i) = τ (f j) from congrArg Subtype.val o, neg_add_cancel]))
  have mA : p ^ 2 * A ∈ fx (Qb p) T.af U := mul_mem (pow_mem (_root_.natCast_mem _ p) 2) ((tower_mem_fixedField_iff T _ _).2 fun d m => by
    have := hM d hA
    rw [map_nsmul, ← sub_sub_cancel P (M d P), ← hτ, nsmul_sub, ← t4, t1 _ ((pw d).2 m), sub_zero] at this
    exact (this.inj hA).1)
  have dX : e.D (p ^ 2 * A) = 2 * (p ^ 3 * B) := by
    simp only [sq, Derivation.leibniz, e.D.map_natCast, smul_eq_mul, dA]; ring
  have mp : ∀ (V : ValuationSubring T.KK) (n : ℕ), (p : T.KK) ^ n ∈ V := fun V n => pow_mem (_root_.natCast_mem V p) n
  have loc := sub_mem_of_solutions_with_pole (hk pO) o1 (dx _) n1 (mul_mem (mp _ 2) (hk pO b)) (mul_mem (mp _ 4) (hk pO c)) (by linear_combination (p : T.KK) ^ 6 * hA.eq) dX (fun o => inKernelOfReduction_nsmul (hk pO b) (hk pO c) (fun _ _ a => (hP.inj a).1 ▸ n2) p _ _ hA (by
    have := mul_mem (hk pO (p ^ 2)⁻¹) o
    rwa [map_inv₀, map_pow, map_natCast, inv_mul_cancel_left₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 hp.1.ne_zero))] at this)) (l1.ge mA)
  obtain ⟨c0, h0⟩ := exists_algebraMap_eq_of_mem_all_places (k := Qb p) (a := p ^ 2 * A - e.x U) fun V a => by
    by_cases n : PlaceRelationOverLayer T U e.O V
    · obtain ⟨d, m, rfl⟩ := n
      rwa [mem_translate_iff_inv_action_mem, (tower_mem_fixedField_iff T _ _).1 (sub_mem mA (l1.le (subset_adjoin _ _ (.inl rfl)))) _ (inv_mem m)]
    have n' : ¬ PlaceRelationOverLayer T U' e.O V := fun ⟨d, m, o⟩ => n ⟨d, uu m, o⟩
    obtain ⟨C, hC, h⟩ := cp V a n'
    obtain z | ⟨r, s, q⟩ := eq_zero_or_exists_pointCoordinateRelation (p • C)
    · obtain ⟨d, m, rfl⟩ := tor C z
      have m' := mt (t1 d) hC.ne
      obtain ⟨d', m'', o⟩ := (z2 _ _ (place_translate d pO) a (nc d m') n').2 (((t2 d m').inj hC).imp (fun o => (algebraMap _ T.KK).injective o) fun o => (algebraMap _ T.KK).injective o)
      exact (n ⟨_, mul_mem (uu m'') m, (translate_mul_comp ..).trans o⟩).elim
    obtain ⟨r, rfl⟩ := (coordinates_nsmul_mem_subfield (algebraMap (Qb p) T.KK).fieldRange ⟨_, rfl⟩ ⟨_, rfl⟩ (fun _ _ o => ⟨⟨_, (hC.inj o).1⟩, ⟨_, (hC.inj o).2⟩⟩) p _ _ q).1
    exact sub_mem (mul_mem (mp _ 2) (mem_of_valuation_sub_lt_one₂ (hk a r) (h _ _ q (hk a r)).1)) (mem_of_valuation_sub_lt_one₂ (hk a _) (v1 V a n).1)
  have hy : e.y U = p ^ 3 * B := mul_left_cancel₀ two_ne_zero (by
    have := congrArg e.D h0
    rw [e.D.map_algebraMap, map_sub, dx, dX] at this
    linear_combination this)
  have ev : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U e.O V → ∀ r s, (∀ C : (affineCurveOfCoefficients (algebraMap _ T.KK b) (algebraMap _ T.KK c)).Point, pointCoordinateRelation C (algebraMap _ _ (e.u U' V)) (algebraMap _ _ (e.w U' V)) →
      pointCoordinateRelation (p • C) (algebraMap _ _ r) (algebraMap _ _ s)) → e.u U V = p ^ 2 * r - c0 ∧ e.w U V = p ^ 3 * s := fun V a n r s h => by
    obtain ⟨C, hC, q⟩ := cp V a fun ⟨d, m, o⟩ => n ⟨d, uu m, o⟩
    obtain ⟨q1, q2⟩ := q _ _ (h C hC) (hk a r)
    refine ⟨eq_of_valuation_sub_algebraMap_lt_one₂ (hk a) (v1 V a n).1 ?_, eq_of_valuation_sub_algebraMap_lt_one₂ (hk a) (v1 V a n).2 ?_⟩
    · convert valuation_mul_lt_one_of_mem₉ (mp V 2) q1 using 2
      rw [map_sub, h0, map_mul, map_pow, map_natCast]; ring
    · convert valuation_mul_lt_one_of_mem₉ (mp V 3) q2 using 2
      rw [hy, map_mul, map_pow, map_natCast]; ring
  have eE := fun i => (ev _ (e1 i).1 (e1 i).2 _ _ fun C h => by
    obtain ⟨n, o⟩ := hp.1.odd_of_ne_two Y.odd
    have : C + C = 0 := add_eq_zero_iff_eq_neg.2 (h.ext (by simpa [w0] using h.neg))
    rwa [show p • C = C by rw [show p • C = (2 * n + 1) • C from congrArg (· • C) o, succ_nsmul, mul_nsmul, two_nsmul, this, nsmul_zero, zero_add]]).1
  obtain rfl : c0 = 0 := by simpa [s1, s2] using eE 0
  refine ⟨by simpa using eE, fun d m => ?_⟩
  simpa using ev _ (place_translate d pO) (mt (z4 d).1 m) _ _ fun C h => by
    rw [h.ext (t2 d (mt (@uu d) m)), ← t4]
    exact t2 _ (mt (pw d).1 m)
theorem w4_main (w2 : W2) : W4 := by
  rintro p hp Y T t t' e ab ok a k _ _ rfl rfl
  have mem : ∀ a k d, d ∈ TowerLevelSubgroup t t' a k ↔ (p : ℤ_[p]) ^ a ∣ (t d).toAdd ∧ (p : ℤ_[p]) ^ k ∣ (t' d).toAdd := fun a k d => and_congr Ideal.mem_span_singleton Ideal.mem_span_singleton
  have op : ∀ a : ℕ, IsOpen (Ideal.span {(p : ℤ_[p]) ^ a} : Set ℤ_[p]) := fun a => by
    convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_ne_zero (-a : ℤ) (Nat.cast_ne_zero.2 hp.1.ne_zero : (p : ℝ) ≠ 0))
    ext x
    rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow]; rfl
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  choose f hf using fun i : Fin p × Fin p => ab.2.2.2.1 (ofAdd (p ^ a * (i.1 : ℕ)), ofAdd (p ^ k * (i.2 : ℕ)))
  have f1 : ∀ i, t (f i) = _ := fun i => congrArg Prod.fst (hf i)
  have f2 : ∀ i, t' (f i) = _ := fun i => congrArg Prod.snd (hf i)
  have q : ∀ (a : ℕ) (i j : Fin p), (p : ℤ_[p]) ^ (a + 1) ∣ -(p ^ a * (i : ℕ)) + p ^ a * (j : ℕ) → i = j := fun a i j h => by
    rw [neg_add_eq_sub, ← mul_sub, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero a p0), ← PadicInt.norm_lt_one_iff_dvd, ← Int.cast_natCast j, ← Int.cast_natCast i, ← Int.cast_sub, PadicInt.norm_int_lt_one_iff_dvd] at h
    exact Fin.ext ((Nat.modEq_iff_dvd.2 h).eq_of_lt_of_lt i.2 j.2)
  refine w4_key w2 ab ok ⟨TowerLevelSubgroup t t' a k, ((op a).preimage ab.2.1).inter ((op k).preimage ab.2.2.1)⟩ ⟨TowerLevelSubgroup t t' (a + 1) (k + 1), ((op _).preimage ab.2.1).inter ((op _).preimage ab.2.2.1)⟩
    (fun d m => (mem _ _ d).2 (by rw [show t d = 1 from m.1, show t' d = 1 from m.2]; simp)) (fun d => ?_) f (fun i => (mem ..).2 (by rw [f1, f2]; simp)) fun i j h => ?_
  · simp only [mem, map_pow, toAdd_pow, nsmul_eq_mul, pow_succ', mul_dvd_mul_iff_left p0]
  replace h := (mem ..).1 h
  simp only [map_mul, map_inv, f1, f2, toAdd_mul, toAdd_inv, toAdd_ofAdd] at h
  exact Prod.ext (q _ _ _ h.1) (q _ _ _ h.2)
end ProPGrothendieck.CurveTowers.U.W
namespace ProPGrothendieck.CurveTowers.U
theorem w4_of (w2 : W.W2) : W.W4 := W.w4_main w2
end ProPGrothendieck.CurveTowers.U
