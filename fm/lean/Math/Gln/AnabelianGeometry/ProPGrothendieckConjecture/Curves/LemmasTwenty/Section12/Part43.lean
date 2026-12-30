import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem nonarchimedean_add_pow_prime_pow_sub_le {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) (k : ℕ) {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) : v ((a + b) ^ p ^ k - a ^ p ^ k - b ^ p ^ k) ≤ v p := by
  let O : Subring F :=
    { carrier := {a | v a ≤ 1}
      mul_mem' := fun x y => (v.map_mul _ _).trans_le (mul_le_one₀ x (v.nonneg _) y)
      one_mem' := v.map_one.le
      add_mem' := fun x y => (na _ _).trans (max_le x y)
      zero_mem' := v.map_zero.trans_le zero_le_one
      neg_mem' := fun x => (v.map_neg _).trans_le x }
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp (⟨a, ha⟩ : O) ⟨b, hb⟩ k
  replace e : (a + b) ^ p ^ k = a ^ p ^ k + b ^ p ^ k + p * a * b * r := by simpa using congrArg Subtype.val e
  rw [show (a + b) ^ p ^ k - a ^ p ^ k - b ^ p ^ k = p * (a * b * r) by rw [e]; ring, v.map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (O.mul_mem (O.mul_mem ha hb) r.2)
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₇ {F : Type} [Field F] (V : ValuationSubring F) {a : F} : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀, zero_lt_iff, V.valuation.ne_zero_iff]
  by_cases o : a = 0 <;> simp [o]
theorem genusOneLevelParameterLemma_of (_ : AllLocalLayersSmooth) (_ : LocalKummerFormExists) (pt : LocalDiscPointsLemma) (_ : LocalSheetsOfOneRadius) (_ : LocalPoleRemovalLemma) (_ : LocalKummerRootsExist) (_ : LocalDiscEquivariance) (_ : ProPGrothendieck.CurveTowers.T.L.C2) (c3 : ProPGrothendieck.CurveTowers.T.L.C3) : GenusOneLevelParameterLemma := by
  rintro p hp Y T v D x ζ O na hc sm dx iv ii hζ ϱ τ T₀ m r1 r2 r3 mL vm ld τ1 S e w rfl ⟨r0, -, vS, hy, -⟩ W ω co k k0
  obtain ⟨⟨u₀, U⟩, c3⟩ := (c3 p Y T v D x ζ O na hc sm dx iv ii hζ ϱ τ T₀ _ r1 r2 r3 mL vm ld τ1 W _ co (by
    rw [map_sub, D.map_algebraMap, sub_zero, div_self (v.ne_zero_iff.1 (vm.trans_ne one_ne_zero)), map_one])).2 k k0
  have v0 := (c3 u₀ U).1
  obtain ⟨-, ⟨n0, k1⟩, u1, -, u2⟩ := U
  replace pt := (pt p Y T v D x ζ O na hc sm dx iv ii hζ W _ co).2.2.1
  obtain ⟨⟨w1, w2, -⟩, ⟨-, ws, -⟩, hA, -, hL, sA, -⟩ := co.dk
  obtain ⟨y₁, ⟨-, k2⟩, y1⟩ := hy k
  have q0 : p ^ k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have rq : ∀ k, ϱ k ^ p ^ k = ϱ 0 := fun k => by
    induction k with
    | zero => simp
    | succ k i => rw [pow_succ', pow_mul, (r3 k).1, i]
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  have z0 : 0 < ‖ϱ 0‖ := norm_pos_iff.2 fun o => by simpa [o, hp.out.ne_zero] using p0.trans_le r2
  have vp : v p < ‖ϱ 0‖ := by
    rw [← map_natCast (algebraMap (Qb p) T.KK), hc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p]
    exact r2.trans_lt (pow_lt_self_of_lt_one₀ z0 r0 (Nat.one_lt_pow two_ne_zero hp.out.one_lt))
  obtain ⟨ω, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ω q0.bot_lt
  rw [← hc, ← rq k] at vp r0 z0 y1
  simp only [IsCircleLevelParameter, IsLocalLevelParameter, Km, Algebra.smul_def (ϱ k), Algebra.smul_def (ϱ k ^ p ^ k), map_pow (algebraMap (Qb p) T.KK)] at vp r0 z0 y1 n0 k1 ws sA ⊢
  have cV : ∀ V, PlaceLiesInLocalDisc p W V → ∀ c : Qb p, algebraMap _ _ c ∈ V := fun V h c => h.1.2 _ (isAlgebraic_algebraMap c)
  obtain ⟨r, hr⟩ : ∃ r, r = algebraMap (Qb p) T.KK (ϱ k) := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = algebraMap (Qb p) T.KK ω := ⟨_, rfl⟩
  rw [← hr] at vp r0 z0 y1 n0 k1 ⊢
  rw [← ho] at ws sA ⊢
  have ad : ∀ {a b : T.KK}, v a < 1 → v b < 1 → v (a + b) < 1 := fun a b => (na _ _).trans_lt (max_lt a b)
  have sb : ∀ {a b : T.KK}, v a < 1 → v b < 1 → v (a - b) < 1 := fun a b => by rw [sub_eq_add_neg]; exact ad a ((v.map_neg _).trans_lt b)
  have ae : ∀ {a b : T.KK}, v a ≤ 1 → v b ≤ 1 → v (a + b) ≤ 1 := fun a b => (na _ _).trans (max_le a b)
  have se : ∀ {a b : T.KK}, v a ≤ 1 → v b ≤ 1 → v (a - b) ≤ 1 := fun a b => by rw [sub_eq_add_neg]; exact ae a ((v.map_neg _).trans_le b)
  have ml : ∀ {a b : T.KK}, v a < 1 → v b ≤ 1 → v (a * b) < 1 := fun a b => (v.map_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) a b)
  have pl : ∀ {a : T.KK}, v (a ^ p ^ k) ≤ 1 → v a ≤ 1 := fun a => (pow_le_one_iff_of_nonneg (v.nonneg _) q0).1 (v.map_pow _ _ ▸ a)
  have vr : v r < 1 := (pow_lt_one_iff_of_nonneg (v.nonneg _) q0).1 (v.map_pow _ _ ▸ r0)
  have rq0 : r ^ p ^ k ≠ 0 := v.pos_iff.1 z0
  have rn : r ≠ 0 := fun z => rq0 (by rw [z, zero_pow q0])
  have dv : ∀ {a b : T.KK}, v (a - r ^ p ^ k * b) < v (r ^ p ^ k) → v (a / r ^ p ^ k - b) < 1 := fun h => by
    rwa [div_sub' rq0, map_div₀, div_lt_one z0]
  have key : ∀ t, v (r * t) ≤ 1 → v (((1 + r * t) ^ p ^ k - 1) / r ^ p ^ k - t ^ p ^ k) < 1 := fun t h => dv (by
    simpa only [one_pow, mul_pow] using (nonarchimedean_add_pow_prime_pow_sub_le na hp.out k v.map_one.le h).trans_lt vp)
  have wl : ∀ {a}, v a < 1 → W.valuation a < 1 := fun {a} h => (valuation_lt_one_iff_eq_zero_or_inv_notMem₇ _).2 (or_iff_not_imp_left.2 fun z i => by
    have := ml h (w1 _ i)
    rw [mul_inv_cancel₀ z, map_one] at this
    exact this.false)
  have wa : ∀ {a b}, v (a - b) < 1 → W.valuation b < 1 → W.valuation a < 1 := fun h i => by simpa using W.valuation.map_add_lt (wl h) i
  have wq : ∀ {a}, v (a ^ p ^ k - (S - o ^ p ^ k)) < 1 → W.valuation a < 1 := fun h => by
    have := wa h ws
    rwa [map_pow, pow_lt_one_iff_of_nonneg zero_le q0] at this
  have fx1 : ∀ d, ∀ a ∈ fx (Qb p) T.af ⊤, T.af d a = a := fun d a h => by
    induction h using adjoin_induction with
    | mem x h => exact h d trivial
    | algebraMap c => exact T.lin.1 d c
    | add x y _ _ a b => rw [map_add, a, b]
    | inv x _ a => rw [map_inv₀, a]
    | mul x y _ _ a b => rw [map_mul, a, b]
  have fr : ∀ d, T.af d r = r := fun d => hr ▸ T.lin.1 d _
  obtain ⟨t, rfl⟩ : ∃ t, y₁ = 1 + r * t := ⟨(y₁ - 1) / r, by field⟩
  obtain ⟨t₀, rfl⟩ : ∃ t, u₀ = t + 1 := ⟨u₀ - 1, by ring⟩
  rw [add_sub_cancel_right] at n0 k1 u2
  have a0 : v t₀ ≤ 1 := by simpa using se v0.le v.map_one.le
  have a1 : v (t ^ p ^ k - S) < 1 := by
    simpa using sb (dv y1) (key t (by simpa using se (pl (a := 1 + r * t) (by simpa using ae (ae (y1.trans r0).le (ml r0 vS.le).le) v.map_one.le)) v.map_one.le))
  have a2 : v t ≤ 1 := pl (by simpa using ae a1.le vS.le)
  have a3 : v o ≤ 1 := pl (by simpa using se vS.le ((hA _).1 sA).2.1)
  have a4 : v ((t - o) ^ p ^ k - (S - o ^ p ^ k)) < 1 := by
    convert sb a1 ((nonarchimedean_add_pow_prime_pow_sub_le na hp.out k (se a2 a3) a3).trans_lt (vp.trans r0)) using 2
    rw [sub_add_cancel]; ring
  have a5 : v (1 + r * t₀)⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 fun h => by simpa using sb h (ml vr a0))
  have a6 : v (((1 + r * t) / (1 + r * t₀) - 1) / r - o - (t - o - t₀)) < 1 := by
    convert ml (ml (ml vr a0) (se a0 a2)) a5 using 2
    field
  obtain ⟨b, bA, a7⟩ := (hL _ (subset_adjoin _ _ fun d _ => by
    have c0 : T.af d (1 + r * t₀) ≠ 0 := (map_ne_zero _).2 n0
    have e1 : T.af d _ = _ := k1 ⟨d, trivial⟩
    have e2 : T.af d _ = _ := k2 ⟨d, trivial⟩
    rw [map_sub, map_div₀, map_sub, map_div₀, map_one, fr, ho, T.lin.1, (div_eq_div_iff c0 n0).2 (by rw [e1, e2, smul_mul_assoc, mul_smul_comm])])).2
    ((W.W.valuation_le_one_iff _).1 (wa a6 (W.valuation.map_sub_lt (wq a4) u2)).le)
  obtain ⟨bL, b1, bV⟩ := (hA b).1 bA
  obtain ⟨g, hg⟩ : ∃ g, g = t₀ + b + r * t₀ * b := ⟨_, rfl⟩
  have eg : 1 + r * g = (1 + r * t₀) * (1 + r * b) := by rw [hg]; ring
  have g1 : v (g - (t - o)) < 1 := by
    convert ad (sb a6 a7) (ml (ml vr a0) b1) using 2
    rw [hg]; ring
  have g2 : v (g ^ p ^ k - (S - o ^ p ^ k)) < 1 := by
    convert ad (ad ((nonarchimedean_add_pow_prime_pow_sub_le na hp.out k (se a2 a3) g1.le).trans_lt (vp.trans r0)) ((v.map_pow _ _).trans_lt (pow_lt_one₀ (v.nonneg _) g1 q0))) a4 using 2
    rw [add_sub_cancel]; ring
  have g3 : ∀ d : (⊤ : Subgroup Y.Q), T.af d (1 + r * g) = ζ k ^ ((τ.comp (⊤ : Subgroup _).subtype) d).toAdd.appr k • (1 + r * g) := fun d => by
    rw [eg, map_mul, k1, map_add, map_mul, map_one, fr, fx1 _ _ bL, smul_mul_assoc]
  have gV : ∀ V, PlaceLiesInLocalDisc p W V → g ∈ V := fun V h => by
    have : t₀ ∈ V := by simpa using sub_mem ((pt _).1 u1 V h) (one_mem V)
    exact hg ▸ add_mem (add_mem this (bV V h)) (mul_mem (mul_mem (hr ▸ cV V h _) this) (bV V h))
  have g4 := key g (ml vr (by simpa using ae g1.le (se a2 a3))).le
  have iV : ∀ V, PlaceLiesInLocalDisc p W V → (r ^ p ^ k)⁻¹ ∈ V := fun V h => by simpa [hr] using cV V h (ϱ k ^ p ^ k)⁻¹
  have yV : ∀ V, PlaceLiesInLocalDisc p W V → 1 + r * g ∈ V := fun V h => add_mem (one_mem V) (mul_mem (hr ▸ cV V h _) (gV V h))
  have g5 := wa g4 (wa g2 ws)
  have fA := (hA _).2 ⟨subset_adjoin _ _ fun d _ => by
    have e1 : T.af d _ = _ := g3 ⟨d, trivial⟩
    rw [map_div₀, map_sub, map_pow, map_pow, map_one, fr, e1, smul_pow, ← pow_mul, mul_comm _ (p ^ k), pow_mul, (hζ k).1.pow_eq_one, one_pow, one_smul],
    w1 _ ((W.W.valuation_le_one_iff _).1 g5.le), fun V h => div_eq_mul_inv _ (r ^ p ^ k) ▸ mul_mem (sub_mem (pow_mem (yV V h) _) (one_mem V)) (iV V h)⟩
  refine ⟨g + 1, ?_⟩
  rw [add_sub_cancel_right]
  refine ⟨⟨k0, ⟨eg ▸ mul_ne_zero n0 fun z => ?_, g3⟩, (pt _).2 fun V h => add_mem (gV V h) (one_mem V), (pt _).2 fun V h => by_contra fun n => ?_, wq g2⟩, g2⟩
  · simpa [eq_neg_of_add_eq_zero_right z] using ml vr b1
  obtain ⟨c, c1, c2⟩ := h.2 _ fA
  obtain ⟨j, hj⟩ := sub_dvd_pow_sub_pow (⟨_, yV V h⟩ : V) ⟨1 + r * (-1), add_mem (one_mem V) (mul_mem (hr ▸ cV V h _) (neg_mem (one_mem V)))⟩ (p ^ k)
  replace hj : (1 + r * g) ^ p ^ k - (1 + r * (-1)) ^ p ^ k = (1 + r * g - (1 + r * (-1))) * j := congrArg Subtype.val hj
  have c4 : V.valuation ((g + 1) * (r * j * (r ^ p ^ k)⁻¹)) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ((valuation_lt_one_iff_eq_zero_or_inv_notMem₇ V).2 (.inr n)) ((V.valuation_le_one_iff _).2 (mul_mem (mul_mem (hr ▸ cV V h _) j.2) (iV V h)))
  have c5 := (valuation_lt_one_iff_eq_zero_or_inv_notMem₇ V).1 (V.valuation.map_sub_lt c1 c4)
  have c6 : ((1 + r * g) ^ p ^ k - 1) / r ^ p ^ k - algebraMap _ _ c - (g + 1) * (r * j * (r ^ p ^ k)⁻¹) = ((1 + r * (-1)) ^ p ^ k - 1) / r ^ p ^ k - algebraMap _ _ c := by
    rw [sub_eq_iff_eq_add.1 hj]; ring
  rw [c6] at c5
  have c7 := sub_eq_zero.1 (c5.resolve_right fun n => n (by simpa [hr] using cV V h (((1 + ϱ k * (-1)) ^ p ^ k - 1) / ϱ k ^ p ^ k - c)⁻¹))
  simpa using sb ((congrArg v c7).trans_lt ((hc c).trans_lt (c2 g5))) (key (-1) (by simpa using vr.le))
end ProPGrothendieck.CurveTowers.T.L
