import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part43

noncomputable section
namespace ProPGrothendieck.CurveTowers.V.L
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2
open Filter IntermediateField ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial Topology
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition co_m norm_pow_sub_le_inv_and_valuation_pow co_M co_ap dvd_appr_one_of_dvd characterValueIs exists_teichmuller_norm_sub_pow_lt_one)
open AbsoluteGrothendieck.L0 (Qb)
theorem hyperellipticLevelParameterLemma_of (pt : LocalDiscPointsLemma) (c3 : C3) : HyperellipticLevelParameterLemma := by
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
    have c0 : T.af d (1 + r * t₀) ≠ 0 := (_root_.map_ne_zero _).2 n0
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
    rw [map_div₀, map_sub, map_pow, map_pow, map_one, fr, e1, _root_.smul_pow, ← pow_mul, mul_comm _ (p ^ k), pow_mul, (hζ k).1.pow_eq_one, one_pow, one_smul],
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
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_sub_lt_one_of_norm_ne {a b ω ω' : Qb p} (o : ‖ω‖ = 1) (o' : ‖ω'‖ = 1) (a0 : a ≠ 0) (e : ‖b‖ = ‖a‖) (h : ∀ r : Fin 2, ‖a * ω ^ (1 - r : ℕ) - b * ω' ^ (1 - r : ℕ)‖ ≠ ‖a‖) : ‖ω - ω'‖ < 1 := by
  have k := fun r : Fin 2 => lt_of_le_of_ne (r2_sub (by simp [o]) (by simp [o', e])) (h r)
  have := norm_sub_lt_of_lt_of_lt₂ (k 0) ((r2_mul le_rfl o'.le).trans_lt (k 1))
  rw [show _ - _ = a * (ω - ω') by simp only [Fin.val_zero, Fin.val_one]; ring, norm_mul] at this
  exact (mul_lt_iff_lt_one_right (norm_pos_iff.2 a0)).1 this
theorem ve_pow_div_mul {x y z : Qb p} {m₀ r₀ e j h b J N L A I : ℕ} (l : j < h) (l' : h < b) (e0 : e ≠ 0) (n : N + L * p ^ (h - j) = m₀ * J) (a : A = m₀ * I + r₀) (hy : HasValuationEq y (L / e))
    (hx : HasValuationEq (x ^ p ^ 0) ((p ^ 0 * m₀ : ℕ) / (e * p ^ (b - j) : ℕ))) (hz : HasValuationEq (z ^ p ^ 0) ((p ^ 0 * r₀ : ℕ) / (e * p ^ (b - j) : ℕ))) :
    HasValuationEq (x ^ (J * p ^ (b - h) + I) / y * z) ((N * p ^ (b - h) + A : ℕ) / (e * p ^ (b - j) : ℕ)) := by
  rw [pow_zero, pow_one, one_mul] at hx hz
  convert valuation_eq_mul_add (ve_div_of_ve (ve_pow_of_ve hx _) hy) hz using 1
  have := hp.out.ne_zero
  push_cast
  rw [show b - j = h - j + (b - h) by omega, pow_add, show (N : ℝ) = m₀ * J - L * p ^ (h - j) by rw [eq_sub_iff_add_eq]; exact_mod_cast n, show (A : ℝ) = m₀ * I + r₀ by exact_mod_cast a]
  field_simp
  ring
variable {K₁ K : IntermediateField ℚ_[p] (Qb p)} {E b m d i k M A e r : ℕ} {ϖ β a ω : Qb p} {S Ψ B Ψ₁ B₁ : (Qb p)[X]} {R R₁ : Set (Qb p)} {γ : ℝ} {Z : Subgroup (Qb p ≃ₐ[K] Qb p)}
theorem aq_of_norm_coeff_sub_ty_lt_one (ba : Ba K E ϖ) {t s : ℕ → Qb p} {t₀ c : Qb p} {κ : ℕ} {l : ℝ} (o : PadicElementCondition ω) (o0 : ω ≠ 0) (h0 : PadicElementCondition t₀) (c1 : ‖c‖ = 1) (h1 : ‖c - t₀ ^ p ^ r‖ < 1)
    (h : ∀ m, B.coeff m ∈ K ∧ PadicElementCondition (t m) ∧ ValuationAtLeast₂ (ϖ ^ M * B.coeff m - t m) (1 / E) ∧ (m * l ≤ 1 → ‖t m ^ p ^ r - c * s m‖ < 1)) (g : ∀ m : ℕ, ‖(m + 1) * s (m + 1) - PowerCoeff (ω ^ p ^ r) κ m‖ < 1) :
    DerivativeHasPowerLead K ϖ ω t₀ B M κ l (1 / E) := fun m => by
  have E0 : (0 : ℝ) < 1 / E := by have := Nat.pos_of_ne_zero ba.2.1; positivity
  refine ⟨(h m).1, by simpa using r2_add ((h m).2.2.1.trans (c2_r1.2 E0).le) (c2_t1 (h m).2.1), fun u => vg_inv_of_ba_of_norm_lt_one ba ?_ ?_⟩
  · rw [coeff_derivative, powerCoeff_eq_choose_mul_pow]
    exact sub_mem (mul_mem (pow_mem ba.2.2.2.1 _) (mul_mem (h _).1 (add_mem (_root_.natCast_mem _ _) (one_mem _)))) (mul_mem (ba.2.2.1 _ h0) (mul_mem (_root_.intCast_mem _ _) (pow_mem (ba.2.2.1 _ o) _)))
  obtain ⟨-, a1, a2, a3⟩ := h (m + 1)
  have g := g m
  rw [powerCoeff_eq_choose_mul_pow] at g ⊢
  generalize (κ.choose m : ℤ) = z at g ⊢
  have n1 := fun z : ℤ => IsUltrametricDist.norm_intCast_le_one (Qb p) z
  have n2 : ‖ω ^ (κ - m)‖ ≤ 1 := by simp [norm_eq_one_of_ne_zero_of_teichmuller o o0]
  have n3 : ∀ {a : Qb p}, ‖a‖ ≤ 1 → ‖a ^ p ^ r‖ ≤ 1 := fun h => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
  rw [pow_right_comm] at g
  generalize ω ^ (κ - m) = y at g n2 ⊢
  have f := norm_sub_lt_one_of_pow_prime_pow_sub r (r2_mul (n1 (m + 1)) (c2_t1 a1)) (r2_mul (c2_t1 h0) (r2_mul (n1 z) n2)) ((norm_sub_lt_of_lt_of_lt₂ (norm_add_lt_of_lt_of_lt (norm_add_lt_of_lt_of_lt (norm_add_lt_of_lt_of_lt (norm_mul_lt_one_of_le_one_of_lt_one (n3 (c2_t1 a1)) (norm_intCast_pow_prime_pow_sub_lt_one (m + 1) r))
    (norm_mul_lt_one_of_le_one_of_lt_one (n1 (m + 1)) (a3 (by simpa using u)))) (norm_mul_lt_one_of_le_one_of_lt_one c1.le g)) (norm_mul_lt_one_of_le_one_of_lt_one (r2_mul (n1 z) (n3 n2)) h1)) (norm_mul_lt_one_of_le_one_of_lt_one (r2_mul (n3 (c2_t1 h0)) (n3 n2)) (norm_intCast_pow_prime_pow_sub_lt_one z r))).trans_eq' (congrArg _ (by
      simp only [mul_pow]; push_cast; ring)))
  exact (norm_add_lt_of_lt_of_lt (norm_mul_lt_one_of_le_one_of_lt_one (n1 (m + 1)) (a2.trans_lt (c2_r1.2 E0))) f).trans_eq' (congrArg _ (by rw [coeff_derivative]; push_cast; ring))
theorem mq_norm_coeff_zero_and_one_eq_one (_ : p ≠ 2) {l : ℝ} (mq : HasLinearLead K ϖ β ω Ψ A i l γ) (l1 : l ≤ 1) (γ0 : 0 < γ) : ‖Ψ.coeff 0‖ = 1 ∧ ‖Ψ.coeff 1‖ = 1 := by
  obtain ⟨a1, a2, ⟨c, c0, c1, h⟩, -⟩ := mq
  have k : ∀ m : ℕ, m * l ≤ 1 → ‖PowerCoeff ω 1 m‖ = 1 → ‖Ψ.coeff m‖ = 1 := fun m u v => by
    have e : ‖c * PowerCoeff ω 1 m‖ = 1 := by rw [norm_mul, v, norm_eq_one_of_ne_zero_of_teichmuller c1 c0, one_mul]
    rw [← e, ← r1_add (((h m u).trans_lt (c2_r1.2 γ0)).trans_eq e.symm), add_sub_cancel]
  exact ⟨k 0 (by simp) (by simp [powerCoeff_eq_choose_mul_pow, norm_eq_one_of_ne_zero_of_teichmuller a1 a2]), k 1 (by simpa) (by simp [powerCoeff_eq_choose_mul_pow])⟩
end
theorem hyperellipticCoreLemma_of : LocalDiscEquivariance → C3 → TwoTowerAuxiliaryStatement → C2 → LocalDiscAuxiliaryStatement → HyperellipticLevelParameterLemma → D5 → D6 → C7 → D8 → CharacterReadAtRoot₂ → LocalSheetsToOrbit → HyperellipticCoreLemma := by
  rintro eq c3 cl c2 ss uq c5 c6 c7 c8 ch eg p hp Y T v D x ζ O₀ hv hc sm dx hd hi hζ ϱ τ T₀ _ ϱ1 ϱ2 ϱ3 mf m1 ld hT S e w rfl ci N B W₀ c₀ H E n₀ A₀ C₀ 𝓖 hz cz hW mg E0 wg gc hn
  classical
  have r1 := r1_holds
  have r2 := r2_of r1
  have x1 := C.x1_of r1 r2
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have n0 : n₀ ≠ 0 := fun h => hz.1 (h ▸ dvd_zero _)
  have cτ : Continuous τ := ld.1.comp (continuous_id.subtype_mk fun _ => trivial)
  obtain ⟨J, hJ, J1⟩ : ∃ J : Finset (Qb p), J.card = n₀ ∧ ∀ ω, ω ∈ J ↔ ω ^ n₀ = 1 := by
    have : NeZero n₀ := ⟨n0⟩
    obtain ⟨o, ho⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n₀
    exact ⟨_, ho.card_nthRootsFinset, fun ω => mem_nthRootsFinset (by omega) _⟩
  replace hJ : Nat.card J = n₀ := by simpa using hJ
  have J2 := fun ω : J => (J1 _).1 ω.2
  let w₉ : J := ⟨1, (J1 _).2 (one_pow _)⟩
  have : Nonempty J := ⟨w₉⟩
  let W : J → _ := fun ω => W₀ ω
  let s : J → T.KK := fun ω => S - algebraMap _ _ ω.1
  have co : ∀ ω, CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D (W ω) (s ω) := fun ω => (hW _ (J2 ω)).2.1
  have wv : ∀ ω, (W ω).valuation (D S / D (s ω)) = 1 := fun ω => by
    rw [map_sub, D.map_algebraMap, sub_zero, div_self (fun z => by simp [z] at m1), map_one]
  have au : ∀ {R}, ForAllCyclicTowers R → R p Y T v D ζ ϱ τ T₀ (D S) := fun h => h p Y T v D x ζ O₀ hv hc sm dx hd hi hζ ϱ τ T₀ _ ϱ1 ϱ2 ϱ3 mf m1 ld hT
  replace c3 := fun ω => au c3 _ _ (co ω) (wv ω)
  replace ss := fun ω => au ss _ _ (co ω) (wv ω)
  replace c6 := fun ω => au c6 _ _ (co ω) (wv ω) N
  replace c7 := fun ω => au c7 _ _ (co ω) (wv ω)
  replace ch := fun ω => au ch _ _ (co ω) (wv ω) N
  replace uq := fun ω : J => au uq S e w rfl ci _ ω.1 (co ω)
  replace c5 := fun ω : J => au c5 S e w rfl ci (W ω) ω.1 c₀ (s ω) H E n₀ A₀ C₀
  replace c8 := au c8 S e w rfl ci 2
  replace eg := au eg N H
  have ϱ4 : ∀ k, ϱ k ^ p ^ k = ϱ 0 := fun k => by
    induction k with
    | zero => simp
    | succ k i => rw [pow_succ', pow_mul, (ϱ3 k).1, i]
  have ϱ5 : ‖(p : Qb p)‖ ≤ ‖ϱ 0‖ := by rw [norm_prime_eq_rpow_neg_one₂, Real.rpow_neg_one]; exact ϱ2.trans (pow_le_of_le_one (norm_nonneg _) ϱ1 (pow_ne_zero _ hp.out.ne_zero))
  have pz : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have ϱ0 : ∀ k, ϱ k ≠ 0 := fun k z => pz (norm_le_zero_iff.1 (by rwa [← ϱ4 k, z, zero_pow (pow_ne_zero _ hp.out.ne_zero), norm_zero] at ϱ5))
  have c0 : c₀ ≠ 0 := fun z => hz.2.2.1.not_gt (by simp [z, hp.out.pos])
  have aE : LocalSubgroupMapCondition H.toSubgroup E := by
    obtain ⟨_, _, ⟨l, a, b, -⟩, -⟩ := hz.2.2.2
    exact ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp b).congr a), fun x m y n => by rw [← a ⟨x, m⟩, ← a ⟨y, n⟩, ← toAdd_mul, ← map_mul]; exact (a (⟨x, m⟩ * ⟨y, n⟩)).symm⟩
  have aw : ∀ k (Q : ℤ[X]), LocalSubgroupMapCondition (CyclicTowerLevel₂ τ k) (aeval (cj T₀) Q (w k)) := fun k => aeval_cj_mem_of_pow_mem _ (cj_pow_mem_additiveMapsOnSubgroup T₀ (ci.2.2.2.2.2.2 k).1)
  obtain ⟨F, F1, F2, F3⟩ : ∃ F : Fin 2 → Y.Q → ℤ_[p], (∀ r, F r = ((cj T₀ - 1) ^ r.1) (w 2)) ∧ (∀ r, LocalSubgroupMapCondition (CyclicTowerLevel₂ τ 2) (F r)) ∧ ∀ r, F r ∈ 𝓖 2 :=
    ⟨fun r => aeval (cj T₀) ((X - 1 : ℤ[X]) ^ r.1) (w 2), fun r => by simp, fun r => aw 2 _, fun r => aeval_cj_mem_of_pow_mem _ (wg 2) _⟩
  obtain ⟨A₂, hA⟩ : ∃ A, ∀ q : Y.Q, q ^ p ^ A ∈ H := by
    obtain ⟨P, hP⟩ := exists_openNormalSubgroup_of_eventually (R := (· ∈ H)) H.mem_nhds_one
    exact (exists_pow_prime_pow_mem_open_normal P.toSubgroup P.isOpen).imp fun _ h q => hP _ (h q)
  obtain ⟨V, V1, V2⟩ := exists_cocycle_not_dvd_conj_sub mg H gc cτ
  obtain ⟨P, hP⟩ := exists_openNormalSubgroup_of_eventually (R := fun d => d ∈ H ∧ d ∈ V ∧ ∀ ι, (p : ℤ_[p]) ^ (A₂ + 2) ∣ F ι d)
    (Eventually.and H.mem_nhds_one (Eventually.and V1 (eventually_all.2 fun ι => eventually_prime_pow_dvd_of_localSubgroupMap (isOpen_levelSubgroup₅ cτ 2) (F2 ι) _)))
  have ik : ∀ b d, d ∈ CurveTowers.T.L.LocalLevelSet T v τ b ↔ d ∈ CyclicTowerLevel₂ τ b := fun b d => and_iff_right (hi d)
  obtain ⟨k, k2, hk⟩ := exists_level_approx_mem_ker_inf_ker (t := 1) continuous_const cτ rfl hT P
  replace hk : ∀ d ∈ CyclicTowerLevel₂ τ k, ∃ d', τ d' = 1 ∧ d⁻¹ * d' ∈ P := fun d h => (hk d ⟨rfl, h⟩).imp fun _ h => h.2
  obtain ⟨n, n1, n2⟩ := ((eventually_all.2 fun ω => ss ω P).and (eventually_gt_atTop (p ^ (k + 1)))).exists
  obtain ⟨j, j1, j2⟩ : ∃ j, k + 3 ≤ j ∧ (n + 3) * p ^ 2 < p ^ j := ⟨k + 3 + (n + 3) * p ^ 2, by omega, lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.out.one_lt)⟩
  choose u hu using fun ω => uq ω j (by omega)
  choose ω' o1 o2 using fun ω => exists_rootOfUnity_pow_prime_pow_eq hz.1 (J2 ω) j
  choose c₈ c81 c82 using fun r : Fin 2 => c8 j r le_rfl (by omega) (by omega)
  have : Finite (Y.Q ⧸ P.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ P.isOpen
  let I := {f : Y.Q ⧸ P.toSubgroup → ZMod p // (∀ a ∈ CyclicTowerLevel₂ τ k, (a ∈ P.toSubgroup → f a = 0) ∧ ∀ b ∈ CyclicTowerLevel₂ τ k, f (a * b : Y.Q) = f a + f b) ∧ ∃ a, τ a = 1 ∧ f a ≠ 0}
  let ε : I ⊕ Fin 2 → Y.Q → ℕ := Sum.elim (fun f d => (f.1 d).val) fun ι d => (F ι d).appr 1
  have εP : ∀ ι, ∀ d ∈ CurveTowers.T.L.LocalLevelSet T v τ k, d ∈ P → p ∣ ε ι d := by
    rintro (f | ι) d a b
    · simp [ε, (f.2.1 d a.2).1 b]
    · exact dvd_appr_one_of_dvd ((dvd_pow_self _ (by omega)).trans ((hP d b).2.2 ι))
  have AS : ∀ ω ι, ∃ y g a c n', IsLocalArtinSchreierCovering T v ζ τ (W ω) j (u ω) (ε ι) y g a c ∧ ‖c‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j) ∧ ¬ p ∣ n' ∧ ‖a n' / c‖ = 1 ∧
      ∀ r, ι = .inr r → c = c₈ r ∧ ∀ i : ℕ, ‖(i + 1) * (a (i + 1) / c) - PowerCoeff (ω' ω) (1 - r) i‖ < 1 := by
    rintro ω (f | r)
    · obtain ⟨a, a2, a3⟩ := f.2.2
      obtain ⟨y, g, a, n', b1, b2, b3⟩ := c7 ω P k j (u ω) (ε (.inl f)) j1 (hu ω).1 (fun a x => ⟨εP _ a x, fun b y => (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
        simpa [ε] using (f.2.1 a x.2).2 b y.2)⟩) ⟨a, hi _, a2, fun h => a3 (by simpa [ε] using (ZMod.natCast_eq_zero_iff _ _).2 h)⟩
      exact ⟨y, g, a, _, n', b1, b3, b2, by rw [div_self (norm_pos_iff.1 (one_pos.trans b1.2.2.1)), norm_one], by simp⟩
    · obtain ⟨y, g, a, b1, b2⟩ := c82 r (W ω) (ω' ω) (s ω) (u ω) (by rw [o2]) (r2_n1 n0 (o1 ω)) (co ω) (hu ω)
      have b3 : ‖PowerCoeff (ω' ω) (1 - r) 0‖ = 1 := by simp [powerCoeff_eq_choose_mul_pow, r2_n1 n0 (o1 ω)]
      refine ⟨y, g, a, c₈ r, 1, by simpa only [ε, Sum.elim_inr, F1] using b1, (c81 r).trans (Real.rpow_le_rpow_of_exponent_le p1.le (by gcongr; exact p1.le)), by simpa using hp.out.ne_one,
        (c2_eq (by simpa [b3] using b2 0)).trans b3, ?_⟩
      rintro _ ⟨⟩
      exact ⟨rfl, fun i => by rw [← mul_div_assoc]; exact b2 i⟩
  choose y g a c n' s1 s2 s3 s4 s5 using AS
  choose K₅ k1 δ δ0 k3 using fun ω => c5 ω j (u ω) rfl (co ω) (J2 ω) hz (hu ω)
  have := fun ω ι => (s1 ω ι).2.2.2.2.2.1
  have : ∀ c : Qb p, FiniteDimensional ℚ_[p] ℚ_[p]⟮c⟯ := fun c => adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  obtain ⟨K₁, k4, e₁, c4⟩ := cz ((Set.finite_range u).union (Set.finite_range (Function.uncurry y))).toFinset
    ((ℚ_[p]⟮ζ j - 1⟯ ⊔ (ℚ_[p]⟮ϱ j⟯ ⊔ ℚ_[p]⟮p * c₀ / ϱ 0⟯)) ⊔ ⨆ ω, K₅ ω ⊔ ⨆ ι, adjoin ℚ_[p] (Set.range (g ω ι) ∪ Set.range (a ω ι)) ⊔ ℚ_[p]⟮c ω ι⟯) inferInstance
  simp only [ge_iff_le, sup_le_iff, iSup_le_iff, adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at k4
  obtain ⟨⟨k5, k6, k7⟩, k4⟩ := k4
  obtain ⟨_, _, _, _, ro, -⟩ := c4 0
  have e0 : e₁ ≠ 0 := fun h => ro.2.1.2.1 (by simp [h])
  obtain ⟨m₀, m2, m3⟩ : ∃ m₀ : ℕ, m₀ * (p ^ (j - 1) * (p - 1)) = e₁ ∧ HasValuationEq (ζ j - 1) (m₀ / e₁) := by
    obtain ⟨z, hz⟩ := (ro.2.2.2 _ k5).1 ((hζ j).1.sub_one_ne_zero (Nat.one_lt_pow (by omega) hp.out.one_lt))
    exact co_m (by omega) (hζ j).1 e0 hz
  have m0 : m₀ ≠ 0 := by rintro rfl; simp at m2; omega
  obtain ⟨r₀, m4⟩ := exists_nat_ve_div_of_ro ro k6 (ϱ0 j) ((pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero j hp.out.ne_zero)).1 (by rwa [← norm_pow, ϱ4]))
  obtain ⟨L, m5⟩ := exists_nat_ve_div_of_ro ro k7 (div_ne_zero (mul_ne_zero pz c0) (ϱ0 0)) (by rw [norm_div]; exact div_le_one_of_le₀ (r2_mul ϱ5 hz.2.1) (norm_nonneg _))
  have hM : ∀ ω ι, ∃ M : ℕ, M ≠ 0 ∧ M ≤ e₁ ∧ HasValuationEq (c ω ι) (-(M / e₁)) ∧ M * p ^ j < n * e₁ := fun ω ι => by
    obtain ⟨o, M, a1, a2, a3, a4, -⟩ := co_M ro ((k4 ω).2 ι).2 (s1 ω ι).2.2.1 (s2 ω ι) (by omega) n2
    exact ⟨_, mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) fun h : M = 0 => a1 (h ▸ dvd_zero _), a2, a3, a4⟩
  clear ro
  choose M M0 M1 M2 M3 using hM
  choose A' hA' using fun ω ι => cl p (fun m => a ω ι m / c ω ι) (ω' ω) (M ω ι) (n' ω ι) (fun m => by
    rw [norm_div]; exact div_le_one_of_le₀ ((s1 ω ι).2.2.2.1 m).1 (norm_nonneg _)) (s4 ω ι) (s3 ω ι) (M0 ω ι)
  obtain ⟨A₁, A1⟩ := Finite.exists_le (Function.uncurry A')
  obtain ⟨i₀, i0⟩ : ∃ i, n + 7 + A₁ + 2 * r₀ < p ^ i := ⟨_, Nat.lt_pow_self hp.out.one_lt⟩
  obtain ⟨A, A2, A3⟩ : ∃ A, A = m₀ * ((p - 1) * 1 * p ^ i₀) + r₀ ∧ A₁ < A := by
    have : p ^ i₀ ≤ m₀ * ((p - 1) * 1 * p ^ i₀) := (Nat.le_mul_of_pos_left _ (by have := hp.out.one_lt; omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact ⟨_, rfl, by omega⟩
  obtain ⟨i, i1, i2⟩ := ((eventually_all.2 fun ω => eventually_all.2 fun ι => hA' ω ι A ((A1 (ω, ι)).trans_lt A3).ne' (by omega)).and (eventually_ge_atTop (2 * e₁ + 2 * A))).exists
  replace i2 := i2.trans_lt (Nat.lt_pow_self hp.out.one_lt)
  clear hA'
  choose k' cl using i1
  obtain ⟨X₁, X1⟩ := Finite.exists_le (Function.uncurry k')
  obtain ⟨ω₀, δ1⟩ := Finite.exists_min δ
  obtain ⟨h, J₀, N₀, h1, h2, h3, h4, h5, h6⟩ := exists_parameters_forall_bq (p := p) (A := A) j L A₀ C₀ (X₁ + 8 * p ^ i + 1) i m0 e0 (δ0 ω₀)
  obtain ⟨Q, hQ⟩ := exists_eq_mul_left_of_dvd ((sub_one_dvd_pow_sub_one (X : ℤ[X]) (p ^ i₀)).pow (show (p - 1) * 1 ≠ 0 by have := hp.out.one_lt; omega))
  obtain ⟨b, ⟨⟨b1, b2⟩, b3⟩, b4, b5⟩ := ((h6.and V2).and ((eventually_all.2 n1).and (eventually_all.2 fun ω => k3 ω K₁ (k4 ω).1 i₀ 1 h J₀ n _ Q one_ne_zero (by omega) j2 h2 (by omega) hQ.symm
    (by rw [← div_div_eq_mul_div]; exact ve_sub_one_pow_div (by omega) h1 (hζ h).1 m2 e0 h4 m5) (by positivity) (h5.trans (δ1 ω))))).exists
  clear k3 h6
  obtain ⟨q, hq⟩ : ∃ q, q = b + A₀ - C₀ := ⟨_, rfl⟩
  have d0 := Nat.div_mul_cancel (Nat.gcd_dvd_right (N₀ * p ^ (b - h) + A) (p ^ q - 1))
  obtain ⟨d2, d3, d4, d5, d6, d7⟩ := b2 _ _ _ q (by omega) rfl rfl d0
  obtain ⟨K, ϖ, Z, ρ, ro, zp, hZ⟩ := c4 (b - j)
  simp only [Set.Finite.mem_toFinset, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Prod.forall, Function.uncurry_apply_pair] at hZ
  obtain ⟨z1, z2, ⟨z3, z4⟩, z5, z6⟩ := hZ
  replace z5 := fun σ (ω : J) => z5 σ (W ω) ⟨_, J2 ω, rfl⟩
  obtain ⟨β₁, β1, β2⟩ := (ro.2.2.2 _ k5).2
  obtain ⟨ϱ₁, β3, β4⟩ := (ro.2.2.2 _ k6).2
  have β5 := ve_pow_div_mul h1 (by omega) e0 h4 A2 m5 (norm_pow_sub_le_inv_and_valuation_pow 0 m3 β2).2 (norm_pow_sub_le_inv_and_valuation_pow 0 m4 β4).2
  have β6 := mul_mem (div_mem (pow_mem β1 (J₀ * p ^ (b - h) + (p - 1) * 1 * p ^ i₀)) (ro.1 k7)) β3
  rw [div_div_eq_mul_div] at β5 β6
  have ba := ro.2.1
  have β7 := exists_vg_div_pow_mul_sub_one_of_ba (k := N₀ * p ^ (b - h - i)) (i := i) (A := A) ba β6 (by rwa [mul_assoc N₀, ← pow_add, Nat.sub_add_cancel (by omega)])
  choose ω₁ o3 o4 using fun ω => exists_rootOfUnity_pow_prime_pow_eq hz.1 (o1 ω) (b - j)
  have o5 := fun ω => padicElementCondition_of_pow_eq_one hz.1 (o3 ω)
  have o6 := fun ω => r2_n1 n0 (o3 ω)
  have o7 : ∀ ω, ω₁ ω ≠ 0 := fun ω z => by simpa [z] using o6 ω
  have jb : j ≤ b := by omega
  have o8 : ∀ ω, ω₁ ω ^ p ^ b = ω := fun ω => by rw [← Nat.sub_add_cancel jb, pow_add, pow_mul, o4, o2]
  have G1 := add_mem (mg b.zero_le E0) (nsmul_mem (aeval_cj_mem_of_pow_mem _ (wg b) ((X ^ p ^ (b - h) - 1) ^ J₀ * Q)) (p ^ (b - 1)))
  obtain ⟨l, lc, l1⟩ := exists_continuous_hom_of_additiveOn (add_mem (s := additiveMapsOnSubgroup (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b)) (ad_mono_subgroup inf_le_left aE) (nsmul_mem (ad_mono_subgroup inf_le_right (aw b ((X ^ p ^ (b - h) - 1) ^ J₀ * Q))) (p ^ (b - 1))))
  refine ⟨b, _, G1, l, l1, ?_⟩
  choose Ψ t₅ q1 q2 q3 q6 using fun ω => b5 ω K e₁ ϖ β₁ ϱ₁ (ω₁ ω) _ _ l ro (norm_pow_sub_le_inv_and_valuation_pow 0 m3 β2).1 (norm_pow_sub_le_inv_and_valuation_pow 0 m4 β4).1 (o5 ω) (o8 ω) rfl β5 fun d => by
    rw [l1, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  have eE : (e₁ * p ^ (b - j) : ℝ) = (e₁ * p ^ (b - j) : ℕ) := by push_cast; rfl
  rw [← hq] at q3 q6
  rw [eE] at q3
  clear G1 l1 b5 b2
  generalize β₁ ^ (J₀ * p ^ (b - h) + (p - 1) * 1 * p ^ i₀) * ϱ 0 / (p * c₀) * ϱ₁ = β at β5 β6 β7 q6
  generalize (p ^ q - 1) / (N₀ * p ^ (b - h) + A).gcd (p ^ q - 1) = d at d0 d4 d7
  generalize N₀ * p ^ (b - h) + A = μ at d0 d2 d3 d5 d6 d7 β5 q3 q6
  generalize e₁ * p ^ (b - j) = E' at d2 d5 d6 d7 β5 β7 ba q3 q6 eE
  choose U hU using fun ω => ((c3 ω).2 b (by omega)).1
  choose r hr using fun ω => b4 ω _ N (hU ω)
  have γ0 : (0 : ℝ) < 1 / E' := by have := Nat.pos_of_ne_zero ba.2.1; positivity
  have mq : ∀ ω, HasLinearLead K ϖ β (ω₁ ω) (Ψ ω) A i (μ / E' / p ^ q) (1 / E') := fun ω => ⟨o5 ω, o7 ω, ⟨_, q1 ω, q2 ω, fun m => (q3 ω m).2.2⟩, β7⟩
  have ps := fun ω => mq_norm_coeff_zero_and_one_eq_one ba.1 (mq ω) ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.le_add_left 1 _)).trans d6) γ0
  obtain ⟨R, mo⟩ : ∃ R : J → Set (Qb p), ∀ ω, IsModelPolynomialWithSmallRoots K E' q μ d β X (Ψ ω) (R ω) := ⟨_, fun ω => ⟨by omega, fun o => ⟨by rw [coeff_X]; split_ifs <;> simp,
    (q3 ω o).1, by rw [coeff_X]; split_ifs <;> simp, (q3 ω o).2.1⟩, by simp, by simp, (ps ω).1, (ps ω).2, β6, β5, d2, d3, d0, d4, rfl⟩⟩
  let O : OpenSubgroup Y.Q := ⟨H.toSubgroup ⊓ CyclicTowerLevel₂ τ b, H.isOpen.inter (isOpen_levelSubgroup₅ cτ b)⟩
  replace c6 := fun ω => c6 ω P.toOpenSubgroup O l j b q n μ d E' (u ω) (U ω) (r ω) K ϖ β c₀ _ _ _ lc (fun d h => ⟨(hP d h.1).1, h.2⟩) jb c0
    (hu ω).1 (hU ω) (hr ω) ba (mo ω) (d5.trans_le (by exact_mod_cast (by omega : 1 ≤ n))) j2 (q6 ω) rfl
  replace r1 := fun ω => r1 p K E' ϖ _ q μ d _ _ _ _ ba zp (mo ω)
  replace r2 := fun ω => r2 p K E' ϖ _ q μ d _ _ _ _ ba zp (mo ω)
  replace x1 := fun ω ω' => x1 p K E' ϖ _ q μ d _ _ _ _ ba zp (mo ω) _ _ _ (mo ω')
  have kb : ∀ d ∈ CurveTowers.T.L.LocalLevelSet T v τ b, d ∈ CurveTowers.T.L.LocalLevelSet T v τ k := fun d h => ⟨h.1, ok_antitone (by omega) h.2⟩
  have p2 : 1 < p ^ q := Nat.one_lt_pow (by omega) hp.out.one_lt
  have two : ∀ w w₀, ∃ w₁ ∈ R w, w₁ ≠ w₀ := fun w => Set.exists_ne_of_one_lt_ncard ((r1 w).1 ▸ p2)
  have nk : ∀ w z w₀, CurveTowers.T.L.PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b) z w₀ → ∀ κ ∈ CurveTowers.T.L.LocalLevelSet T v τ b, CurveTowers.T.L.PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b) (z ∘ T.af κ) w₀ := fun w z w₀ h κ hκ =>
    nr_of_pc_of_apply_eq h (((((c3 w).1 z h.1.1).2 h.1) κ).2 hκ.1) (congrArg z (fixed_of_mem_level_of_root_of_unity (hζ j).1.1 (ϱ0 j) (hu w).1 jb hκ))
  have CH' : ∀ w ι (M : ℕ), HasValuationEq (c w ι) (-(M / e₁)) → M * p ^ j < n * e₁ → ∃ (A : (Qb p)[X]) (t : ℕ → Qb p), (∀ m, A.coeff m ∈ K ∧ PadicElementCondition (t m) ∧ ValuationAtLeast₂ (ϖ ^ M * A.coeff m - t m) (1 / E') ∧
      (m * (μ / E' / p ^ q : ℝ) ≤ 1 → ‖t m ^ p ^ (b - j) - ϖ ^ (M * p ^ (b - j)) * c w ι * (a w ι m / c w ι)‖ < 1)) ∧ (∀ m, ‖ϖ ^ M * A.coeff m‖ ≤ 1) ∧
      ∀ (σ : Z) z w₀ κ, w₀ ∈ R w → ρ σ w₀ = w₀ → CurveTowers.T.L.PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b) z w₀ → PointRelationCondition T v τ (W w) (r w) b σ z κ → characterValueIs (ρ σ) (A.eval w₀) (ε ι κ) := fun w ι M x y => by
    obtain ⟨A, t, a1, a2⟩ := ch w P.toSubgroup j b n e₁ _ _ _ _ K₁ K ϖ _ _ _ _ _ _ jb (hu w).1 (hU w) (hr w) ro (s1 w ι) (fun d h => εP ι d (kb d h))
      (fun i => ⟨((k4 w).2 ι).1.1 i, ((k4 w).2 ι).1.2 i⟩) x y j2 (div_pos (c2_num ba (mo w)).1 (pow_pos (one_pos.trans p1) q))
    rw [eE] at a1
    exact ⟨A, t, fun m => by rw [mul_assoc, mul_div_cancel₀ _ (norm_pos_iff.1 (one_pos.trans (s1 w ι).2.2.1))]; exact a1 m,
      fun m => by simpa using r2_add ((a1 m).2.2.1.trans (c2_r1.2 γ0).le) (c2_t1 (a1 m).2.1), fun σ z w₀ κ x₁ x₂ x₃ x₄ Y' =>
      a2 σ (z1 σ) (ρ σ) z w₀ κ Y' (z6 σ) (z3 σ w) (z4 σ w ι) ((r1 w).2.1 w₀ x₁).1.le x₃ x₂ x₄⟩
  have sep : ∀ w ι, ∀ w₀ ∈ R w, ∀ w₁ ∈ R w, w₁ ≠ w₀ → ∃ σ : Z, (∀ y ∈ R w, ρ σ y = y) ∧ ∀ z z' κ κ', CurveTowers.T.L.PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b) z w₀ →
      CurveTowers.T.L.PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b) z' w₁ → PointRelationCondition T v τ (W w) (r w) b σ z κ → PointRelationCondition T v τ (W w) (r w) b σ z' κ' → ¬ (p : ℤ) ∣ ε ι κ' - ε ι κ := fun w ι w₀ x₀ w₁ x₁ x₂ => by
    obtain ⟨A, t, ap, a6, a7⟩ := CH' w ι _ (M2 w ι) (M3 w ι)
    have bq := d7 (k' w ι) ((X1 (w, ι)).trans (by omega)) _ (M1 w ι) (M0 w ι)
    obtain ⟨_, ⟨σ, rfl⟩, a8, a9⟩ := exists_fixing_coX_not_dvd_sub ba (mo w) bq a6 x₀ x₁ (cl w ι K E' ϖ _ q μ d β _ _ (b - j) _ _ _ A t _ ba zp (mo w) rfl (mq w) bq (o4 w) (norm_pow_mul_eq_one_of_ro_of_ve ro (M2 w ι)) ap w₀ x₀ w₁ x₁ x₂)
    exact ⟨σ, a8, fun z z' κ κ' y₀ y₁ y₂ y₃ => a9 _ _ (a7 σ z _ κ x₀ (a8 _ x₀) y₀ y₂) (a7 σ z' _ κ' x₁ (a8 _ x₁) y₁ y₃)⟩
  refine eg P b A₂ (p ^ q) J l W s U _ r Z ((MulAction.toPermHom _ (Qb p)).comp ρ) R
    (fun w => CurveTowers.T.L.PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b)) (Set.range F) (𝓖 b) B (Set.range_subset_iff.2 fun ι => mg (by omega : 2 ≤ b) (F3 ι)) (fun ω => (hW _ (J2 ω)).1) lc (fun d h => (hP d h).1)
    (fun q => ⟨1, one_mem _, hi _⟩) (fun d h => (hk d (kb d h).2).imp fun d' h => ⟨hi _, h⟩) hA ?_ (fun w w' => ?_) p2
    (Set.forall_mem_range.2 fun ι => ⟨ad_mono_subgroup (ok_antitone (by omega)) (F2 ι), fun d h _ => (hP d h).2.2 ι⟩) ?_
    (fun γ _ x y => ?_) fun w => ⟨co w, wv w, hU w, hr w, (r1 w).1, fun σ => ⟨z1 σ, z2 σ, z5 σ w, fun w' h w₀ x => ?_⟩, fun w₀ x₀ => ⟨((c6 w).2 w₀ x₀).1, fun w₁ => ⟨fun x₁ => ?_, ?_⟩,
      fun z hz => ⟨hz.1, fun w₁ x₁ z' hz' => ⟨fun h => (((c6 w).2 w₀ x₀).2 z hz).2.1 z' (h ▸ hz'), ?_⟩, nk w z w₀ hz, fun σ z' x y => nr_of_mv_of_fixed hz x y (hu w).1.2.2.1 (z3 σ w) (z6 σ w₀),
        (((c6 w).2 w₀ x₀).2 z hz).2.2⟩, fun ε' x y w₁ x₁ x₂ => ?_, fun w' ne y₀ x₁ hst => ?_⟩⟩
  · have h : Y.nn (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) * p ^ C₀ = n₀ * p ^ A₀ * (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b).index := hn O fun d h => h.1
    rw [hJ, show p ^ b = p ^ C₀ * p ^ (b - C₀) by rw [← pow_add]; congr 1; omega, show p ^ q = p ^ A₀ * p ^ (b - C₀) by rw [← pow_add]; congr 1; omega, ← mul_assoc, h]
    ring
  · obtain ⟨w₀, x₀, -⟩ := two w 0
    obtain ⟨z, a1⟩ := ((c6 w).2 w₀ x₀).1
    obtain ⟨z, -, a1, a2, -⟩ := (((c6 w).2 w₀ x₀).2 z a1).2.2
    obtain ⟨Φ, f1, f2, g, f3⟩ := (hW _ (J2 w)).2.2 _ (J2 w')
    obtain ⟨⟨z', f4, f5⟩, f6⟩ := (eq p Y T v D x ζ O hv hc sm dx hd hi hζ N (W w) (s w) g Φ f1 (co w) f3).2 (W w') (s w') z (co w') f2 a1.1.1
    have f7 := (f6 z' f5 f4.1).2.1 l lc a2
    obtain ⟨o, f8⟩ := ((c3 w').1 z' f4).1
    obtain ⟨w₁, x₁, f9⟩ := (c6 w').1 z' (by
      convert (((c3 w').1 _ f8.1).2 f8 o⁻¹).2 (hi _) using 1
      exact funext fun a => congrArg z' (by rw [map_inv]; exact ((T.af o).apply_symm_apply a).symm)) f7
    exact ⟨Φ, f1, f2, z, z', w₀, x₀, w₁, x₁, 1, one_mem _, a1, f9, a2, f7, by rw [map_one]; exact f5⟩
  · obtain ⟨w₀, x₀, -⟩ := two w₉ 0
    obtain ⟨w₁, x₁, x₂⟩ := two w₉ w₀
    obtain ⟨σ, a5, a6⟩ := sep w₉ (.inr 0) w₀ x₀ w₁ x₁ x₂
    have kp : ∀ w₀ ∈ R w₉, ∃ z κ, CurveTowers.T.L.PointNearnessCondition T v (W w₉) (b - j) (u w₉) ((n + 1) / p ^ b) z w₀ ∧ PointRelationCondition T v τ (W w₉) (r w₉) b σ z κ := fun w₀ x₀ => by
      obtain ⟨z, hz⟩ := ((c6 w₉).2 w₀ x₀).1
      obtain ⟨z', x, y⟩ := (z5 σ w₉).2 z hz.1
      obtain ⟨κ, x', y'⟩ := (((c6 w₉).2 w₀ x₀).2 z hz).2.1 z' (nr_of_mv_of_fixed hz x y (hu w₉).1.2.2.1 (z3 σ w₉) (by rw [z6, a5 _ x₀]))
      exact ⟨z, κ, hz, x', z', x, y, y'⟩
    obtain ⟨z, κ, y₀, y₁⟩ := kp w₀ x₀
    obtain ⟨z', κ', y₂, y₃⟩ := kp w₁ x₁
    by_contra! h
    exact a6 z z' κ κ' y₀ y₂ y₁ y₃ (dvd_sub (Int.natCast_dvd_natCast.2 (dvd_appr_one_of_dvd (h _ ⟨_, rfl⟩ _ y₃.1))) (Int.natCast_dvd_natCast.2 (dvd_appr_one_of_dvd (h _ ⟨_, rfl⟩ _ y₁.1))))
  · obtain ⟨G, k', o, a1, a2, a3, a4, a5, a6⟩ := b3 γ x y
    exact ⟨G, a1, k', o, ⟨hi _, mem_ok_of_map_eq_one a2⟩, a3, a4, a5, fun d h _ => a6 d (hP d h).2.1⟩
  · exact (congrArg (· w₀) (map_pow ρ σ p)).trans ((x1 w w').1 (ρ σ) h w₀ x)
  · obtain ⟨_, ⟨σ, rfl⟩, h⟩ := (r2 w w₀ x₀).1 w₁ x₁
    exact ⟨σ, h⟩
  · rintro ⟨σ, rfl⟩
    exact c2_orb (mo w) (ρ σ) x₀
  · rintro ⟨κ, a1, a2⟩
    obtain ⟨z₁, a3, a4, a5, -⟩ := (((c6 w).2 w₀ x₀).2 _ (nk w z w₀ hz κ a1)).2.2
    obtain ⟨z₂, -, a6, -, a7⟩ := (((c6 w).2 w₁ x₁).2 _ hz').2.2
    obtain ⟨d, a8, a9⟩ := ((((c3 w).2 b (by omega)).2 _ (hU w)).2.2.2.2.1 z₁ z₂ a4.1 a6.1).2 (a7 z₁ (((hr w z' hz'.1).2.2.2.2 _ a2).2.2.1 _ a3) a5)
    exact (((c6 w).2 w₀ x₀).2 z₂ (nr_of_pc_of_apply_eq (nk w z₁ w₀ a4 d a8) a6.1 (a9 _ (hu w).1.2.2.1))).1 w₁ x₁ a6
  · simp only [ik] at x y
    obtain ⟨f, a1, a2⟩ := exists_additive_extension_quotient_zmod (I := CyclicTowerLevel₂ τ b) (P := P.toSubgroup) (J := CyclicTowerLevel₂ τ k) (fun d h => (hk d h).imp fun d' h => ⟨mem_ok_of_map_eq_one h.1, h.2⟩) ε' x
    obtain ⟨d, a3, a4⟩ := y
    obtain ⟨d', a6, a7⟩ := hk d (ok_antitone (by omega) a3)
    obtain ⟨σ, a8, a9⟩ := sep w (.inl ⟨f, a2, d', a6, by rwa [← QuotientGroup.eq.2 a7, a1 d a3]⟩) w₀ x₀ w₁ x₁ x₂
    exact ⟨σ, a8, fun z z' κ κ' y₀ y₁ y₂ y₃ h => a9 z z' κ κ' y₀ y₁ y₂ y₃ (by
      show (p : ℤ) ∣ ((f κ').val : ℕ) - ((f κ).val : ℕ)
      rw [a1 _ y₂.1.2, a1 _ y₃.1.2, h, sub_self]
      exact dvd_zero _)⟩
  obtain ⟨w₁, x₂, x₃⟩ := two w w₀
  obtain ⟨_, ⟨σ₀, rfl⟩, rfl⟩ := (r2 w w₀ x₀).1 w₁ x₂
  have x₄ := c2_orb (mo w') (ρ σ₀) x₁
  have x₅ : ρ σ₀ y₀ ≠ y₀ := mt (hst σ₀).2 x₃
  have v2 := ((r1 w).2.1 w₀ x₀).2.2 _ x₂ x₃
  have v3 := (((r1 w').2.1 y₀ x₁).2.2 _ x₄ x₅).trans v2.symm
  by_contra h
  refine ne (Subtype.ext ((o8 w').symm.trans ((congrArg (· ^ p ^ b) (CurveTowers.A.P.eq_of_pow_eq_one_of_norm_sub_lt_one hz.1 (o3 w) (o3 w') (norm_sub_lt_one_of_norm_ne (o6 w) (o6 w') (sub_ne_zero.2 x₃) v3 fun κ ve => h ?_)).symm).trans (o8 w))))
  obtain ⟨a1, a2⟩ := s5 w _ κ rfl
  obtain ⟨a3, a4⟩ := s5 w' _ κ rfl
  have a0 := a3.trans a1.symm
  obtain ⟨A₃, t, ap, a5, a6⟩ := CH' w (.inr κ) _ (M2 w _) (M3 w _)
  obtain ⟨A₄, t', ap', a7, a8⟩ := CH' w' (.inr κ) _ (a0 ▸ M2 w _) (M3 w _)
  have un := norm_pow_mul_eq_one_of_ro_of_ve ro (M2 w (.inr κ))
  obtain ⟨t₀, t1, -, -, t2⟩ := exists_teichmuller_norm_sub_pow_lt_one un.le (b - j)
  have bq := d7 (8 * p ^ i) (by omega) _ (M1 w (.inr κ)) (M0 w _)
  rw [← o4] at a2 a4
  obtain ⟨_, ⟨σ, rfl⟩, g6, g7⟩ := not_dvd_exponent_difference ba (mo w) (mo w') bq a5 a7 x₀ x₂ x₁ x₄ (c2 p K E' ϖ _ q μ d β _ _ _ ba zp (mo w) A i _ (1 - κ) _ _ _ t₀ A₃ _ _ A₄ rfl (mo w') (mq w) (mq w') bq
    (fun o => by
      have := Nat.le_of_dvd (by have := M0 w (.inr κ); omega) o
      have := M1 w (.inr κ)
      have := Nat.mul_le_mul_right A (show 1 - κ.1 + 1 ≤ 2 by omega)
      omega) t1 (fun z => by rw [z, zero_pow (pow_ne_zero _ hp.out.ne_zero), sub_zero, un] at t2; exact t2.false)
    (aq_of_norm_coeff_sub_ty_lt_one ba (o5 w) (o7 w) t1 un t2 ap a2) (aq_of_norm_coeff_sub_ty_lt_one ba (o5 w') (o7 w') t1 (a0 ▸ un) (a0 ▸ t2) ap' a4) w₀ x₀ _ x₂ y₀ x₁ _ x₄
    ((x1 w w').2 _ x₀ _ x₁ (by rintro _ ⟨σ, rfl⟩; exact hst σ)) x₃ x₅ (ve.trans v2))
  exact ⟨_, ⟨κ, rfl⟩, σ₀, σ, g6, fun z κ hz dv => g7 _ _ _ _ (a6 σ _ _ _ x₂ (g6 _ (.inl x₂)) (hz 0).1 (hz 0).2) (a6 σ _ _ _ x₀ (g6 _ (.inl x₀)) (hz 1).1 (hz 1).2)
    (a8 σ _ _ _ x₄ (g6 _ (.inr x₄)) (hz 2).1 (hz 2).2) (a8 σ _ _ _ x₁ (g6 _ (.inr x₁)) (hz 3).1 (hz 3).2) (co_ap dv)⟩
end ProPGrothendieck.CurveTowers.V.L
