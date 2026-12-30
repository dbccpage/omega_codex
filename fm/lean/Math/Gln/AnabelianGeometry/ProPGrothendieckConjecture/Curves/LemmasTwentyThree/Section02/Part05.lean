import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.M
open AbsoluteGrothendieck.L0 (Qb)
theorem valuation_algebraMap_eq_one_of_constants_mem {k κ : Type} [Field k] [Field κ] [Algebra k κ] (V : ValuationSubring κ) (hk : ∀ c, algebraMap k κ c ∈ V) {c : k} (c0 : c ≠ 0) : V.valuation (algebraMap k κ c) = 1 :=
  le_antisymm ((V.valuation_le_one_iff _).2 (hk c)) (by
    have := (V.valuation_le_one_iff _).2 (hk c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [pos_iff_ne_zero] using c0)] at this)
theorem exists_valuation_sub_const_lt_one_of_aeval {k κ : Type} [Field k] [IsAlgClosed k] [Field κ] [Algebra k κ] (V : ValuationSubring κ) (hk : ∀ c, algebraMap k κ c ∈ V) {y : κ} {g : k[X]} (g0 : g ≠ 0)
    (l : V.valuation (aeval y g) < 1) : ∃ c, V.valuation (y - algebraMap k κ c) < 1 := by
  by_contra! H
  rw [(IsAlgClosed.splits g).eq_prod_roots, map_mul, aeval_C, map_mul, valuation_algebraMap_eq_one_of_constants_mem V hk (leadingCoeff_ne_zero.2 g0), one_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map] at l
  refine l.not_ge (Multiset.one_le_prod_of_one_le ?_)
  simp only [Multiset.mem_map, Function.comp_apply, map_sub, aeval_X, aeval_C]
  rintro _ ⟨c, -, rfl⟩
  exact H c
variable {p : ℕ} [hp : Fact p.Prime] {F k κ : Type} [Field F] [Algebra (Qb p) F] [Field k] [Field κ] [Algebra (unitBallValuationSubring₂ p) k] [Algebra (unitBallValuationSubring₂ p) κ]
  {v : AbsoluteValue F ℝ} {Γ : Subalgebra (unitBallValuationSubring₂ p) (F × κ)} [Algebra k κ] [IsScalarTower (unitBallValuationSubring₂ p) k κ] {y w : F} {f : (unitBallValuationSubring₂ p)[X]} {y' w' : κ} {W : ValuationSubring F}
theorem valuation_lt_one_of_Pt_of_val_lt_one (h : IsSpecialFibrePoint₂ p v W) {a : F} (l : v a < 1) : W.valuation a < 1 := (valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (or_iff_not_imp_left.2 fun o m => by
  have := h.1 _ m
  rw [map_inv₀, inv_le_one₀ (v.pos o)] at this
  exact l.not_ge this)
theorem valuation_const_lt_one_iff_norm_lt_one_of_Pt (h : IsSpecialFibrePoint₂ p v W) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (c : Qb p) : W.valuation (algebraMap _ F c) < 1 ↔ ‖c‖ < 1 := by
  refine ⟨fun l => not_le.1 fun o => ?_, fun l => valuation_lt_one_of_Pt_of_val_lt_one h (by rwa [hc])⟩
  have c0 : c ≠ 0 := fun z => by simp [z] at o; linarith
  have := (W.valuation_le_one_iff _).2 (h.2.2.1 c⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ o))
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [pos_iff_ne_zero] using c0)] at this
  exact l.not_ge this
theorem val_parameter_eq_one_of_Pt_of_Un (h : IsSpecialFibrePoint₂ p v W) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {L : IntermediateField (Qb p) F} {s : F} (u : IsParameterAt L W s) : v s = 1 := by
  refine le_antisymm (h.1 s ((W.valuation_le_one_iff _).1 u.2.1.le)) (not_lt.1 fun vs => ?_)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (p : ℝ)⁻¹ by simpa using hp.out.pos) vs
  have m0 : m ≠ 0 := by
    rintro rfl
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)).not_gt (by simpa using hm)
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) (Nat.pos_of_ne_zero m0)
  have e1 : v (algebraMap _ F c) ^ m = (p : ℝ)⁻¹ := by rw [← map_pow, ← map_pow, e, map_natCast, s0_nat hc, Padic.norm_p]
  have l1 : v s < v (algebraMap _ F c) := lt_of_pow_lt_pow_left₀ m (v.nonneg _) (e1 ▸ hm)
  have l2 : v (algebraMap _ F c) < 1 := (pow_lt_one_iff_of_nonneg (v.nonneg _) m0).1 (e1 ▸ inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have l3 := u.2.2 _ (L.algebraMap_mem c) (valuation_lt_one_of_Pt_of_val_lt_one h l2)
  by_cases s0 : s = 0
  · rw [s0, map_zero, le_zero_iff, map_eq_zero] at l3
    rw [l3, map_zero] at l1
    exact l1.not_ge (v.nonneg _)
  have := h.1 (algebraMap _ F c / s) (by rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ l3 zero_le)
  rw [map_div₀, div_le_one₀ (v.pos s0)] at this
  exact l1.not_ge this
section
variable (S : cmC k v Γ y w f y' w') (h : IsSpecialFibrePoint₂ p v W) (m : y ∈ W)
include S h m
theorem mem_valuationSubring_of_mem_cmB {b : F} (hb : b ∈ cmB S.e) : b ∈ W := by
  obtain ⟨V, l⟩ := cm_dn S.tocmS h
  obtain ⟨b', b1, b2⟩ := cm_Bd S hb
  exact (l.2 b2).2 ((cm_loc S.H' V ((algebraMap_mem_iff_residue_algebraMap_mem S l).1 h.2.2.1) ((l.2 S.hy).1 m)).2.1 b' b1)
theorem mem_cmB_of_mem_chart {a : F} (ha : a ∈ G.ModelChart (Qb p)⟮y, w⟯ y) : a ∈ cmB S.e := by
  have l : v a ≤ 1 := h.1 a (mem_valuationSubring_of_isIntegral_integralPolynomialRing W h.2.2.1 m ha.2)
  obtain ⟨α, β, e⟩ := cm_glob S.H ha.1 fun V a b => mem_valuationSubring_of_isIntegral_integralPolynomialRing V (fun c _ => a c) b ha.2
  obtain ⟨c, -, a', b', -, c3, c4, c5⟩ := cm_nrm S ⊤ α β fun _ => ⟨trivial, trivial⟩
  rw [e, c3, c4, smul_mul_assoc, ← smul_add] at l ⊢
  rw [Algebra.smul_def, map_mul, c5, mul_one, S.hc] at l
  exact (cmB S.e).smul_mem ⟨a', b', rfl⟩ ⟨c, l⟩
variable {δ : Derivation (Qb p) F F} (d1 : δ y = 1)
include d1
theorem mul_deriv_mem_of_mem_adjoin_of_mem {a : F} (a1 : a ∈ (Qb p)⟮y, w⟯) (a2 : a ∈ W) : w * δ a ∈ W := by
  obtain ⟨V, l⟩ := cm_dn S.tocmS h
  obtain ⟨a', n⟩ := S.ex (h.1 a a2)
  obtain ⟨b, b1, b2, b3⟩ := (cm_loc S.H' V ((algebraMap_mem_iff_residue_algebraMap_mem S l).1 h.2.2.1) ((l.2 S.hy).1 m)).1 a' (reduction_mem_adjoin_pair S a1 n) ((l.2 n).1 a2)
  obtain ⟨c, c1, c2⟩ := exists_lift_mem_hyperellipticRing S b1
  obtain ⟨d, e1, e2⟩ := exists_lift_mem_hyperellipticRing S b3
  have b0 : b ≠ 0 := fun o => by simp [o] at b2
  have c0 : c ≠ 0 := v.pos_iff.1 ((cm_one S.tocmS c2).1 b0 ▸ one_pos)
  have ci : c⁻¹ ∈ W := (l.2 (cm_inv S.tocmS c2 b0)).2 (by rw [← V.valuation_le_one_iff, map_inv₀, b2, inv_one])
  have sm : v (a * c - d) < 1 := (cm_eq S.tocmS (cm_mul n c2) e2).1 rfl
  have eL : a * c - d ∈ (Qb p)⟮y, w⟯ := sub_mem (mul_mem a1 (mem_adjoin_of_mem_hyperellipticRing c1)) (mem_adjoin_of_mem_hyperellipticRing e1)
  have t : w * δ (a * c - d) ∈ W := h.2.1 _ (by rw [map_mul, cm_w S, one_mul]; exact (cm_der S d1 eL).2.trans_lt sm)
  have : w * δ a = (w * δ (a * c - d) + w * δ d - a * (w * δ c)) * c⁻¹ := by
    rw [map_sub, δ.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem (sub_mem (add_mem t (mem_valuationSubring_of_mem_cmB S h m (mul_deriv_mem_hyperellipticRing S d1 e1))) (mul_mem a2 (mem_valuationSubring_of_mem_cmB S h m (mul_deriv_mem_hyperellipticRing S d1 c1)))) ci
variable [IsAlgClosed k] {s : F} (u : IsParameterAt (Qb p)⟮y, w⟯ W s)
include u
theorem exists_mem_adjoin_valuation_mul_deriv_eq_one : ∃ r ∈ (Qb p)⟮y, w⟯, W.valuation r < 1 ∧ W.valuation (w * δ r) = 1 := by
  obtain ⟨V, l⟩ := cm_dn S.tocmS h
  have hk := (algebraMap_mem_iff_residue_algebraMap_mem S l).1 h.2.2.1
  obtain ⟨l1, l2, -⟩ := cm_loc S.H' V hk ((l.2 S.hy).1 m)
  have one : ∀ {a b}, (a, b) ∈ Γ → V.valuation b = 1 → W.valuation a = 1 := fun {a b} g e =>
    le_antisymm (by simpa [e] using cm_le S.tocmS l g cm_1 one_ne_zero) (by simpa [e] using cm_lt S.tocmS l g)
  have le1 := fun b hb => (V.valuation_le_one_iff b).2 (l2 b hb)
  rcases ((W.valuation_le_one_iff _).2 (mem_valuationSubring_of_mem_cmB S h m (sqrt_mem_hyperellipticRing S.e))).eq_or_lt with q | q
  · have vs := val_parameter_eq_one_of_Pt_of_Un h S.hc u
    obtain ⟨s', n⟩ := S.ex vs.le
    have s0 : s' ≠ 0 := (cm_one S.tocmS n).2 vs
    have s1 := (cm_lt S.tocmS l n).1 u.2.1
    obtain ⟨b, -, b2, α, β, e⟩ := l1 s' (reduction_mem_adjoin_pair S u.1 n) ((V.valuation_le_one_iff _).1 s1.le)
    have b0 : b ≠ 0 := fun o => by simp [o] at b2
    have nm : s' * b * (aeval y' α - aeval y' β * w') = aeval y' (α ^ 2 - β ^ 2 * f.map (algebraMap _ k)) := by
      simp only [e, map_sub, map_mul, map_pow, ← S.H'.e]; ring
    obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_aeval V hk (y := y') (g := α ^ 2 - β ^ 2 * f.map (algebraMap _ k)) (fun o => by
      rw [o, map_zero, mul_eq_zero, or_iff_right (mul_ne_zero s0 b0)] at nm
      have := neg_eq_zero.1 (cm_ind S.H' α (-β) (by rw [map_neg, neg_mul, ← sub_eq_add_neg, nm]))
      rw [this, map_zero, zero_mul] at nm e
      exact mul_ne_zero s0 b0 (by rw [e, add_zero, ← sub_zero (aeval y' α), nm]))
      (by rw [← nm, map_mul, map_mul, b2, mul_one]; exact mul_lt_one_of_lt_of_le s1 (le1 _ (sub_mem (aeval_mem_hyperellipticRing _ _) (mul_mem (aeval_mem_hyperellipticRing _ _) (sqrt_mem_hyperellipticRing _)))))
    obtain ⟨c, rfl⟩ := S.rs c
    refine ⟨y - algebraMap (Qb p) F c, sub_mem (subset_adjoin _ _ (by simp)) (IntermediateField.algebraMap_mem _ _),
      (cm_lt S.tocmS l (sub_mem S.hy (cm_c c))).2 (by rwa [IsScalarTower.algebraMap_apply (unitBallValuationSubring₂ p) k κ]), ?_⟩
    rw [map_sub, d1, δ.map_algebraMap, sub_zero, mul_one, q]
  · refine ⟨w, subset_adjoin _ _ (by simp), q, ?_⟩
    obtain ⟨A, B, e⟩ := PerfectField.separable_iff_squarefree.2 S.H'.s
    have q' := (cm_lt S.tocmS l S.hw).1 q
    have d : V.valuation (aeval y' (derivative (f.map (algebraMap _ k)))) = 1 := (le1 _ (aeval_mem_hyperellipticRing S.H'.e _)).eq_of_not_lt fun lt => by
      have := congrArg (fun g => V.valuation (aeval y' g)) e
      simp only [map_add, map_mul, map_one, ← S.H'.e] at this
      refine (V.valuation.map_add_lt ?_ ?_).ne this <;> rw [map_mul, mul_comm]
      exacts [mul_lt_one_of_lt_of_le (by rw [map_pow]; exact pow_lt_one' q' two_ne_zero) (le1 _ (aeval_mem_hyperellipticRing S.H'.e _)), mul_lt_one_of_lt_of_le lt (le1 _ (aeval_mem_hyperellipticRing S.H'.e _))]
    have t := one (cm_ev k S.hy (derivative f)) (by rwa [← derivative_map])
    rw [← two_mul_mul_deriv_eq_aeval_derivative S d1, mul_assoc, map_mul, one cm_2 (by simpa only [map_ofNat] using valuation_algebraMap_eq_one_of_constants_mem V hk S.H'.two), one_mul] at t
    exact t
theorem valuation_mul_deriv_parameter_eq_one : W.valuation (w * δ s) = 1 := by
  obtain ⟨r, r1, r2, r3⟩ := exists_mem_adjoin_valuation_mul_deriv_eq_one S h m d1 u
  have s0 : s ≠ 0 := by
    rintro rfl
    have := u.2.2 r r1 r2
    rw [map_zero, le_zero_iff, map_eq_zero] at this
    simp [this] at r3
  have hm : r / s ∈ W := by rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (u.2.2 r r1 r2) zero_le
  have a1 := (W.valuation_le_one_iff _).2 (mul_deriv_mem_of_mem_adjoin_of_mem S h m d1 u.1 ((W.valuation_le_one_iff _).1 u.2.1.le))
  have a2 := (W.valuation_le_one_iff _).2 (mul_deriv_mem_of_mem_adjoin_of_mem S h m d1 (div_mem r1 u.1) hm)
  have e : w * δ r = w * δ s * (r / s) + s * (w * δ (r / s)) := by
    have := congrArg δ (show r = s * (r / s) by field_simp)
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul] at this
    rw [this]; ring
  refine a1.eq_of_not_lt fun lt => ?_
  rw [e] at r3
  refine (W.valuation.map_add_lt ?_ ?_).ne r3 <;> rw [map_mul]
  exacts [mul_lt_one_of_lt_of_le lt ((W.valuation_le_one_iff _).2 hm), mul_lt_one_of_lt_of_le u.2.1 a2]
end
theorem valuation_sub_eval_branch_point_lt_one {A E : Type} [CommRing A] [Field E] [Algebra A E] {y w : E} {f : A[X]} (e : w ^ 2 = aeval y f) {μ : A} (r : f.eval μ = 0) (U : ValuationSubring E) (hU : ∀ c : A, algebraMap A E c ∈ U)
    (l : U.valuation (y - algebraMap A E μ) < 1) (α β : A[X]) : U.valuation (aeval y α + aeval y β * w - algebraMap A E (α.eval μ)) < 1 := by
  have yU : y ∈ U := by simpa using add_mem ((U.valuation_le_one_iff _).1 l.le) (hU μ)
  have pU : ∀ g : A[X], U.valuation (aeval y g) ≤ 1 := fun g => (U.valuation_le_one_iff _).2 (by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hU _) (pow_mem yU _))
  have j : ∀ g : A[X], U.valuation (aeval y g - algebraMap A E (g.eval μ)) < 1 := fun g => by
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := μ) (p := g)
    have := congrArg (aeval y) hq
    rw [map_sub, aeval_C, map_mul, map_sub, aeval_X, aeval_C] at this
    rw [this, map_mul]
    exact mul_lt_one_of_lt_of_le l (pU q)
  have lw : U.valuation w < 1 := lt_of_pow_lt_pow_left' 2 (by simpa [r, ← e] using j f)
  rw [add_sub_right_comm]
  exact U.valuation.map_add_lt (j α) (by rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le lw (pU β))
theorem mem_valuationSubring_of_over_branch_point {k E : Type} [Field k] [Field E] [Algebra k E] {t u : E} {g : k[X]} (H : cmH t u g) {a : k} (g0 : g.eval a = 0) {V V' : ValuationSubring E} (a1 : ∀ c, algebraMap k E c ∈ V)
    (a' : ∀ c, algebraMap k E c ∈ V') (b : V.valuation (t - algebraMap k E a) < 1) (b' : V'.valuation (t - algebraMap k E a) < 1) {z : E} (m : z ∈ k⟮t, u⟯) (o : z ∈ V) : z ∈ V' := by
  have key : ∀ V : ValuationSubring E, (∀ c, algebraMap k E c ∈ V) → V.valuation (t - algebraMap k E a) < 1 → ∀ α β : k[X], V.valuation (aeval t α + aeval t β * u) = 1 ↔ α.eval a ≠ 0 := fun V a1 b α β => by
    have n := valuation_sub_eval_branch_point_lt_one H.e g0 V a1 b α β
    exact ⟨fun e z => by simp [z, e] at n, fun z => (V.valuation.map_eq_of_sub_lt ((valuation_algebraMap_eq_one_of_constants_mem V a1 z).symm ▸ n)).trans (valuation_algebraMap_eq_one_of_constants_mem V a1 z)⟩
  have tV : ∀ V : ValuationSubring E, (∀ c, algebraMap k E c ∈ V) → V.valuation (t - algebraMap k E a) < 1 → t ∈ V := fun V a1 b => by
    simpa using add_mem ((V.valuation_le_one_iff _).1 b.le) (a1 a)
  obtain ⟨_, ⟨α, β, rfl⟩, d1, d2⟩ := (cm_loc H V a1 (tV V a1 b)).1 z m o
  have := (V'.valuation_le_one_iff _).2 ((cm_loc H V' a' (tV V' a' b')).2.1 _ d2)
  rwa [map_mul, (key V' a' b' α β).2 ((key V a1 b α β).1 d1), mul_one, V'.valuation_le_one_iff] at this
theorem valuation_inv_sub_inv_lt_one₂ {E : Type} [Field E] (U : ValuationSubring E) {x a : E} (x0 : x ≠ 0) (a0 : a ≠ 0) (hx : x⁻¹ ∈ U) (ha : a⁻¹ ∈ U) (l : U.valuation (x - a) < 1) : U.valuation (x⁻¹ - a⁻¹) < 1 := by
  rw [show x⁻¹ - a⁻¹ = -((x - a) * (x⁻¹ * a⁻¹)) by field_simp; ring, Valuation.map_neg, map_mul]
  exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 (mul_mem hx ha))
theorem branch_point_mem_disc_of_reduction (S : cmC k v Γ y w f y' w') (h : IsSpecialFibrePoint₂ p v W) {μ : unitBallValuationSubring₂ p} (r : f.eval μ = 0) (lW : W.valuation (y - algebraMap (unitBallValuationSubring₂ p) F μ) < 1) {V : ValuationSubring F} (hV : IsPlaceTrivialOnConstants (Qb p) V)
    (lV : V.valuation (y - algebraMap (unitBallValuationSubring₂ p) F μ) < 1) {b c : F} (c1 : c ∈ G.ModelChart (Qb p)⟮y, w⟯ y) (c2 : W.valuation c = 1) (c3 : b * c ∈ G.ModelChart (Qb p)⟮y, w⟯ y) :
    ∃ d : Qb p, V.valuation (b - algebraMap _ F d) < 1 ∧ (W.valuation b < 1 → ‖d‖ < 1) := by
  have hW : ∀ c : unitBallValuationSubring₂ p, algebraMap (unitBallValuationSubring₂ p) F c ∈ W := fun c => h.2.2.1 c.1 c.2
  have hK : ∀ c : Qb p, algebraMap (Qb p) F c ∈ V := fun c => hV.2 _ (isAlgebraic_algebraMap c)
  have m : y ∈ W := by simpa using add_mem ((W.valuation_le_one_iff _).1 lW.le) (hW μ)
  obtain ⟨α, β, rfl⟩ := mem_cmB_of_mem_chart S h m c1
  obtain ⟨α', β', e'⟩ := mem_cmB_of_mem_chart S h m c3
  have w1 := valuation_sub_eval_branch_point_lt_one S.e r W hW lW α β
  have w2 := valuation_sub_eval_branch_point_lt_one S.e r W hW lW α' β'
  have v1 := valuation_sub_eval_branch_point_lt_one S.e r V (fun c => hK c.1) lV α β
  have v2 := valuation_sub_eval_branch_point_lt_one S.e r V (fun c => hK c.1) lV α' β'
  rw [← e'] at w2 v2
  generalize aeval y α + aeval y β * w = γ at *
  generalize α.eval μ = g0 at *
  generalize α'.eval μ = g1 at *
  change W.valuation (γ - algebraMap (Qb p) F g0.1) < 1 at w1
  change W.valuation (b * γ - algebraMap (Qb p) F g1.1) < 1 at w2
  change V.valuation (γ - algebraMap (Qb p) F g0.1) < 1 at v1
  change V.valuation (b * γ - algebraMap (Qb p) F g1.1) < 1 at v2
  have n0 : ‖g0.1‖ = 1 := le_antisymm g0.2 (not_lt.1 fun lt => by
    have := W.valuation.map_add_lt w1 ((valuation_const_lt_one_iff_norm_lt_one_of_Pt h S.hc _).2 lt)
    rw [sub_add_cancel, c2] at this
    exact lt_irrefl _ this)
  have z0 : g0.1 ≠ 0 := fun o => by simp [o] at n0
  have u0 := valuation_algebraMap_eq_one_of_constants_mem V hK z0
  have u1 : V.valuation γ = 1 := (V.valuation.map_eq_of_sub_lt (u0.symm ▸ v1)).trans u0
  have γ0 : γ ≠ 0 := fun o => by simp [o] at u1
  refine ⟨g1.1 / g0.1, ?_, fun lt => ?_⟩
  · have : b - algebraMap (Qb p) F (g1.1 / g0.1) = ((b * γ - algebraMap (Qb p) F g1.1) * algebraMap (Qb p) F g0.1 - algebraMap (Qb p) F g1.1 * (γ - algebraMap (Qb p) F g0.1)) / (γ * algebraMap (Qb p) F g0.1) := by
      have : algebraMap (Qb p) F g0.1 ≠ 0 := by simpa using z0
      rw [map_div₀]
      field_simp
      ring
    rw [this, map_div₀, map_mul V.valuation γ, u0, u1, mul_one, div_one]
    refine V.valuation.map_sub_lt ?_ ?_ <;> rw [map_mul]
    exacts [mul_lt_one_of_lt_of_le v2 u0.le, by rw [mul_comm]; exact mul_lt_one_of_lt_of_le v1 ((V.valuation_le_one_iff _).2 (hK _))]
  · rw [norm_div, n0, div_one, ← valuation_const_lt_one_iff_norm_lt_one_of_Pt h S.hc]
    have := W.valuation.map_sub_lt (show W.valuation (b * γ) < 1 by rw [map_mul, c2, mul_one]; exact lt) w2
    rwa [sub_sub_cancel] at this
end ProPGrothendieck.CurveTowers.W
