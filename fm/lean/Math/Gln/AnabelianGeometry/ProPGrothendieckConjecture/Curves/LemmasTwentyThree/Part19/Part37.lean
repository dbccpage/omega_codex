import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.U.M (tower_mem_fixedField_iff₂)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {w : AbsoluteValue F ℝ} {ε : ℝ} {a b a' b' : F}
def RelativeErrorBound (w : AbsoluteValue F ℝ) (ε : ℝ) (a b : F) : Prop := w (a - b) ≤ ε * w b
theorem RelativeErrorBound.rf (e0 : 0 ≤ ε) (a : F) : RelativeErrorBound w ε a a := by simpa [RelativeErrorBound] using mul_nonneg e0 (w.nonneg a)
variable (na : IsNonarchimedean w) (e1 : ε < 1)
include na
theorem abv_add_pow_prime_pow_sub_le₂ {p : ℕ} (pp : p.Prime) {t : F} (t0 : t ≠ 0) (h : w a ≤ w t) (k : w b ≤ w t) (n : ℕ) : w ((a + b) ^ p ^ n - (a ^ p ^ n + b ^ p ^ n)) ≤ w p * w t ^ p ^ n := by
  have m : ∀ {a}, w a ≤ w t → a / t ∈ integralElementsSubring₂ na := fun h => (map_div₀ w _ _).trans_le (div_le_one_of_le₀ h (w.nonneg _))
  obtain ⟨r, e⟩ : ∃ r : integralElementsSubring₂ na, (a / t + b / t) ^ p ^ n = (a / t) ^ p ^ n + (b / t) ^ p ^ n + p * r.1 := (exists_add_pow_prime_pow_eq pp (⟨_, m h⟩ : integralElementsSubring₂ na) ⟨_, m k⟩ n).elim fun r e => ⟨_, congrArg Subtype.val (by simpa only [mul_assoc] using e)⟩
  rw [← add_div, div_pow, div_pow, div_pow, ← add_div, ← sub_eq_iff_eq_add', ← sub_div, div_eq_iff (pow_ne_zero _ t0)] at e
  rw [e, map_mul, map_mul, map_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (w.nonneg _) r.2) (by positivity)
theorem exists_subfield_closure_near (R : Subfield F) : ∃ C : Subfield F, ∀ a, a ∈ C ↔ ∀ ε > 0, ∃ r ∈ R, RelativeErrorBound w ε r a := by
  letI := w.toNormedField
  refine ⟨R.topologicalClosure, fun a => Metric.mem_closure_iff.trans ⟨fun h ε e => (eq_or_ne a 0).elim (fun o => ⟨a, o ▸ zero_mem _, .rf e.le a⟩) fun o => (h _ (mul_pos e (w.pos o))).imp fun r u => ⟨u.1, (dist_eq_norm' a r ▸ u.2 :).le⟩,
    fun h ε e => (h _ (div_pos e (add_pos_of_nonneg_of_pos (w.nonneg a) one_pos))).imp fun r u => ⟨u.1, (dist_eq_norm' a r).trans_lt (u.2.trans_lt ?_)⟩⟩⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (add_pos_of_nonneg_of_pos (w.nonneg a) one_pos)]; linarith
include e1
theorem RelativeErrorBound.eq (h : RelativeErrorBound w ε a b) : w a = w b := (eq_or_ne b 0).elim (fun o => by simpa [RelativeErrorBound, o] using h) fun o => abv_eq_of_abv_sub_lt₂ na (h.trans_lt (mul_lt_of_lt_one_left (w.pos o) e1))
theorem RelativeErrorBound.sy (h : RelativeErrorBound w ε a b) : RelativeErrorBound w ε b a := by rwa [RelativeErrorBound, w.map_sub, h.eq na e1]
theorem RelativeErrorBound.tr (h : RelativeErrorBound w ε a b) (k : RelativeErrorBound w ε b a') : RelativeErrorBound w ε a a' := by simpa [RelativeErrorBound] using abv_add_le_of_le_of_le na (h.trans_eq (congrArg _ (k.eq na e1))) k
theorem RelativeErrorBound.mul (h : RelativeErrorBound w ε a b) (k : RelativeErrorBound w ε a' b') : RelativeErrorBound w ε (a * a') (b * b') := by
  rw [RelativeErrorBound, show a * a' - b * b' = a * (a' - b') + (a - b) * b' by ring, map_mul]
  exact abv_add_le_of_le_of_le na (by rw [map_mul, h.eq na e1, mul_left_comm]; exact mul_le_mul_of_nonneg_left k (w.nonneg _)) (by rw [map_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h (w.nonneg _))
theorem RelativeErrorBound.inv (h : RelativeErrorBound w ε a b) : RelativeErrorBound w ε a⁻¹ b⁻¹ := by
  obtain rfl | o := eq_or_ne b 0
  · simpa [RelativeErrorBound] using h
  have e := h.eq na e1
  have := w.pos o
  rw [RelativeErrorBound, inv_sub_inv (w.pos_iff.1 (e ▸ this)) o, map_div₀, map_mul, e, w.map_sub, map_inv₀, div_le_iff₀ (by positivity), mul_assoc, inv_mul_cancel_left₀ this.ne']
  exact h
end
theorem adjoin_simple_induction_linear_factors {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {x : F} {R : F → Prop} (hc : ∀ c, R (algebraMap k F c)) (hl : ∀ c, R (x - algebraMap k F c)) (hm : ∀ a b, R a → R b → R (a * b)) (hi : ∀ a, R a → R a⁻¹) : ∀ a ∈ k⟮x⟯, R a := fun a m => by
  have : ∀ r : k[X], R (aeval x r) := fun r => by
    rw [(IsAlgClosed.splits r).eq_prod_roots, map_mul, aeval_C, map_multiset_prod]
    exact hm _ _ (hc _) (Multiset.prod_induction _ _ hm (by simpa using hc 1) (Multiset.forall_mem_map_iff.2 (Multiset.forall_mem_map_iff.2 fun c _ => by simpa using hl c)))
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 m
  exact div_eq_mul_inv (aeval x r) _ ▸ hm _ _ (this r) (hi _ (this s))
theorem adjoin_simple_dense_of_eq_pow_add_eval {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {δ : ℝ} (d0 : 0 < δ) (d1 : δ < 1) {x x' : F} {L : Set F} (g : ∀ c, w x ≤ w (x - algebraMap k F c)) (x1 : w x' ≤ 1)
    (hL : ∀ a ∈ L, ∀ ε > 0, ∃ r ∈ k⟮x⟯, RelativeErrorBound w ε r a) {n : ℕ} {c : F[X]} (hc : ∀ i, c.coeff i ∈ L ∧ w (c.coeff i) ≤ δ * w x) (e : x = x' ^ n + c.eval x') : ∀ a ∈ L, ∀ ε > 0, ∃ r ∈ k⟮x'⟯, RelativeErrorBound w ε r a := by
  have m := mem_adjoin_simple_self k x'
  have st : ∀ ε > 0, (∀ a ∈ L, ∃ r ∈ k⟮x'⟯, RelativeErrorBound w ε r a) → ε ≤ 1 → ∀ a ∈ L, ∃ r ∈ k⟮x'⟯, RelativeErrorBound w (ε * δ) r a := fun ε e0 h e1 a o => by
    have l : ε * δ < 1 := mul_lt_one_of_nonneg_of_lt_one_right e1 d0.le d1
    choose r r1 r2 using fun i => h _ (hc i).1
    have y : RelativeErrorBound w (ε * δ) (x' ^ n + ∑ i ∈ Finset.range (c.natDegree + 1), r i * x' ^ i) x := by
      rw [RelativeErrorBound, congrArg (_ - ·) e, eval_eq_sum_range, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact abv_sum_le_of_forall_le na (by positivity) fun i _ => by
        rw [← sub_mul, map_mul, map_pow, mul_assoc]
        exact (mul_le_of_le_one_right (w.nonneg _) (pow_le_one₀ (w.nonneg _) x1)).trans ((r2 i).trans (mul_le_mul_of_nonneg_left (hc i).2 e0.le))
    obtain ⟨s, s1, s2⟩ := hL a o _ (mul_pos e0 d0)
    exact (adjoin_simple_induction_linear_factors (R := fun a => ∃ r ∈ k⟮x'⟯, RelativeErrorBound w (ε * δ) r a) (fun c => ⟨_, _root_.algebraMap_mem _ c, .rf (by positivity) _⟩) (fun c => ⟨_, sub_mem (add_mem (pow_mem m n) (sum_mem fun i _ => mul_mem (r1 i) (pow_mem m i))) (_root_.algebraMap_mem _ c),
      (congrArg w (sub_sub_sub_cancel_right ..)).trans_le (y.trans (mul_le_mul_of_nonneg_left (g c) (by positivity)))⟩) (fun _ _ ⟨_, u, v⟩ ⟨_, u', v'⟩ => ⟨_, mul_mem u u', v.mul na l v'⟩) (fun _ ⟨_, u, v⟩ => ⟨_, inv_mem u, v.inv na l⟩) s s1).imp
      fun r u => ⟨u.1, u.2.tr na l s2⟩
  intro a o ε e0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e0 d1
  exact ((N.rec (fun a _ => ⟨0, zero_mem _, by simp [RelativeErrorBound]⟩) fun N q => pow_succ δ N ▸ st _ (pow_pos d0 N) q (pow_le_one₀ d0.le d1.le) : ∀ a ∈ L, ∃ r ∈ k⟮x'⟯, RelativeErrorBound w (δ ^ N) r a) a o).imp fun r u => ⟨u.1, u.2.trans (mul_le_mul_of_nonneg_right hN.le (w.nonneg _))⟩
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} (B : Subgroup Y.Q) [Fintype (Y.Q ⧸ B)] {a x : T.KK}
def ruP (a : T.KK) : T.KK[X] := ∏ q : Y.Q ⧸ B, (X - C (T.af q.out a))
def ruN (a : T.KK) : T.KK := ∏ q : Y.Q ⧸ B, T.af q.out a
theorem ruP_monic : (ruP T B a).Monic := monic_prod_X_sub_C _ _
theorem ruP_natDegree_eq_index : (ruP T B a).natDegree = B.index := by rw [ruP, natDegree_finsetProd_X_sub_C_eq_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card]; rfl
theorem ruP_coeff_mem_subring (S : Subring T.KK) (h : ∀ d, T.af d a ∈ S) (i) : (ruP T B a).coeff i ∈ S := by
  rw [show ruP T B a = (∏ q : Y.Q ⧸ B, (X - C ⟨_, h q.out⟩) : S[X]).map S.subtype by simp [ruP, Polynomial.map_prod], coeff_map]; exact Subtype.prop _
variable {T B} (m : a ∈ fx (Qb p) T.af B)
include m
omit [Fintype (Y.Q ⧸ B)] in
theorem action_quotient_out_eq (d : Y.Q) : T.af (d : Y.Q ⧸ B).out a = T.af d a := (QuotientGroup.mk_out_eq_mul B d).elim fun h e => by rw [e, map_mul]; exact congrArg _ (tower_mem_fixedField_iff₂.1 m _ h.2)
omit [Fintype (Y.Q ⧸ B)] in
theorem af_af_out_eq_af_smul_out (d) (q : Y.Q ⧸ B) : T.af d (T.af q.out a) = T.af (d • q).out a := by rw [← MulAction.Quotient.mk_smul_out, action_quotient_out_eq m, smul_eq_mul, map_mul]; rfl
theorem eval_conjugatePolynomial_eq_zero : (ruP T B a).eval a = 0 := by rw [ruP, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ((1 : Y.Q) : Y.Q ⧸ B)) (by simp [action_quotient_out_eq m])
theorem coeff_conjugatePolynomial_mem_fixedField (i) : (ruP T B a).coeff i ∈ fx (Qb p) T.af ⊤ := tower_mem_fixedField_iff₂.2 fun d _ => (coeff_map (T.af d).toRingHom i).symm.trans (congrArg (coeff · i) (by
  rw [ruP, Polynomial.map_prod]; exact Fintype.prod_equiv (MulAction.toPerm d) _ _ fun q => by simp [af_af_out_eq_af_smul_out m]))
theorem ruN_mem_fixedField_top : ruN T B a ∈ fx (Qb p) T.af ⊤ := tower_mem_fixedField_iff₂.2 fun d _ => by rw [ruN, map_prod]; exact Fintype.prod_equiv (MulAction.toPerm d) _ _ (af_af_out_eq_af_smul_out m d)
omit m in
theorem norm_near_pow_index (na : IsNonarchimedean v) {δ} (d0 : 0 ≤ δ) (d1 : δ < 1) (h : ∀ d, RelativeErrorBound v δ (T.af d a) a) : RelativeErrorBound v δ (ruN T B a) (a ^ B.index) := by
  classical
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const, ruN]
  exact Finset.induction_on Finset.univ (.rf d0 _) fun q s n i => by rw [Finset.prod_insert n, Finset.prod_insert n]; exact (h _).mul na d1 i
theorem mem_subfield_of_generator_mem (mx : x ∈ fx (Qb p) T.af B) (st : ∀ d, T.af d x = x → d ∈ B) (S : Subfield T.KK) (hL : ∀ a ∈ fx (Qb p) T.af ⊤, a ∈ S) (hx : x ∈ S) : a ∈ S := by
  classical
  have k : ∀ a ∈ fx (Qb p) T.af B, a * ∏ q : Y.Q ⧸ B, (if q = (1 : Y.Q) then 1 else x - T.af q.out x) ∈ S := fun a m => by
    let g : T.KK[X] := ∑ r : Y.Q ⧸ B, C (T.af r.out a) * ∏ q : Y.Q ⧸ B, if q = r then 1 else X - C (T.af q.out x)
    rw [show a * _ = g.eval x by
      rw [eval_finsetSum, Finset.sum_eq_single ((1 : Y.Q) : Y.Q ⧸ B) (fun r _ n => by rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ ((1 : Y.Q) : Y.Q ⧸ B)) (by simp [n.symm, action_quotient_out_eq mx]), mul_zero]) (by simp)]
      simp [eval_prod, action_quotient_out_eq m, apply_ite (eval x)], eval_eq_sum_range]
    refine sum_mem fun i _ => mul_mem (hL _ (tower_mem_fixedField_iff₂.2 fun d _ => (coeff_map (T.af d).toRingHom i).symm.trans (congrArg (coeff · i) ?_))) (pow_mem hx i)
    rw [Polynomial.map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm d) _ _ fun r => ?_
    rw [Polynomial.map_mul, Polynomial.map_prod, map_C]
    exact congrArg₂ _ (congrArg C (af_af_out_eq_af_smul_out m d r)) (Fintype.prod_equiv (MulAction.toPerm d) _ _ fun q => by by_cases o : q = r <;> simp [o, af_af_out_eq_af_smul_out mx])
  have := div_mem (k a m) (k 1 (one_mem _))
  rwa [one_mul, mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun q _ => by
    split_ifs with o
    exacts [one_ne_zero, sub_ne_zero.2 fun e => o (q.out_eq'.symm.trans (QuotientGroup.eq.2 (by simpa using st _ e.symm)))])] at this
omit m
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
include vc in
theorem abv_prime_lt_one₂ : v p < 1 := by rw [← map_natCast (algebraMap (Qb p) T.KK), vc]; rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']; exact Padic.norm_p_lt_one
include na vc in
theorem val_coeff_ruP_sub_X_pow_add_C_lt_one {C' : ℕ} (ix : B.index = p ^ C') (a1 : v a ≤ 1) (h : ∀ d, v (T.af d a - a) < 1) (e : v (a ^ p ^ C' - x) < 1) (i) : v ((ruP T B a - X ^ p ^ C' + C x).coeff i) < 1 := by
  let O := abvValuationSubring v na
  have z : ∀ y : O, IsLocalRing.residue O y = 0 ↔ v y < 1 := fun y => (IsLocalRing.residue_eq_zero_iff y).trans ((O.valuation_lt_one_iff y).trans (abvValuationSubring_valuation_lt_one_iff na _))
  have : CharP (IsLocalRing.ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.1).2 ((map_natCast (IsLocalRing.residue O) p).symm.trans ((z _).2 (abv_prime_lt_one₂ vc)))
  have c1 : ∀ d, T.af d a ∈ O := fun d => K.absoluteValue_le_of_sub_le na (h d).le a1
  have x1 : x ∈ O := et_int na e ((map_pow ..).trans_le (pow_le_one₀ (v.nonneg _) a1))
  let g : O[X] := ∏ q : Y.Q ⧸ B, (X - C ⟨_, c1 q.out⟩) - X ^ p ^ C' + C ⟨x, x1⟩
  rw [show ruP T B a - _ + _ = g.map O.subtype by simp [g, ruP, Polynomial.map_prod], coeff_map]
  refine (z _).1 ((coeff_map _ i).symm.trans (congrArg (coeff · i) (show _ = 0 from ?_)))
  have r1 : ∀ d, IsLocalRing.residue O ⟨_, c1 d⟩ = IsLocalRing.residue O ⟨a, a1⟩ := fun d => sub_eq_zero.1 ((map_sub ..).symm.trans ((z _).2 (h d)))
  have r2 : IsLocalRing.residue O ⟨a, a1⟩ ^ p ^ C' = IsLocalRing.residue O ⟨x, x1⟩ := sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (z _).2 e)
  simp only [g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_pow, map_X, map_C, r1, Finset.prod_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ix, sub_pow_char_pow, ← map_pow, r2]; ring
omit [Fintype (Y.Q ⧸ B)]
theorem exists_mem_action_eq_on_fixedField {I : Subgroup Y.Q} (h : SubgroupPairCondition₂ I B ⊤) (u) : ∃ d ∈ I, ∀ a ∈ fx (Qb p) T.af B, T.af u a = T.af d a := (h u⁻¹ trivial).elim fun d o =>
  ⟨d⁻¹, inv_mem o.1, fun a m => by rw [← tower_mem_fixedField_iff₂.1 m _ o.2, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left, tower_mem_fixedField_iff₂.1 m _ o.2]⟩
include na in
theorem mem_of_action_eq_self {C' : ℕ} (co : IsRootOfCoordinate B T v x C' a) (rd : ResidueNotPthPower v (fx (Qb p) T.af ⊤) x) (a1 : v a ≤ 1) (h : ∀ d, v (T.af d a - a) < 1) (d) (e : T.af d a = a) : d ∈ B := by
  let H := (MulAction.stabilizer (RingAut T.KK) a).comap T.af
  have le : B ≤ H := tower_mem_fixedField_iff₂.1 co.2.1
  obtain ⟨j, l, ix⟩ := (Nat.dvd_prime_pow hp.1).1 (co.1 ▸ Subgroup.index_dvd_of_le le)
  have : H.FiniteIndex := ⟨ix ▸ pow_ne_zero _ hp.1.ne_zero⟩
  obtain rfl | l := l.eq_or_lt
  · exact Subgroup.relIndex_eq_one.1 (mul_right_cancel₀ this.1 ((Subgroup.relIndex_mul_index le).trans (by rw [co.1, ix, one_mul]))) e
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  let _ := Fintype.ofFinite (Y.Q ⧸ H)
  have n := et_prod na (s := Finset.univ) (f := fun _ : Y.Q ⧸ H => a) fun q _ => ⟨a1, (v.map_sub _ _).trans_lt (h q.out)⟩
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ix] at n
  have p1 : v (a ^ p ^ j) ≤ 1 := (map_pow ..).trans_le (pow_le_one₀ (v.nonneg _) a1)
  refine ((rd.2.2 _ (pow_mem (ruN_mem_fixedField_top (B := H) (tower_mem_fixedField_iff₂.2 fun _ => id)) (p ^ k))).not_gt (et_tr na ((v.map_sub _ _).trans_lt co.2.2) ?_)).elim
  rw [← pow_mul, ← pow_succ, add_assoc, pow_add, pow_mul]
  exact (abv_pow_sub_pow_le_abv_sub na p1 (et_int na n p1) _).trans_lt n
variable (T) (W : ResidueDisc₂ T.KK) (x)
def rimFilter : Filter (AbsoluteValue T.KK ℝ) := (𝓝[<] (1 : ℝ)).bind fun ρ => 𝓟 {w | ∃ ϖ : Qb p, ‖ϖ‖ = ρ ∧ LiesOverCircle T W x ρ w}
variable {T W x}
theorem Ri_iff_eventually_rimFilter {R} : HoldsNearBoundary T W x R ↔ ∀ᶠ w in rimFilter T x W, R w := ⟨fun h => eventually_bind.2 (h.mono fun _ o w ⟨ϖ, a, b⟩ => o ϖ w a b), fun h => (eventually_bind.1 h).mono fun _ o ϖ _ a b => o ⟨ϖ, a, b⟩⟩
theorem val_eq_norm_of_Ck {ϖ : Qb p} {w} (c : LiesOverCircle T W x ‖ϖ‖ w) : w x = ‖ϖ‖ := by simpa using (c.2.1 0).2
theorem eventually_rimFilter_exists_circle : ∀ᶠ w in rimFilter T x W, ∃ ϖ : Qb p, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ LiesOverCircle T W x ‖ϖ‖ w := eventually_bind.2 (mem_of_superset (Ioo_mem_nhdsLT one_pos) fun _ o _ ⟨ϖ, a, b⟩ => ⟨ϖ, norm_pos_iff.1 (a ▸ o.1), a ▸ o.2, a ▸ b⟩)
theorem tendsto_rimFilter_nhdsLT_one : Tendsto (· x) (rimFilter T x W) (𝓝[<] 1) := fun S o => show ∀ᶠ w in rimFilter T x W, w x ∈ S from eventually_bind.2 (mem_of_superset o fun ρ m w ⟨ϖ, a, b⟩ => by subst a; exact (congrArg (· ∈ S) (val_eq_norm_of_Ck b)).mpr m)
theorem eventually_rimFilter_abv_le_mul (r : ∀ ρ > v a, HoldsNearBoundary T W x (· a < ρ)) (h : v a < 1) : ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ᶠ w in rimFilter T x W, w a ≤ δ * w x := mem_of_superset (Ioo_mem_nhdsLT h) fun δ o => by
  obtain ⟨ρ, l, l'⟩ := exists_between o.1
  exact ((Ri_iff_eventually_rimFilter.1 (r ρ l)).and (((tendsto_rimFilter_nhdsLT_one.mono_right nhdsWithin_le_nhds).const_mul δ).eventually_const_lt (by rwa [mul_one]))).mono fun w u => (u.1.trans u.2).le
end ProPGrothendieck.CurveTowers.W
