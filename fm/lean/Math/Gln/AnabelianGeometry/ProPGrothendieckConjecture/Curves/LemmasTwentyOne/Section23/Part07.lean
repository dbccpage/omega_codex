import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k E : Type} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E} (h : IsPlaceTrivialOnConstants k V)
def spG : Subring (E × k) where
  carrier := {q | V.valuation (q.1 - algebraMap k E q.2) < 1}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := fun {a b} i j => by simpa [add_sub_add_comm] using V.valuation.map_add_lt i j
  neg_mem' := fun {a} i => by simpa [← neg_sub', -sub_neg_eq_add] using (V.valuation.map_sub_swap _ _).trans_lt i
  mul_mem' := fun {a b} i j => by
    have c := fun c => (V.valuation_le_one_iff _).2 (h.2 _ (isAlgebraic_algebraMap c))
    show V.valuation (a.1 * b.1 - algebraMap k E (a.2 * b.2)) < 1
    rw [show a.1 * b.1 - algebraMap k E (a.2 * b.2) = (a.1 - algebraMap k E a.2) * (b.1 - algebraMap k E b.2 + algebraMap k E b.2) + (b.1 - algebraMap k E b.2) * algebraMap k E a.2 by rw [map_mul]; ring]
    refine V.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    exacts [mul_lt_one_of_lt_of_le i (V.valuation.map_add_le (le_of_lt j) (c _)), mul_lt_one_of_lt_of_le j (c _)]
theorem algebraMap_mem_specialization (c : k) : (algebraMap k E c, c) ∈ spG h := show V.valuation (_ - _) < 1 by simp
variable {h} {z z' : E} {c c' : k}
theorem inv_mem_specialization (a : (z, c) ∈ spG h) (n : c ≠ 0) : z ≠ 0 ∧ (z⁻¹, c⁻¹) ∈ spG h := by
  have i : V.valuation (z * algebraMap k E c⁻¹ - 1) < 1 := by simpa [n] using (show V.valuation (_ - _) < 1 from mul_mem a (algebraMap_mem_specialization h c⁻¹))
  have z0 : z ≠ 0 := fun o => by simp [o] at i
  have j := V.valuation.map_one_add_of_lt i
  rw [add_sub_cancel] at j
  have : ((z * algebraMap k E c⁻¹)⁻¹, 1) ∈ spG h := show V.valuation (_ - _) < 1 by
    generalize z * algebraMap k E c⁻¹ = g at i j
    rwa [map_one, show g⁻¹ - 1 = -(g - 1) * g⁻¹ by rw [neg_sub, sub_mul, mul_inv_cancel₀ (by rintro rfl; simp at j), one_mul], map_mul, map_inv₀, j, inv_one, mul_one, Valuation.map_neg]
  refine ⟨z0, ?_⟩
  convert mul_mem this (algebraMap_mem_specialization h c⁻¹) using 1
  exact Prod.ext (by have := (map_ne_zero (algebraMap k E)).2 n; simp only [Prod.fst_mul, map_inv₀]; field_simp) (one_mul _).symm
theorem mul_mem_specialization (a : (z, c) ∈ spG h) (b : (z', c') ∈ spG h) : (z * z', c * c') ∈ spG h := mul_mem a b
theorem sub_algebraMap_mem_specialization (a : (z, c) ∈ spG h) (b : k) : (z - algebraMap k E b, c - b) ∈ spG h := sub_mem a (algebraMap_mem_specialization h b)
theorem spG_snd_unique (a : (z, c) ∈ spG h) (b : (z', c') ∈ spG h) (e : z = z') : c = c' := by_contra fun o => (inv_mem_specialization (sub_mem a b) (sub_ne_zero.2 o)).1 (sub_eq_zero.2 e)
theorem prod_mem_specialization {I : Finset ℕ} {f : ℕ → E} {g : ℕ → k} (a : ∀ i ∈ I, (f i, g i) ∈ spG h) : (∏ i ∈ I, f i, ∏ i ∈ I, g i) ∈ spG h := by
  convert prod_mem a using 1
  exact Prod.ext (by simp [Prod.fst_prod]) (by simp [Prod.snd_prod])
theorem addition_formula_mem_specialization (a : (z, c) ∈ spG h) (a' : (z', c') ∈ spG h) (b ξ η : k) (n : c ≠ ξ) : (spX (algebraMap k E b) z z' (algebraMap k E ξ) (algebraMap k E η), spX b c c' ξ η) ∈ spG h ∧
    (cubicAuxiliaryElement (algebraMap k E b) z z' (algebraMap k E ξ) (algebraMap k E η), cubicAuxiliaryElement b c c' ξ η) ∈ spG h := by
  have f : (ph z z' (algebraMap k E ξ) (algebraMap k E η), ph c c' ξ η) ∈ spG h := by
    rw [ph, ph, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_mem (add_mem a' (algebraMap_mem_specialization h η)) (inv_mem_specialization (sub_mem a (algebraMap_mem_specialization h ξ)) (sub_ne_zero.2 n)).2
  have x := sub_mem (sub_mem (pow_mem f 2) a) (add_mem (algebraMap_mem_specialization h ξ) (algebraMap_mem_specialization h b))
  exact ⟨x, sub_mem (neg_mem a') (mul_mem f (sub_mem x a))⟩
theorem div_pow_mul_prod_div_pow_eq {I : Finset ℕ} {X x : ℕ → k} {A : k} (A0 : A ≠ 0) (B : k) (j : ℕ) (e : c * ∏ i ∈ I, X i = (∏ i ∈ I, x i) * c') : c / B ^ j * ∏ i ∈ I, X i / B ^ j = (∏ i ∈ I, x i / B ^ j) * (A / B) ^ j * (c' / A ^ j) := by
  rw [prod_div_distrib, prod_div_distrib, mul_assoc, div_pow, mul_comm (A ^ j / _), div_mul_div_cancel₀ (pow_ne_zero j A0), div_mul_div_comm, div_mul_div_comm, e, mul_comm (B ^ j)]
end
theorem norm_mul_sub_one_le_of_le₂ {K : Type} [NormedField K] [IsUltrametricDist K] {x y : K} {r : ℝ} (r1 : r < 1) (a : ‖x - 1‖ ≤ r) (b : ‖y - 1‖ ≤ r) : ‖x * y - 1‖ ≤ r := by
  rw [show x * y - 1 = x * (y - 1) - (1 - x) by ring]
  exact norm_sub_le_of_both_le (by rwa [norm_mul, norm_eq_one_of_norm_sub_one_lt₇ (a.trans_lt r1), one_mul]) (by rwa [norm_sub_rev])
variable {p : ℕ} [hp : Fact p.Prime]
theorem pow_appr_pow_eq_one_iff_mem_span {ζ : Qb p} {l j : ℕ} (z : IsPrimitiveRoot ζ (p ^ (l + j))) (τ : ℤ_[p]) : (ζ ^ τ.appr (l + j)) ^ p ^ j = 1 ↔ τ ∈ Ideal.span {(p : ℤ_[p]) ^ l} := by
  rw [← pow_mul, z.pow_eq_one_iff_dvd, pow_add, Nat.mul_dvd_mul_iff_right (pow_pos hp.out.pos j), Ideal.mem_span_singleton,
    dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (Nat.le_add_right l j)).trans (Ideal.mem_span_singleton.1 (τ.appr_spec (l + j)))), ← Int.natCast_dvd_natCast]
  simpa using (PadicInt.pow_p_dvd_int_iff l (τ.appr (l + j))).symm
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {U U' : Subgroup Y.Q} {d : Y.Q}
theorem mv_mv_eq_mv_mul (g : Y.Q) (V : ValuationSubring T.KK) : mv T g (mv T d V) = mv T (g * d) V := by rw [mv, mv, mv, map_mul]; rfl
theorem pl_mv₂ {V : ValuationSubring T.KK} (h : IsPlaceTrivialOnConstants (Qb p) V) : IsPlaceTrivialOnConstants (Qb p) (mv T d V) :=
  ⟨fun o => h.1 (top_unique fun z _ => by simpa [mv] using (o.ge trivial : T.af d z ∈ _)), fun z o => h.2 _ (o.algHom (AlgEquiv.ofRingEquiv (f := T.af d) (T.lin.1 d)).symm.toAlgHom)⟩
theorem isOpen_comap_span_prime_pow (c : Continuous t) (a : ℕ) : IsOpen ((Ideal.span {(p : ℤ_[p]) ^ a}).toAddSubgroup.toSubgroup.comap t : Set Y.Q) := by
  convert (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_ne_zero (-a : ℤ) (Nat.cast_ne_zero.2 hp.out.ne_zero))).preimage (continuous_toAdd.comp c) using 1
  exact Set.ext fun _ => (mem_closedBall_zero_iff.trans (PadicInt.norm_le_pow_iff_mem_span_pow _ _)).symm
section
variable (w2 : W2) (ab : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)) (o' : IsOpen (U' : Set Y.Q)) (k' : t.ker ⊓ t'.ker ≤ U')
include w2 ab ok o' k'
theorem action_eq_translation_formula (n : d ∉ U') {ξ η} (h : ξ = e.u U' (mv T d e.O)) (h' : η = e.w U' (mv T d e.O)) : ¬ PlaceRelationOverLayer T U' e.O (mv T d e.O) ∧ LiesOnCubicCurve (e.f U') ξ η ∧ e.u U' (mv T d⁻¹ e.O) = ξ ∧ e.w U' (mv T d⁻¹ e.O) = -η ∧
    T.af d (e.x U') = spX (algebraMap _ _ (e.f U').b) (e.x U') (e.y U') (algebraMap _ _ ξ) (algebraMap _ _ η) ∧ T.af d (e.y U') = cubicAuxiliaryElement (algebraMap _ _ (e.f U').b) (e.x U') (e.y U') (algebraMap _ _ ξ) (algebraMap _ _ η) := by
  subst h h'
  obtain ⟨a, -, b⟩ := w2 p Y T t t' e ab ok ⟨U', o'⟩ k'
  have c := mt ((b d).1 _ ok.1).1.1 n
  obtain ⟨b1, b2, b3, b4⟩ := (b d).2 n _ rfl
  rw [El.φ, if_neg c] at b3 b4
  rw [map_add] at b3
  exact ⟨c, (a _ _).2 ⟨_, pl_mv₂ ok.1, c, rfl, rfl⟩, b1, b2, b3, b4.trans (by rw [b3]; rfl)⟩
theorem prod_addX_sub_eq_prod_mul_sub (w3 : W3) {n : ℕ} (hd : ∀ i, d ^ i ∈ U' ↔ n + 1 ∣ i) (eU : U = U' ⊔ Subgroup.zpowers d) {ξ η : ℕ → Qb p} (h : ∀ i ∈ Ico 1 (n + 1), ξ i = e.u U' (mv T (d ^ i) e.O) ∧ η i = e.w U' (mv T (d ^ i) e.O))
    {V} (a : IsPlaceTrivialOnConstants (Qb p) V) (b : ¬ PlaceRelationOverLayer T U e.O V) : LiesOnCubicCurve (e.f U') (e.u U' V) (e.w U' V) ∧ (∀ i ∈ Ico 1 (n + 1), e.u U' V ≠ ξ i) ∧
      e.w U' V * ∏ i ∈ Ico 1 (n + 1), cubicAuxiliaryElement (e.f U').b (e.u U' V) (e.w U' V) (ξ i) (η i) = (∏ i ∈ Ico 1 (n + 1), η i) * e.w U V ∧ ∀ V', IsPlaceTrivialOnConstants (Qb p) V' → ¬ PlaceRelationOverLayer T U e.O V' →
      (e.u U' V - e.u U' V') * ∏ i ∈ Ico 1 (n + 1), (spX (e.f U').b (e.u U' V) (e.w U' V) (ξ i) (η i) - e.u U' V') = (∏ i ∈ Ico 1 (n + 1), (ξ i - e.u U' V')) * (e.u U V - e.u U V') := by
  have le : U' ≤ U := le_sup_left.trans eU.ge
  have dU : d ∈ U := eU.ge (Subgroup.mem_sup_right (Subgroup.mem_zpowers d))
  have b' : ¬ PlaceRelationOverLayer T U' e.O V := fun ⟨g, m, q⟩ => b ⟨g, le m, q⟩
  have ni : ∀ i ∈ Ico 1 (n + 1), d ^ i ∉ U' := fun i m q => (mem_Ico.1 m).2.not_ge (Nat.le_of_dvd (mem_Ico.1 m).1 ((hd i).1 q))
  have tr := fun i m => action_eq_translation_formula w2 ab ok o' k' (ni i m) (h i m).1 (h i m).2
  obtain ⟨c1, c2, -⟩ := w2 p Y T t t' e ab ok ⟨U', o'⟩ k'
  have on : LiesOnCubicCurve (e.f U') (e.u U' V) (e.w U' V) := (c1 _ _).2 ⟨V, a, b', rfl, rfl⟩
  have ne : ∀ i ∈ Ico 1 (n + 1), e.u U' V ≠ ξ i := fun i m q => by
    have no : ∀ g ∈ U, g ∉ U' → e.u U' (mv T g e.O) = e.u U' V → e.w U' (mv T g e.O) ≠ e.w U' V := fun g j j' x y =>
      let ⟨g', m', q'⟩ := (c2 _ V (pl_mv₂ ok.1) a (action_eq_translation_formula w2 ab ok o' k' j' rfl rfl).1 b').2 ⟨x, y⟩
      b ⟨g' * g, mul_mem (le m') j, (mv_mv_eq_mv_mul g' e.O).symm.trans q'⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show e.w U' V ^ 2 = η i ^ 2 by rw [sq_eq_cubic_of_onCubic on, sq_eq_cubic_of_onCubic (tr i m).2.1, q]) with y | y
    · exact no _ (pow_mem dU i) (ni i m) (q.trans (h i m).1).symm (y.trans (h i m).2).symm
    · exact no _ (inv_mem (pow_mem dU i)) (mt inv_mem_iff.1 (ni i m)) ((tr i m).2.2.1.trans q.symm) ((tr i m).2.2.2.1.trans y.symm)
  obtain ⟨x1, y1⟩ : (e.x U', e.u U' V) ∈ spG a ∧ (e.y U', e.w U' V) ∈ spG a := (ok.2.2 ⟨U', o'⟩ k').2.2.2.2.2 V a b'
  obtain ⟨x2, y2⟩ : (e.x U, e.u U V) ∈ spG a ∧ (e.y U, e.w U V) ∈ spG a := (ok.2.2 ⟨U, Subgroup.isOpen_mono le o'⟩ (k'.trans le)).2.2.2.2.2 V a b
  have ev := fun i m => addition_formula_mem_specialization x1 y1 (e.f U').b _ (η i) (ne i m)
  obtain ⟨-, p1, p2⟩ := w3 p Y T t t' e ab ok ⟨U', o'⟩ k' d (n + 1) U n.succ_ne_zero hd eU
  have sp : ∀ (z c : T.KK) (X : ℕ → T.KK), (∀ i ∈ Ico 1 (n + 1), T.af (d ^ i) z = X i) → (z - c) * ∏ i ∈ Ico 1 (n + 1), (X i - c) = ∏ i ∈ range (n + 1), (T.af (d ^ i) z - c) := fun z c X q => by
    rw [range_eq_Ico, prod_eq_prod_Ico_succ_bot n.succ_pos, pow_zero, map_one, RingAut.one_apply]
    exact congrArg _ (prod_congr rfl fun i m => by rw [q i m])
  refine ⟨on, ne, spG_snd_unique (mul_mem_specialization y1 (prod_mem_specialization fun i m => (ev i m).2)) (mul_mem_specialization (algebraMap_mem_specialization a _) y2) ?_, fun V' a' c' =>
    spG_snd_unique (mul_mem_specialization (sub_algebraMap_mem_specialization x1 _) (prod_mem_specialization fun i m => sub_algebraMap_mem_specialization (ev i m).1 _)) (mul_mem_specialization (algebraMap_mem_specialization a _) (sub_algebraMap_mem_specialization x2 _)) ?_⟩
  · have := sp _ 0 _ fun i m => (tr i m).2.2.2.2.2
    simp only [sub_zero] at this
    exact this.trans (p1.trans ((Algebra.smul_def _ _).trans (congrArg (algebraMap _ _ · * e.y U) (prod_congr rfl fun i m => (h i m).2.symm))))
  exact (sp _ _ _ fun i m => (tr i m).2.2.2.2.1).trans (((p2 V' a').2 c').trans ((Algebra.smul_def _ _).trans
    (congrArg (algebraMap _ _ · * (e.x U - algebraMap _ _ (e.u U V'))) (prod_congr rfl fun i m => congrArg (· - e.u U' V') (h i m).1.symm))))
end
theorem exists_kummer_root_lv_succ (lu : ProPGrothendieck.CurveTowers.T.K.SmoothLayersFormModPower) {v : AbsoluteValue T.KK ℝ} {ζ α : ℕ → Qb p} (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
    (na : TendsToPeriod t e v ζ α) (a k : ℕ) : ‖α a / (p * α (a + 1)) - 1‖ ≤ (p : ℝ)⁻¹ ∧ ∃ y ≠ 0, v (e.D y / y - algebraMap _ _ (α (a + 1))) * p ≤ ‖α (a + 1)‖ ∧
      ∀ d ∈ TowerLevelSubgroup t t' a k, ∃ z : Qb p, z ^ p = 1 ∧ T.af d y = z • y ∧ (d ∈ TowerLevelSubgroup t t' (a + 1) k ↔ z = 1) := by
  obtain ⟨⟨s, S⟩, a0, h⟩ := na
  obtain ⟨m, m1, m2, m3⟩ := ((eventually_ge_atTop (a + 1)).and ((h a).2.2.and (h (a + 1)).2.2)).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le m1
  obtain ⟨y, hy⟩ := ((lu p Y T v e.D ζ ⊤ s hv hc hζ S).2.2.2 _ (a + 1 + j) (h a).2.1).1
  replace m2 := (m2 y hy).le
  replace m3 := (m3 y hy).le
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.pos
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have n0 := norm_pos_iff.2 a0
  have A0 : α (a + 1) ≠ 0 := norm_pos_iff.1 (by rw [(h _).1]; positivity)
  refine ⟨?_, y ^ p ^ j, pow_ne_zero _ hy.1, ?_, fun d o => ⟨(ζ (a + 1 + j) ^ (t d).toAdd.appr (a + 1 + j)) ^ p ^ j, ?_, by rw [map_pow, hy.2 ⟨d, trivial⟩, _root_.smul_pow]; rfl,
    (and_iff_left o.2).trans (pow_appr_pow_eq_one_iff_mem_span (hζ _).1 _).symm⟩⟩
  · have := (s0_sub hv _ _).trans (max_le (m3.trans (div_le_div_of_nonneg_left n0.le (by positivity) (pow_le_pow_right₀ p1 (a + 1).le_succ))) m2)
    rw [sub_sub_sub_cancel_left, ← map_sub, hc] at this
    rw [show α a / (p * α (a + 1)) - 1 = (p ^ a * α a - p ^ (a + 1) * α (a + 1)) / (p ^ (a + 1) * α (a + 1)) by field_simp; ring, norm_div, norm_mul, norm_pow, C.norm_natCast_prime_eq_inv₂, (h _).1,
      show (p : ℝ)⁻¹ ^ (a + 1) * (‖α 0‖ * p ^ (a + 1)) = ‖α 0‖ by rw [inv_pow]; field_simp, div_le_iff₀ n0, inv_mul_eq_div]
    exact this.trans (div_le_div_of_nonneg_left n0.le (by positivity) (le_self_pow₀ p1 a.succ_ne_zero))
  · have y0 := hy.1
    rw [show (p : T.KK) ^ (a + 1 + j) * e.D y / y - algebraMap (Qb p) _ (p ^ (a + 1) * α (a + 1)) = algebraMap (Qb p) _ (p ^ (a + 1)) * (e.D (y ^ p ^ j) / y ^ p ^ j - algebraMap _ _ (α (a + 1))) by
      rw [e.D.leibniz_pow, ← pow_sub_one_mul (pow_ne_zero j hp.out.ne_zero) y]
      simp only [map_mul, map_pow, map_natCast, nsmul_eq_mul, smul_eq_mul, Nat.cast_pow]
      field_simp
      ring, map_mul, hc, norm_pow, C.norm_natCast_prime_eq_inv₂, inv_pow, inv_mul_le_iff₀ (by positivity), pow_succ _ (a + 1), ← mul_div_assoc, mul_div_mul_left _ _ (by positivity), le_div_iff₀ (by positivity)] at m3
    rw [(h _).1]
    exact m3.trans (le_mul_of_one_le_right n0.le (one_le_pow₀ p1))
  rw [← pow_mul, ← pow_succ, add_assoc, add_comm 1 j]
  exact (pow_appr_pow_eq_one_iff_mem_span (hζ _).1 _).2 o.1
theorem exists_real_constants_pow_le_two (q : ℕ) : ∃ β > (1 : ℝ), ∃ τ ≥ (0 : ℝ), (β ^ (2 * (q - 1) + 8)) ^ q ≤ 2 ∧ (q - 1 ≠ 0 → τ ^ (q - 1) = q) := by
  have b := Real.one_lt_rpow one_lt_two (inv_pos.2 (Nat.cast_pos.2 ((2 * (q - 1) + 8) * q).succ_pos))
  refine ⟨_, b, _, Real.rpow_nonneg q.cast_nonneg _, ?_, Real.rpow_inv_natCast_pow q.cast_nonneg⟩
  rw [← pow_mul]
  exact (pow_le_pow_right₀ b.le (Nat.le_succ _)).trans_eq (Real.rpow_inv_natCast_pow zero_le_two (Nat.succ_ne_zero _))
theorem oneStepIsFrobenius_of (lu : ProPGrothendieck.CurveTowers.T.K.SmoothLayersFormModPower) (sz : SizesInStep) (sw : BestShiftCoordinate) (w2 : W2) (w3 : W3) (fs : SmallTranslationNearOrigin) : OneStepIsFrobenius := by
  intro q
  obtain ⟨β, β1, τ, τ0, c1, c2⟩ := exists_real_constants_pow_le_two q
  refine ⟨β, β1, β ^ (2 * (q - 1) + 8) / τ, ?_⟩
  rintro p hp Y T t t' e ab ok v ζ hv hc hζ rfl
  have p2 := Y.odd
  obtain ⟨n, hn, n2⟩ : ∃ n, p = n + 1 ∧ 2 ≤ n := ⟨p - 1, by have := hp.out.two_le; omega⟩
  have en : p - 1 = n := by omega
  rw [en] at c1 c2 ⊢
  replace c2 := c2 (by omega)
  have p3 : (2 : ℝ) < p := by exact_mod_cast (by omega : 2 < p)
  have τ1 : 1 < τ := not_le.1 fun o => by have := pow_le_one₀ (n := n) τ0 o; linarith
  have τp : τ < p := c2 ▸ lt_self_pow₀ τ1 n2
  replace τ0 := one_pos.trans τ1
  have zn : ∀ z : Qb p, IsPrimitiveRoot z p → ‖z - 1‖ * τ = 1 := fun z o => (pow_eq_one_iff_of_nonneg (by positivity) (by omega : n ≠ 0)).1 (by
    rw [mul_pow, c2, ← en, ← C.norm_prime_eq_norm_primitiveRoot_sub_one_pow o, C.norm_natCast_prime_eq_inv₂, inv_mul_cancel₀ (by positivity)])
  have z1 := zn _ (pow_one p ▸ (hζ 1).1)
  have z2 : ‖ζ 2 - 1‖ ≤ 1 := norm_sub_le_of_both_le ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero 2 hp.out.ne_zero)).1 (by rw [← norm_pow, (hζ 2).1.pow_eq_one, norm_one])).le norm_one.le
  have pτ : (p : ℝ)⁻¹ < τ⁻¹ := inv_strictAnti₀ τ0 τp
  have pβ : ∀ j, (p : ℝ)⁻¹ ≤ β ^ j / τ := fun j => pτ.le.trans (by rw [← one_div]; exact div_le_div_of_nonneg_right (one_le_pow₀ β1.le) τ0.le)
  have C2 : β ^ (2 * n + 8) / τ < ‖ζ 2 - 1‖ := lt_of_pow_lt_pow_left₀ p (norm_nonneg _) (by
    have : ‖(ζ 2 - 1 + 1) ^ p - (ζ 2 - 1) ^ p - 1 ^ p‖ ≤ 1 * ‖(p : Qb p)‖ := s0_add_pow (v := NormedField.toAbsoluteValue (Qb p)) (PadicAlgCl.isNonarchimedean p) _ _ (pow_le_one₀ (AbsoluteValue.nonneg _ _) z2) (by simp)
    rw [sub_add_cancel, (hζ 1).2, one_pow, one_mul, C.norm_natCast_prime_eq_inv₂] at this
    replace this := sp_eq (this.trans_lt (pτ.trans_eq (eq_inv_of_mul_eq_one_left z1).symm))
    rw [sub_sub_sub_cancel_right, sub_sub_cancel] at this
    rw [← norm_pow, this, eq_inv_of_mul_eq_one_left z1, div_pow, div_lt_iff₀ (by positivity), show τ ^ p = τ * p by rw [← c2, ← pow_succ', ← hn], inv_mul_cancel_left₀ τ0.ne']
    exact c1.trans_lt p3)
  have C1 := C2.trans_le z2
  have ε1 : β / τ < 1 := (div_le_div_of_nonneg_right (le_self_pow₀ β1.le (by omega)) τ0.le).trans_lt C1
  have βτ := (div_lt_one τ0).1 ε1
  refine ⟨pβ _, C2, ?_⟩
  rintro α k a s _ _ na S l rfl rfl
  obtain ⟨γ1, y, y0, lA, K⟩ := exists_kummer_root_lv_succ (t' := t') lu hv hc hζ na a k
  obtain ⟨A0, A1, eA⟩ : α a ≠ 0 ∧ α (a + 1) ≠ 0 ∧ ‖α (a + 1)‖ = p * ‖α a‖ := by
    have := norm_pos_iff.2 na.2.1
    exact ⟨norm_pos_iff.1 (by rw [(na.2.2 _).1]; positivity), norm_pos_iff.1 (by rw [(na.2.2 _).1]; positivity), by rw [(na.2.2 _).1, (na.2.2 a).1]; ring⟩
  have o' : IsOpen (TowerLevelSubgroup t t' (a + 1) k : Set Y.Q) := (isOpen_comap_span_prime_pow ab.2.1 _).inter (isOpen_comap_span_prime_pow ab.2.2.1 _)
  have k' : t.ker ⊓ t'.ker ≤ TowerLevelSubgroup t t' (a + 1) k := inf_le_inf (Subgroup.ker_le_comap _ _) (Subgroup.ker_le_comap _ _)
  have le : TowerLevelSubgroup t t' (a + 1) k ≤ TowerLevelSubgroup t t' a k := fun d m => ⟨Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ a.le_succ) m.1, m.2⟩
  have nm : (TowerLevelSubgroup t t' (a + 1) k).Normal := by unfold TowerLevelSubgroup; infer_instance
  obtain ⟨d, d1, d2⟩ : ∃ d ∈ TowerLevelSubgroup t t' a k, d ∉ TowerLevelSubgroup t t' (a + 1) k := by
    obtain ⟨d, o⟩ := ab.2.2.2.1 (ofAdd (p ^ a), 1)
    obtain ⟨o1, o2⟩ : t d = ofAdd ((p : ℤ_[p]) ^ a) ∧ t' d = 1 := Prod.ext_iff.1 o
    refine ⟨d, ⟨show (t d).toAdd ∈ Ideal.span {(p : ℤ_[p]) ^ a} by rw [o1]; exact Ideal.mem_span_singleton_self _, Subgroup.ker_le_comap _ _ o2⟩, fun m => ?_⟩
    have := Ideal.mem_span_singleton.1 (show (t d).toAdd ∈ Ideal.span _ from m.1)
    rw [o1, toAdd_ofAdd, pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit] at this
    omega
  simp only [us, ws]
  generalize TowerLevelSubgroup t t' (a + 1) k = U' at *
  generalize TowerLevelSubgroup t t' a k = U at *
  generalize α (a + 1) = A' at *
  generalize α a = A at *
  have a0 := norm_pos_iff.2 A0
  have a1 := norm_pos_iff.2 A1
  replace K : ∀ g ∈ U, (∃ z : Qb p, T.af g y = z • y) ∧ ∀ z : Qb p, T.af g y = z • y → z ^ p = 1 ∧ (g ∈ U' ↔ z = 1) ∧ (g ∉ U' → IsPrimitiveRoot z p) := fun g m => by
    obtain ⟨z, a, b, c⟩ := K g m
    refine ⟨⟨z, b⟩, fun z' o => ?_⟩
    obtain rfl := smul_left_injective _ y0 (b.symm.trans o)
    exact ⟨a, c, fun o => by simpa only [orderOf_eq_prime a (mt c.2 o)] using IsPrimitiveRoot.orderOf z⟩
  have mu : ∀ {g g' : Y.Q} {z z' : Qb p}, T.af g y = z • y → T.af g' y = z' • y → T.af (g * g') y = (z * z') • y := fun a b => by rw [map_mul, RingAut.mul_apply, b, fieldAction_smul, a, smul_smul, mul_comm]
  have iv : ∀ {g : Y.Q} {z : Qb p}, z ≠ 0 → T.af g y = z • y → T.af g⁻¹ y = z⁻¹ • y := fun {g z} o a => (T.af g).injective (by
    rw [fieldAction_smul, a, inv_smul_smul₀ o, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply])
  obtain ⟨z, ez⟩ := (K d d1).1
  have pz := ((K d d1).2 z ez).2.2 d2
  have pw : ∀ i, T.af (d ^ i) y = z ^ i • y := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_succ]; exact mu ih ez
  have hd : ∀ i, d ^ i ∈ U' ↔ n + 1 ∣ i := fun i => ((K _ (pow_mem d1 i)).2 _ (pw i)).2.1.trans (hn ▸ pz.pow_eq_one_iff_dvd i)
  have eU : U = U' ⊔ Subgroup.zpowers d := le_antisymm (fun g m => by
    obtain ⟨x, ex⟩ := (K g m).1
    obtain ⟨j, -, rfl⟩ := pz.eq_pow_of_pow_eq_one ((K g m).2 x ex).1
    have o := pow_ne_zero j (pz.ne_zero hp.out.ne_zero)
    rw [← inv_mul_cancel_right g (d ^ j)]
    exact mul_mem (Subgroup.mem_sup_left (((K _ (mul_mem m (inv_mem (pow_mem d1 j)))).2 _ (mu ex (iv o (pw j)))).2.1.2 (mul_inv_cancel₀ o))) (Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers d j)))
    (sup_le le (Subgroup.zpowers_le.2 d1))
  have eL := (adjoin_eigenvector_eq_fixedField T o' (Subgroup.normalizer_eq_top U' ▸ trivial) ((hd p).2 hn.symm.dvd) pz ((tower_mem_fixedField_iff T _ _).2 fun g m => ((K g (le m)).1.elim fun x o => by
    rw [o, ((K g (le m)).2 x o).2.1.1 m, one_smul])) y0 ez).symm
  rw [sup_comm, ← eU] at eL
  have er : p * v (e.D s) / ‖A'‖ = v (e.D s) / ‖A‖ := by rw [eA, mul_div_mul_left _ _ (by positivity)]
  have st := fun g (m : g ∈ U) (o : g ∉ U') x (ex : T.af g y = x • y) => abs_aut_sub_sub_smul_deriv_le p2 hv hc sz (AlgEquiv.ofRingEquiv (f := T.af g) fun c => (tower_mem_fixedField_iff T _ _).1 c.2 g m) ex S (((K g m).2 x ex).2.2 o) y0
    ((tower_mem_fixedField_iff T _ _).2 fun g m => (K g m).1.elim fun x o => by rw [map_pow, o, _root_.smul_pow, ((K g m).2 x o).1, one_smul]) eL A1 β1.le βτ τp.le (zn _ (((K g m).2 x ex).2.2 o))
    ((mul_le_mul_of_nonneg_left τp.le (v.nonneg _)).trans lA) (by rwa [er, div_pow, div_le_iff₀ (by positivity)])
  obtain ⟨s', S'⟩ := (st d d1 d2 z ez).1
  obtain ⟨r1, r2, r3, -⟩ := (st d d1 d2 z ez).2 s' _ S' rfl
  obtain ⟨ad', on', -, e0', -⟩ := ok.2.2 ⟨U', o'⟩ k'
  obtain ⟨ad, on, -, e0, eE, -⟩ := ok.2.2 ⟨U, Subgroup.isOpen_mono le o'⟩ (k'.trans le)
  have sc : ∀ {B x : Qb p} {r : ℝ}, B ≠ 0 → (r / ‖B‖) ^ 2 ≤ β → ‖x‖ ≤ r ^ 2 → ‖x / B ^ 2‖ ≤ β := fun o i j => by
    rw [norm_div, norm_pow]; exact (div_le_div_of_nonneg_right j (by positivity)).trans (by rwa [← div_pow])
  have FS : ∀ g ∈ U, g ∉ U' → ∀ x, T.af g y = x • y → ‖e.u U' (mv T g e.O) / A' ^ 2 * (x - 1) ^ 2 - 1‖ ≤ β / τ ∧ ‖e.w U' (mv T g e.O) / A' ^ 3 * (x - 1) ^ 3 - 1‖ ≤ β / τ := fun g m o x ex => by
    have px := ((K g m).2 x ex).2.2 o
    have x1 := eq_inv_of_mul_eq_one_left (zn x px)
    have x0 := px.ne_zero hp.out.ne_zero
    obtain ⟨-, t1, t2, t3, t4, -⟩ := action_eq_translation_formula w2 ab ok o' k' o rfl rfl
    have b : ∀ {r c : ℝ}, 0 ≤ c → r * τ ^ 2 ≤ β * c → r ≤ β / τ * ‖(x - 1) / A'‖ * (v (e.D s') * c) := fun {r c} i j => by
      rw [norm_div, x1, show β / τ * (τ⁻¹ / ‖A'‖) * (v (e.D s') * c) = v (e.D s') / ‖A'‖ * (β * c) / τ ^ 2 by field_simp, le_div_iff₀ (by positivity)]
      exact j.trans (le_mul_of_one_le_left (by positivity) r2)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow]
    refine norm_mul_sq_sub_one_and_mul_cube_sub_one_le p2 hv hc sw rfl S' on' rfl ad' fs t1 (div_ne_zero (sub_ne_zero.2 (px.ne_one hp.out.one_lt)) A1) ε1 ?_ fun i => ?_
    · rw [norm_div, x1, div_mul_eq_mul_div, mul_div_assoc, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((le_self_pow₀ r2 two_ne_zero).trans r3) τ0.le
    obtain rfl | rfl := Int.units_eq_one_or i
    · rw [one_smul, one_smul]
      exact ⟨(AlgEquiv.ofRingEquiv (f := T.af g) (T.lin.1 g)).toAlgHom, t4, fun c j => b (v.nonneg c) (((st g m o x ex).2 s' _ S' rfl).2.2.2 _ (by simp) c j)⟩
    rw [Units.neg_smul, Units.neg_smul, one_smul, one_smul, ← neg_div]
    refine ⟨(AlgEquiv.ofRingEquiv (f := T.af g⁻¹) (T.lin.1 _)).toAlgHom, (action_eq_translation_formula w2 ab ok o' k' (mt inv_mem_iff.1 o) t2.symm t3.symm).2.2.2.2.1, fun c j =>
      b (v.nonneg c) (((st _ (inv_mem m) (mt inv_mem_iff.1 o) _ (iv x0 ex)).2 s' _ S' rfl).2.2.2 _ ?_ c j)⟩
    rw [show x⁻¹ - 1 - -(x - 1) = -((x - 1) * (x⁻¹ - 1)) by field_simp; ring, norm_neg, norm_mul, sq, mul_mul_mul_comm, zn x px, zn _ px.inv, one_mul]
  have nr : ∀ {c x : Qb p} {j : ℕ}, IsPrimitiveRoot x p → ‖c * (x - 1) ^ j - 1‖ ≤ β / τ → ‖c‖ = τ ^ j := fun {c x j} i o => by
    have := norm_eq_one_of_norm_sub_one_lt₇ (o.trans_lt ε1)
    rw [norm_mul, norm_pow, eq_inv_of_mul_eq_one_left (zn x i), inv_pow] at this
    exact (mul_inv_eq_one₀ (by positivity)).1 this
  refine ⟨⟨s', S', r1.trans er⟩, fun i => ?_, fun g m o => ?_, fun V i j => ?_⟩
  · obtain ⟨c, h⟩ := absoluteValue_bounds_le_derivation_sq p2 hv hc sw rfl S on rfl ad
    refine sc A0 (r := v (e.D s)) (by rwa [div_pow, div_le_iff₀ (by positivity)]) ?_
    fin_cases i
    exacts [(congrArg norm e0).trans_le (by rw [norm_zero]; positivity), (h _ rfl).2.2.2.2.2.1, (h _ rfl).2.2.2.2.2.2]
  · obtain ⟨x, ex⟩ := (K g m).1
    rw [nr (((K g m).2 x ex).2.2 o) (FS g m o x ex).1, ← mul_pow, mul_comm, z1, one_pow]
  obtain ⟨c, h⟩ := absoluteValue_bounds_le_derivation_sq p2 hv hc sw rfl S' on' rfl ad'
  have b1 := sc A1 r3 (h _ rfl).2.2.2.2.2.1
  have b2 := sc A1 r3 (h _ rfl).2.2.2.2.2.2
  have ni : ∀ i ∈ Ico 1 (n + 1), d ^ i ∉ U' := fun i m q => (mem_Ico.1 m).2.not_ge (Nat.le_of_dvd (mem_Ico.1 m).1 ((hd i).1 q))
  have fi := fun i m => FS _ (pow_mem d1 i) (ni i m) _ (pw i)
  have pi := fun i m => ((K _ (pow_mem d1 i)).2 _ (pw i)).2.2 (ni i m)
  have tr := fun i m => action_eq_translation_formula w2 ab ok o' k' (ni i m) rfl rfl
  have cu : ∀ {x y : Qb p}, LiesOnCubicCurve (e.f U') x y → (y / A' ^ 3) ^ 2 = (x / A' ^ 2) ^ 3 + (e.f U').b / A' ^ 2 * (x / A' ^ 2) ^ 2 + (e.f U').c / A' ^ 4 * (x / A' ^ 2) := fun o => by
    rw [div_pow, sq_eq_cubic_of_onCubic o, show (e.f U').d = 0 from rfl]; field_simp; ring
  have ka : ∀ (x : ℕ → Qb p) j, (∀ i ∈ Ico 1 (n + 1), ‖x i * (z ^ i - 1) ^ j - 1‖ ≤ β / τ) → ‖(∏ i ∈ Ico 1 (n + 1), x i) * (A / A') ^ j - 1‖ ≤ β / τ := fun x j o => by
    have pr := (hn ▸ pz : IsPrimitiveRoot z (n + 1)).prod_pow_sub_one_eq_order
    rw [Even.neg_one_pow (en ▸ hp.out.even_sub_one p2), one_mul, range_eq_Ico, prod_Ico_add' (fun i => z ^ i - 1), ← Nat.cast_succ, show ((n.succ : ℕ) : Qb p) = p from congrArg _ hn.symm] at pr
    have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    rw [show A / A' = (∏ i ∈ Ico 1 (n + 1), (z ^ i - 1)) * (A / (p * A')) by rw [pr]; field_simp, mul_pow, ← mul_assoc, ← prod_pow, ← prod_mul_distrib]
    exact norm_mul_sub_one_le_of_le₂ ε1 (by simpa using norm_prod_sub_pow_card_le le_rfl (by positivity) ε1.le norm_one.le o)
      (by simpa [div_pow] using norm_prod_sub_pow_card_le (I := range j) le_rfl (by positivity) ε1.le norm_one.le fun _ _ => γ1.trans (pow_one β ▸ pβ 1))
  have fin := coordinate_estimates_at_points (fun V => IsPlaceTrivialOnConstants (Qb p) V ∧ ¬ PlaceRelationOverLayer T U e.O V) (u' := fun V => e.u U' V / A' ^ 2) (w' := fun V => e.w U' V / A' ^ 3) (u := fun V => e.u U V / A ^ 2) (w := fun V => e.w U V / A ^ 3) (o := e.E 0)
    (Nat.card_Ico 1 (n + 1)) (by omega) β1.le τ0 rfl C1 (b := (e.f U').b / A' ^ 2) (c := (e.f U').c / A' ^ 4) (by rw [El.f, sub_div, neg_div]; exact norm_sub_le_of_both_le (by rwa [norm_neg]) b2)
    (by rw [El.f, show A' ^ 4 = A' ^ 2 * A' ^ 2 by ring, mul_div_mul_comm, norm_mul, sq β]; exact mul_le_mul b1 b2 (norm_nonneg _) (by positivity))
    (fun i m => ⟨nr (pi i m) (fi i m).1, nr (pi i m) (fi i m).2, cu (tr i m).2.1⟩) (ka _ 2 fun i m => (fi i m).1) (ka _ 3 fun i m => (fi i m).2) (eE 0)
    (div_eq_zero_iff.2 (.inl e0')) (div_eq_zero_iff.2 (.inl e0)) (fun V h => by
      obtain ⟨q1, q2, q3, q4⟩ := prod_addX_sub_eq_prod_mul_sub w2 ab ok o' k' w3 hd eU (fun _ _ => ⟨rfl, rfl⟩) h.1 h.2
      refine ⟨fun i m o => q2 i m ((div_left_inj' (pow_ne_zero 2 A1)).1 o), cu q1, ?_, fun V' h' x o => ?_⟩
      · rw [prod_congr rfl fun i m => (addition_formula_scaling A' A1 (q2 i m)).2]
        exact div_pow_mul_prod_div_pow_eq A0 A' 3 q3
      obtain ⟨η, rfl, q⟩ : ∃ η : ℕ → Qb p, (x = fun i => η i / A' ^ 3) ∧ (e.u U' V - e.u U' V') * ∏ i ∈ Ico 1 (n + 1), (spX (e.f U').b (e.u U' V) (e.w U' V) (e.u U' (mv T (d ^ i) e.O)) (η i) - e.u U' V') =
          (∏ i ∈ Ico 1 (n + 1), (e.u U' (mv T (d ^ i) e.O) - e.u U' V')) * (e.u U V - e.u U V') := o.elim (fun o => ⟨_, o, q4 V' h'.1 h'.2⟩) fun o => ⟨_, o.trans (funext fun i => (neg_div _ _).symm),
        (prod_addX_sub_eq_prod_mul_sub w2 ab ok o' k' w3 (d := d⁻¹) (fun i => by rw [inv_pow, inv_mem_iff, hd]) (by rwa [Subgroup.zpowers_inv]) (fun i m => by rw [inv_pow]; exact ⟨(tr i m).2.2.1.symm, (tr i m).2.2.2.1.symm⟩) h.1 h.2).2.2.2 V' h'.1 h'.2⟩
      rw [prod_congr rfl fun i m => congrArg (· - e.u U' V' / A' ^ 2) (addition_formula_scaling A' A1 (q2 i m)).1]
      simp only [← sub_div]
      exact div_pow_mul_prod_div_pow_eq A0 A' 2 q) V ⟨i, j⟩
  rw [Nat.add_sub_cancel, c2, ← hn] at fin
  exact ⟨fin.1, fun o => ⟨(fin.2 o).1, (fin.2 o).2.1, fun V' δ i j => (fin.2 o).2.2 V' δ ⟨i, j⟩⟩⟩
end ProPGrothendieck.CurveTowers.U
