import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (L : IntermediateField (Qb p) F)

def chartSubring (y : F) : Subring F := L.toSubring ⊓ (integralClosure (Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}))) F).toSubring

def chartLocalizationAt (y : F) (W : ValuationSubring F) : Subring F where
  carrier := {a | ∃ b ∈ chartSubring L y, W.valuation b = 1 ∧ a * b ∈ chartSubring L y}
  mul_mem' := fun {a a'} ⟨b, h1, h2, h3⟩ ⟨b', k1, k2, k3⟩ => ⟨b * b', mul_mem h1 k1, by rw [map_mul, h2, k2, one_mul], by
    convert mul_mem h3 k3 using 1; ring⟩
  one_mem' := ⟨1, one_mem _, map_one _, by simp⟩
  add_mem' := fun {a a'} ⟨b, h1, h2, h3⟩ ⟨b', k1, k2, k3⟩ => ⟨b * b', mul_mem h1 k1, by rw [map_mul, h2, k2, one_mul], by
    convert add_mem (mul_mem h3 k1) (mul_mem k3 h1) using 1; ring⟩
  zero_mem' := ⟨1, one_mem _, map_one _, by simp⟩
  neg_mem' := fun {a} ⟨b, h1, h2, h3⟩ => ⟨b, h1, h2, by simpa using neg_mem h3⟩

variable {L} {y : F} {W : ValuationSubring F}

theorem a4_le {a : F} (h : a ∈ chartSubring L y) : a ∈ chartLocalizationAt L y W := ⟨1, one_mem _, map_one _, by simpa using h⟩

theorem a4_gen {a : F} (h : a ∈ L) (h' : a ∈ Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}))) : a ∈ chartSubring L y :=
  ⟨h, isIntegral_algebraMap (x := (⟨a, h'⟩ : Subring.closure _))⟩

theorem a4_con {c : Qb p} (h : ‖c‖ ≤ 1) : algebraMap _ F c ∈ chartLocalizationAt L y W :=
  a4_le (a4_gen (L.algebraMap_mem c) (Subring.subset_closure (.inr ⟨c, h, rfl⟩)))

theorem a4_inv {a : F} (h : a ∈ chartLocalizationAt L y W) (h' : W.valuation a = 1) : a⁻¹ ∈ chartLocalizationAt L y W := by
  obtain ⟨b, h1, h2, h3⟩ := h
  have : a ≠ 0 := fun c => by simp [c] at h'
  exact ⟨a * b, h3, by rw [map_mul, h', h2, one_mul], by rwa [inv_mul_cancel_left₀ this]⟩

theorem a4_int {a : F} (h : a ∈ L) (h' : IsIntegral (chartLocalizationAt L y W) a) : a ∈ chartLocalizationAt L y W := by
  classical
  obtain ⟨P, m, e⟩ := h'
  choose b h1 h2 h3 using fun i => (P.coeff i).2
  have hb : ∏ i ∈ Finset.range P.natDegree, b i ∈ chartSubring L y := prod_mem fun i _ => h1 i
  refine ⟨_, hb, by simp [h2], mul_mem h hb.1, ?_⟩
  have m' := m.map (chartLocalizationAt L y W).subtype
  have d' := m.natDegree_map (chartLocalizationAt L y W).subtype
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff ((monic_scaleRoots_iff (∏ i ∈ Finset.range P.natDegree, b i)).2 m') ?_ ?_ fun i => ?_
  · rw [natDegree_scaleRoots, d']
    intro c
    rw [m.natDegree_eq_zero.1 c] at e
    simp at e
  · rw [mul_comm, scaleRoots_eval_mul, eval_map]
    erw [e]
    simpa using isIntegral_zero
  · rw [coeff_scaleRoots, d']
    rcases lt_trichotomy i P.natDegree with l | l | l
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show P.natDegree - i ≠ 0 by omega)
      rw [hk, pow_succ', ← mul_assoc, coeff_map]
      refine (mul_mem (?_ : _ ∈ chartSubring L y) (pow_mem hb k)).2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 l), ← mul_assoc]
      exact mul_mem (h3 i) (prod_mem fun i _ => h1 i)
    · rw [l, coeff_map, m.coeff_natDegree]; simpa using isIntegral_one
    · rw [coeff_map, coeff_eq_zero_of_natDegree_lt l]; simpa using isIntegral_zero

theorem a4_up {S : Subring F} (hy : y ∈ S) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ S) {a : F} (h : a ∈ chartSubring L y) : IsIntegral S a := by
  have l : Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1})) ≤ S := Subring.closure_le.2 (by
    rintro _ (rfl | ⟨c, h, rfl⟩)
    exacts [hy, hc c h])
  exact IsIntegral.map_of_comp_eq (Subring.inclusion l) (RingHom.id F) rfl h.2

theorem a4_W (hy : y ∈ W) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W) {a : F} (h : a ∈ chartLocalizationAt L y W) : a ∈ L ∧ a ∈ W := by
  obtain ⟨b, h1, h2, h3⟩ := h
  have : b ≠ 0 := fun c => by simp [c] at h2
  refine ⟨by simpa [this] using L.div_mem h3.1 h1.1, ?_⟩
  obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := F)).1 (a4_up (S := W.toSubring) hy hc h3)
  have := W.valuation_le_one r
  rwa [show (r : F) = a * b from hr, map_mul, h2, mul_one, W.valuation_le_one_iff] at this

theorem a4_lr {L' : IntermediateField (Qb p) F} (l : L ≤ L') {x : F} (hx : x ∈ L) (hy : y ∈ W) (e : y = x ∨ y = x⁻¹) {a : F} (h : a ∈ ModelLocalRing L x W) : a ∈ chartLocalizationAt L' y W := by
  obtain ⟨y', h0, e', b, h1, h2, h3⟩ := h
  have yL : y ∈ L' := by rcases e with rfl | rfl; exacts [l hx, inv_mem (l hx)]
  have y1 : y ∈ chartLocalizationAt L' y W := a4_le (a4_gen yL (Subring.subset_closure (.inl rfl)))
  have y2 : y' ∈ chartLocalizationAt L' y W := by
    have : y' = y ∨ y' = y⁻¹ := by rcases e with rfl | rfl <;> rcases e' with rfl | rfl <;> simp
    rcases this with rfl | rfl
    · exact y1
    by_cases c : y = 0
    · rw [c, inv_zero]; exact zero_mem _
    refine a4_inv y1 (le_antisymm ((W.valuation_le_one_iff _).2 hy) ?_)
    have := (W.valuation_le_one_iff _).2 h0
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 c)] at this
  have k : ∀ a ∈ ModelChart L y', a ∈ chartLocalizationAt L' y W := fun a h => a4_int (l h.1) (a4_up y2 (fun _ => a4_con) h)
  have : b ≠ 0 := fun c => by simp [c] at h2
  simpa [this] using mul_mem (k _ h3) (a4_inv (k _ h1) h2)

omit hp [Algebra (Qb p) F] in
theorem coeff_mem_subring_of_interpolation_values_mem (S : Subring F) (x : Fin p → F) (h : ∀ i, x i ∈ S) (inj : Function.Injective x) (h' : ∀ i j, (x i - x j)⁻¹ ∈ S) (b : Fin p → F)
    (e : ∀ j, ∑ i, b i * x j ^ i.1 ∈ S) (k : Fin p) : b k ∈ S := by
  classical
  have hC : ∀ c ∈ S, C c ∈ (mapRingHom S.subtype).range := fun c a => ⟨C ⟨c, a⟩, by simp⟩
  have : ∑ i, C (b i) * X ^ i.1 ∈ (mapRingHom S.subtype).range := by
    rw [Lagrange.eq_interpolate (s := Finset.univ) (f := ∑ i, C (b i) * X ^ i.1) inj.injOn (by simpa using degree_sum_fin_lt b), Lagrange.interpolate_apply]
    exact sum_mem fun i _ => mul_mem (hC _ (by simpa [eval_finsetSum] using e i))
      (Subring.prod_mem _ fun j _ => mul_mem (hC _ (h' _ _)) (sub_mem ⟨X, by simp⟩ (hC _ (h j))))
  obtain ⟨Q, hQ⟩ := this
  have := congrArg (coeff · k) hQ
  simp only [coe_mapRingHom, coeff_map, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] at this
  have q : S.subtype (Q.coeff k) ∈ S := (Q.coeff k).2
  rw [this] at q
  simpa using q

variable {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (σ : F ≃ₐ[L] F) (hi : ∀ a, v (σ a) = v a)
include hv hi

theorem a4_fix {w : F} (h : v w ≤ 1) (hd : ∀ i j : Fin p, i ≠ j → 1 ≤ v ((σ ^ i.1) w - (σ ^ j.1) w)) (b : Fin p → L) (a : F) (e : a = ∑ i, (b i).1 * w ^ i.1) :
    v ((b 0).1 - a) ≤ v (σ a - a) := by
  classical
  have k : ∀ n, v ((σ ^ n) a - a) ≤ v (σ a - a) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := (hv (σ ((σ ^ n) a - a)) (σ a - a)).trans (max_le (by rwa [hi]) le_rfl)
      rwa [map_sub, sub_add_sub_cancel, ← AlgEquiv.mul_apply, ← pow_succ'] at this
  have := et_coef hv (fun i : Fin p => (σ ^ i.1) w) (fun i => by rwa [et_iso σ hi]) hd (fun i => (b i).1 - (Pi.single 0 a : Fin p → F) i) (v.nonneg _)
    (fun j => (k j).trans_eq' (by
      have e4 : ∑ i, (b i).1 * (σ ^ j.1) w ^ i.1 = (σ ^ j.1) a := by
        rw [e, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; exact congrArg (· * _) ((σ ^ j.1).commutes (b i)).symm
      simp [sub_mul, Finset.sum_sub_distrib, e4, Pi.single_apply, -AlgEquiv.coe_pow])) 0
  simpa using this

theorem a4_sat {M : IntermediateField L F} (hM : ∀ a ∈ M, σ a ∈ M ∧ (σ ^ p) a = a ∧ (σ a = a → a ∈ L)) (hy : y ∈ L)
    (h : ∀ a ∈ ModelChart L y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L y) (a : F) (ha : a ∈ ModelChart (M.restrictScalars (Qb p)) y) (c : Qb p) (hc : v (c • a) ≤ 1) :
    c • a ∈ ModelChart (M.restrictScalars (Qb p)) y := by
  classical
  have l : Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1})) ≤ L.toSubring := Subring.closure_le.2 (by
    rintro _ (rfl | ⟨c, h, rfl⟩)
    exacts [hy, L.algebraMap_mem c])
  have k : ∀ n, (σ ^ n) a ∈ chartSubring (M.restrictScalars (Qb p)) y := fun n => by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [pow_succ']
      exact ⟨(hM _ ih.1).1, IsIntegral.map_of_comp_eq (RingHom.id _) (σ : F →+* F) (RingHom.ext fun r => (σ.commutes ⟨r.1, l r.2⟩).symm) ih.2⟩
  have e : (∏ i ∈ Finset.range p, (X + C ((σ ^ i) a))).map (σ : F →+* F) = ∏ i ∈ Finset.range p, (X + C ((σ ^ i) a)) := by
    have := (Finset.prod_range_succ' (fun i => X + C ((σ ^ i) a)) p).symm.trans (Finset.prod_range_succ _ p)
    rw [(hM a ha.1).2.1] at this
    refine Eq.trans ?_ (mul_right_cancel₀ (X_add_C_ne_zero a) this)
    rw [Polynomial.map_prod]
    simp [pow_succ', -AlgEquiv.coe_pow]
  have m := monic_prod_of_monic (Finset.range p) (fun i => X + C (c • (σ ^ i) a)) fun i _ => monic_X_add_C _
  have d : (∏ i ∈ Finset.range p, (X + C (c • (σ ^ i) a))).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]; simp
  refine ⟨(M.restrictScalars (Qb p)).smul_mem ha.1, IsIntegral.of_neg (IsIntegral.of_aeval_monic_of_isIntegral_coeff m (d.trans_ne hp.out.ne_zero) ?_ fun i => ?_)⟩
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_range.2 hp.out.pos) (by simp)]
    exact isIntegral_zero
  by_cases! li : p < i
  · rw [coeff_eq_zero_of_natDegree_lt (d.trans_lt li)]; exact isIntegral_zero
  have li' : i ≤ (Finset.range p).card := by simpa using li
  have e1 := congrArg (coeff · i) e
  simp only [coeff_map, Finset.prod_X_add_C_coeff _ _ li'] at e1
  have m1 : ∑ t ∈ (Finset.range p).powersetCard ((Finset.range p).card - i), ∏ i ∈ t, (σ ^ i) a ∈ chartSubring (M.restrictScalars (Qb p)) y := sum_mem fun t _ => prod_mem fun i _ => k i
  have v1 : (∏ i ∈ Finset.range p, (X + C (c • (σ ^ i) a))).coeff i ∈ abvIntegerSubring hv := by
    rw [Finset.prod_X_add_C_coeff _ _ li']
    refine sum_mem fun t _ => prod_mem fun i _ => hc.trans_eq' ?_
    simp only [Algebra.smul_def, map_mul, et_iso σ hi]
  have e2 : (∏ i ∈ Finset.range p, (X + C (c • (σ ^ i) a))).coeff i = c ^ ((Finset.range p).card - i) •
      ∑ t ∈ (Finset.range p).powersetCard ((Finset.range p).card - i), ∏ i ∈ t, (σ ^ i) a := by
    rw [Finset.prod_X_add_C_coeff _ _ li', Finset.smul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [Finset.prod_smul, Finset.prod_const, (Finset.mem_powersetCard.1 ht).2]
  rw [e2] at v1 ⊢
  exact (h _ ⟨(hM _ m1.1).2.2 e1, m1.2⟩ _ v1).2

omit hv hi in
theorem a4_lt (h : IsSpecialFibrePoint₂ p v W) {a : F} (e : v a < 1) : W.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  by_cases c : a = 0
  · exact .inl c
  refine .inr fun d => e.not_ge ?_
  have := h.1 _ d
  rwa [map_inv₀, inv_le_one₀ (v.pos c)] at this

omit hv hi in
theorem valuation_algebraMap_eq_one_of_norm_eq_one₂ (h : IsSpecialFibrePoint₂ p v W) {c : Qb p} (e : ‖c‖ = 1) : W.valuation (algebraMap _ F c) = 1 := by
  have c0 : algebraMap _ F c ≠ 0 := (_root_.map_ne_zero _).2 fun d => by simp [d] at e
  have := (W.valuation_le_one_iff _).2 (h.2.2.1 c⁻¹ (by simp [e]))
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 c0)] at this
  exact le_antisymm ((W.valuation_le_one_iff _).2 (h.2.2.1 c e.le)) this

omit hi in
theorem exists_pow_mul_mem_of_gauss_norm {A : Subring F} (h3 : ∀ a ∈ L, a ∈ W → ∃ b ∈ A, v (a - b) < 1) (s : A) (sL : s.1 ∈ L) (φ : A →+* PowerSeries (Qb p)) (e : φ s = PowerSeries.X)
    (g : ∀ a : A, IsGreatest (Set.range fun n => ‖PowerSeries.coeff n (φ a)‖) (v a)) : v s = 1 ∧ ∀ b ∈ L, v b ≤ 1 → ∃ N, s.1 ^ N * b ∈ W := by
  have vs : v s = 1 := by
    obtain ⟨⟨n, hn⟩, k⟩ := g s
    have := k ⟨1, rfl⟩
    simp only [e, PowerSeries.coeff_X] at hn this
    split_ifs at hn <;> simp [← hn] at this ⊢
    linarith
  refine ⟨vs, fun b hb vb => ?_⟩
  by_contra! c
  choose a h1 h2 using fun N => h3 _ (inv_mem (mul_mem (pow_mem sL N) hb)) ((W.mem_or_inv_mem _).resolve_left (c N))
  have s0 : s.1 ≠ 0 := fun d => by simp [d] at vs
  have b0 : b ≠ 0 := fun d => c 0 (by simp [d])
  have k : ∀ N, v (b⁻¹ - s.1 ^ N * a N) < 1 := fun N => by
    convert abv_mul_lt_of_lt_of_le_one (b := s.1 ^ N) (h2 N) (by simp [vs]) using 2
    field_simp
  obtain ⟨n, hn⟩ := (g ⟨a 0, h1 0⟩).1
  have k1 := (g (⟨a 0, h1 0⟩ - s ^ (n + 1) * ⟨a (n + 1), h1 _⟩)).2 ⟨n, rfl⟩
  have k0 := k 0
  rw [pow_zero, one_mul] at k0
  simp only [map_sub, map_mul, map_pow, e, PowerSeries.coeff_X_pow_mul', add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, if_false, sub_zero] at k1 hn
  have k2 : v (a 0) < 1 := hn ▸ k1.trans_lt (et_tr hv (by rwa [v.map_sub]) (k (n + 1)))
  have := et_alt hv k0 k2
  rw [sub_add_cancel, map_inv₀, inv_lt_one₀ (v.pos b0)] at this
  exact this.not_ge vb

omit hv hi in
theorem residueNotPthPower_of_isParameterAt (h : IsSpecialFibrePoint₂ p v W) {s t : F} (hs : IsParameterAt L W s) (vs : v s = 1) (ht : IsParameterAt L W t) : ResidueNotPthPower v L t := by
  obtain ⟨u, hu⟩ := (W.valuation_le_iff _ _).1 (ht.2.2 s hs.1 hs.2.1)
  have t1 := h.1 t ((W.valuation_le_one_iff _).1 ht.2.1.le)
  have t2 : 1 ≤ v t := by rw [← vs, ← hu, map_mul]; exact mul_le_of_le_one_left (v.nonneg _) (h.1 _ u.2)
  have t0 : t ≠ 0 := fun c => by norm_num [c] at t2
  have t3 := (Valuation.pos_iff W.valuation).2 t0
  refine ⟨ht.1, t1, fun b hb => ?_⟩
  by_contra! c
  have := a4_lt h (a := (t - b ^ p) / t) (by rwa [map_div₀, le_antisymm t1 t2, div_one])
  rw [map_div₀, div_lt_one₀ t3, Valuation.map_sub_swap] at this
  have e := W.valuation.map_eq_of_sub_lt this
  rw [map_pow] at e
  have b1 : W.valuation b < 1 := by
    by_contra! d
    exact ht.2.1.not_ge (e ▸ one_le_pow₀ d)
  exact e.not_lt ((pow_le_pow_left₀ zero_le (ht.2.2 b hb b1) p).trans_lt (pow_lt_self_of_lt_one₀ t3 ht.2.1 hp.out.one_lt))
end ProPGrothendieck.CurveTowers.G
