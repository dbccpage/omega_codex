import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField Finset ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R Multiplicative
open ProPGrothendieck.CurveTowers.C (c3H c5_ad val_sub_le_of_le val_add_lt_of_lt exists_uniform_teichmuller_pow_approx invariant_series_eq_series_in_pow inv_prime_lt_one₄ c5_y exists_teichmuller_valuation_sub_ge ultrametric_norm_add_le₃ norm_sub_le_of_norm_le_of_norm_le ultrametric_norm_add_lt₇ ultrametric_norm_sub_lt₄ norm_mul_le_right_of_norm_le_one norm_pow_le_one_of_norm_le_one₃ norm_pow_sub_pow_le_norm_sub₇ norm_pow_sub_sub_pow_sub_pow_le)
open AbsoluteGrothendieck.L0 (Qb)
section
open Polynomial IsUltrametricDist
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)}
variable (K) in
def integralPolynomialsOverSubfield : Subring (Qb p)[X] where
  carrier := {f | ∀ k, f.coeff k ∈ K ∧ ‖f.coeff k‖ ≤ 1}
  mul_mem' {f g} a b k := by
    rw [coeff_mul]
    exact ⟨sum_mem fun i _ => mul_mem (a _).1 (b _).1, norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul]; exact mul_le_one₀ (a _).2 (norm_nonneg _) (b _).2⟩
  one_mem' k := by rw [coeff_one]; split_ifs <;> simp
  add_mem' {f g} a b k := by rw [coeff_add]; exact ⟨add_mem (a k).1 (b k).1, (norm_add_le_max _ _).trans (max_le (a k).2 (b k).2)⟩
  zero_mem' k := by simp
  neg_mem' {f} a k := by simpa using a k
theorem norm_eval_le_one_and_norm_eval_sub_coeff_zero_le {f : (Qb p)[X]} (h : f ∈ integralPolynomialsOverSubfield K) {ρ : Qb p} (r : ‖ρ‖ ≤ 1) : ‖f.eval ρ‖ ≤ 1 ∧ ‖f.eval ρ - f.coeff 0‖ ≤ ‖ρ‖ := by
  have k : ∀ f ∈ integralPolynomialsOverSubfield K, ‖f.eval ρ‖ ≤ 1 := fun f h => by
    rw [eval_eq_sum_range]
    exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul, norm_pow]; exact mul_le_one₀ (h _).2 (by positivity) (pow_le_one₀ (norm_nonneg _) r)
  refine ⟨k f h, ?_⟩
  have := congrArg (eval ρ) (divX_mul_X_add f)
  simp only [eval_add, eval_mul, eval_X, eval_C] at this
  rw [← this, add_sub_cancel_right, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (k _ fun i => by rw [coeff_divX]; exact h _)
theorem exists_root_coprime_order_mod_p_on_disc {E : ℕ} {ϖ : Qb p} (ba : Ba K E ϖ) {A L : (Qb p)[X]} (hA : A ∈ integralPolynomialsOverSubfield K) (hL : L ∈ integralPolynomialsOverSubfield K) (a0 : ‖A.coeff 0‖ = 1) (a1 : ‖A.coeff 1‖ = 1) (l0 : ‖L.coeff 0‖ = 1) {n : ℕ} (pn : ¬ p ∣ n)
    {κ : ℝ} (k1 : κ < 1) : ∃ Ψ ∈ integralPolynomialsOverSubfield K, ‖Ψ.coeff 0‖ = 1 ∧ ‖Ψ.coeff 1‖ = 1 ∧ ∀ ρ : Qb p, ‖ρ‖ ≤ κ → ‖L.eval ρ‖ = 1 ∧ ‖L.eval ρ ^ p * Ψ.eval ρ ^ n - A.eval ρ‖ ≤ (p : ℝ)⁻¹ := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have E0 : (0 : ℝ) < E := by exact_mod_cast ba.2.1.bot_lt
  have k2 := max_lt k1 (Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 (one_div_pos.2 E0)))
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (p : ℝ)⁻¹ by positivity) k2
  have q1 := Nat.one_lt_pow r.succ_ne_zero hp.out.one_lt
  obtain ⟨n', m, e⟩ : ∃ n' m, n * n' = p ^ (r + 1) * m + 1 := by
    obtain ⟨n', h⟩ := Nat.exists_mul_mod_eq_one_of_coprime (((Nat.Prime.coprime_iff_not_dvd hp.out).2 pn).symm.pow_right (r + 1)) q1
    exact ⟨n', n * n' / p ^ (r + 1), by have := Nat.div_add_mod (n * n') (p ^ (r + 1)); simp_all⟩
  have pn' : ¬ p ∣ n' := fun h => hp.out.not_dvd_one ((Nat.dvd_add_right ((dvd_pow_self p r.succ_ne_zero).mul_right m)).1 (e ▸ h.mul_left n))
  obtain ⟨q, eq⟩ : ∃ q, p ^ (r + 1) = q + 1 := ⟨_, (Nat.sub_add_cancel q1.le).symm⟩
  have hF := mul_mem hA (pow_mem (pow_mem hL q) p)
  have hB := mul_mem (pow_mem hL p) (pow_mem hF m)
  obtain ⟨t, t1, t2⟩ := exists_teichmuller_valuation_sub_ge ba (hB 0).1 (hB 0).2
  have t3 : ‖t‖ = 1 := by
    have b : ‖(L ^ p * (A * (L ^ q) ^ p) ^ m).coeff 0‖ = 1 := by simp only [coeff_zero_eq_eval_zero] at *; simp [a0, l0]
    rw [← b]; exact c2_eq (by rw [b, norm_sub_rev]; exact (t2.trans (le_max_right _ _)).trans_lt k2)
  have t0 : t ≠ 0 := by rintro rfl; simp at t3
  have n0 : n ≠ 0 := by rintro rfl; simp at pn
  obtain ⟨t', e'⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ p ^ (r + 1))⁻¹ n0.bot_lt
  have t4 : ‖t'‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, e']; simp [t3])
  have t5 : t' ∈ K := by
    obtain ⟨a, b, c⟩ := t1
    have l := Nat.one_lt_pow b hp.out.one_lt
    refine ba.2.2.1 _ (padicElementCondition_of_pow_eq_one (N := n * (p ^ a - 1)) (fun h => (hp.out.dvd_mul.1 h).elim pn fun t => hp.out.not_dvd_one ((Nat.dvd_sub_iff_right l.le (dvd_pow_self p b)).1 t)) ?_)
    rw [pow_mul, e', inv_pow, pow_right_comm, show t ^ (p ^ a - 1) = 1 from mul_right_cancel₀ t0 (by rw [pow_sub_one_mul (by omega), c, one_mul]), one_pow, inv_one]
  have nn : ∀ k : ℕ, ‖(k : Qb p)‖ = ‖(k : ℚ_[p])‖ := fun k => by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
  refine ⟨C t' * (A * (L ^ q) ^ p) ^ n', mul_mem (fun k => by rw [coeff_C]; split_ifs <;> simp [t4, t5]) (pow_mem hF _), ?_, ?_, fun ρ h => ⟨?_, ?_⟩⟩
  · simp only [coeff_zero_eq_eval_zero] at *; simp [a0, l0, t4]
  · have d : ∀ f : (Qb p)[X], f.coeff 1 = (derivative f).eval 0 := fun f => by rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
    have l1 := (pow_mem hL q 1).2
    have l2 : ‖(L ^ q).coeff 0‖ = 1 := by simp only [coeff_zero_eq_eval_zero] at *; simp [l0]
    generalize L ^ q = M at l1 l2
    simp only [coeff_zero_eq_eval_zero, d] at a0 a1 l1 l2 ⊢
    have : ‖(derivative (A * M ^ p)).eval 0‖ = 1 := by
      have b : ‖(derivative A).eval 0 * M.eval 0 ^ p‖ = 1 := by simp [a1, l2]
      rw [← b]
      refine c2_eq ?_
      rw [b]
      simp only [derivative_mul, derivative_pow, eval_add, eval_mul, eval_pow, eval_C, add_sub_cancel_left, norm_mul, norm_pow, a0, l2, nn, Padic.norm_p, one_pow, one_mul, mul_one]
      exact (mul_le_of_le_one_right (by positivity) l1).trans_lt inv_prime_lt_one₄
    rw [derivative_C_mul, derivative_pow]
    simp only [eval_mul, eval_C, eval_pow, norm_mul, norm_pow, this, a0, l2, t4, nn, one_pow, one_mul, mul_one]
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 pn')
  · rw [← l0]; exact c2_eq (by rw [l0]; exact ((norm_eval_le_one_and_norm_eval_sub_coeff_zero_le hL (h.trans k1.le)).2.trans h).trans_lt k1)
  obtain ⟨b1, b2⟩ := norm_eval_le_one_and_norm_eval_sub_coeff_zero_le hB (h.trans k1.le)
  have b3 := (norm_add_le_max _ _).trans (max_le_max (b2.trans h) t2)
  rw [sub_add_sub_cancel] at b3
  have b4 : L.eval ρ ^ p * (C t' * (A * (L ^ q) ^ p) ^ n').eval ρ ^ n - A.eval ρ =
      A.eval ρ * t' ^ n * ((L ^ p * (A * (L ^ q) ^ p) ^ m).eval ρ ^ p ^ (r + 1) - t ^ p ^ (r + 1)) := by
    simp only [eval_mul, eval_pow, eval_C]
    rw [mul_sub, mul_assoc _ _ (t ^ _), e', inv_mul_cancel₀ (pow_ne_zero _ t0), mul_pow t', ← pow_mul _ n', mul_comm n', e, e', eq]
    ring
  rw [b4, norm_mul, norm_mul, norm_pow, t4, one_pow, mul_one]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_eval_le_one_and_norm_eval_sub_coeff_zero_le hA (h.trans k1.le)).1).trans ?_
  generalize eval ρ _ = B at b1 b3
  simp only [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow] at b1 b3 t3 ⊢
  have := ultrametric_norm_add_le₃ ((norm_pow_sub_sub_pow_sub_pow_le b1 t3.le (r + 1)).trans_eq (by simp)) ((norm_pow _ (p ^ (r + 1))).trans_le ((pow_le_pow_left₀ (norm_nonneg _) b3 _).trans
    ((pow_le_pow_of_le_one ((norm_nonneg _).trans b3) k2.le ((Nat.lt_pow_self hp.out.one_lt).le.trans' r.le_succ)).trans hr.le)))
  rwa [sub_right_comm, sub_add_cancel] at this
end
theorem exists_subring_stable_act_deriv_div (pt : OrdinaryDiscPointsLemma) : AW fun p _ _ T v D x _ _ => ∀ W s, IsUnbranchedDiscParameter T v x W s → ∃ R : Subring T.KK, (∀ a, a ∈ OrdinaryDiscRegularFunctions T x W ↔ a ∈ R) ∧ (∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, a ∈ R) ∧ (∀ d, ∀ a ∈ R, T.af d a ∈ R) ∧
    (∀ a ∈ R, D a / D s ∈ R) ∧ ∀ z, IsOrdinaryDiscPoint T x W z → c3H v R z := by
  intro p _ Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨p1, -, p2, p3⟩ := pt p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨R, e⟩ : ∃ R : Subring T.KK, ∀ a, a ∈ OrdinaryDiscRegularFunctions T x W ↔ a ∈ R := ⟨⨅ V ∈ {V | PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V}, V.toSubring, fun a => by simp [p2, Subring.mem_iInf]⟩
  refine ⟨R, e, fun a m => (e a).1 ⟨1, one_ne_zero, by rw [one_smul]; exact isIntegral_algebraMap (x := (⟨a, Subring.subset_closure m⟩ : Subring.closure _))⟩, fun d a m => ?_, by simpa only [e] using p1,
    fun z n => ⟨fun c => (e _).1 ((p2 _).2 fun V h => h.1.2 _ (isAlgebraic_algebraMap c)), n.1, fun a b => (n.2.1 _ ((e _).2 a) _ ((e _).2 b)).1, fun a b => (n.2.1 _ ((e _).2 a) _ ((e _).2 b)).2,
      fun a => (p3 z n).1 _ ((e _).2 a)⟩⟩
  obtain ⟨c, c0, i⟩ := (e a).2 m
  have l : Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W) ≤ (fx (Qb p) T.af ⊤).toSubring := Subring.closure_le.2 fun a m => (a1_lr co.1 m).1
  exact (e _).1 ⟨c, c0, fieldAction_smul T d c a ▸ i.map (AlgEquiv.ofRingEquiv (R := Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W)) (f := T.af d) fun y => (tower_mem_fixedField_top_iff T _).1 (l y.2) d).toAlgHom⟩
theorem exists_isOrdinaryFormApproximation (mx : RemovalOfPoles) (ky : OrdinaryKummerRootsExist) : AW fun p _ _ T v D x ζ H => ∀ W s, IsUnbranchedDiscParameter T v x W s → ∀ (l : H →* Multiplicative ℤ_[p]), Continuous l → ∀ r > 0, ∃ a, IsOrdinaryFormApproximation T v D x ζ W s l a r := by
  intro p hp Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co l cl r r0
  obtain ⟨_, -, C, mx⟩ := mx p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (C / r) (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  obtain ⟨y, km⟩ := (ky p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz n).1 l cl
  obtain ⟨a, ⟨a1, a2, a3, a4⟩, -⟩ := mx l n y cl km
  have := hp.out.pos
  exact ⟨a, a1, a2, a3, a4.mono fun m k y o => (k y o).trans ((div_lt_comm₀ r0 (by positivity)).1 h)⟩
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) {O H : Subgroup Y.Q}
  {e : O →* Multiplicative ℤ_[p]} {ξ ξ₀ η : T.KK} {r : ℝ} (ky : ∀ m, ∃ y, Km T ζ e m y)
include na ky
theorem ordinary_val_sub_lt_of_lead_of_lead (h : IsLeadApproximation T v D ζ e ξ r) (k : IsLeadApproximation T v D ζ e η r) : v (ξ - η) < r := by
  obtain ⟨m, h, k⟩ := (h.2.and k.2).exists
  obtain ⟨y, o⟩ := ky m
  convert val_add_lt_of_lt na ((v.map_sub _ _).trans_lt (h y o)) (k y o) using 2
  ring
omit ky
theorem ordinary_val_lead_twisted_class_sub_le (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) (dc : ∀ d a, D (T.af d a) = T.af d (D a)) (iv : ∀ d a, v (T.af d a) = v a) {e₀ : H →* Multiplicative ℤ_[p]} (ky₀ : ∀ m, ∃ y, Km T ζ e₀ m y)
    {V : Subgroup Y.Q} {e : ↥(O ⊓ V) →* Multiplicative ℤ_[p]} (ky : ∀ m, ∃ y, Km T ζ e m y) {w : O →* Multiplicative ℤ_[p]} (kw : ∀ m, ∃ y, Km T ζ w m y)
    [n : O.Normal] {l : ↥(H ⊓ O) →* Multiplicative ℤ_[p]} {t : Y.Q} (tV : t ∈ V) {q : ℕ} (hl : ∀ d (d₀ : H) (d₁ : O), d₀.1 = d.1 → d₁.1 = d.1 → l d = e₀ d₀ * w d₁ ^ q)
    (hw : ∀ (d : O) (d₁ d₂ : ↥(O ⊓ V)), d₁.1 = d → d₂.1 = t⁻¹ * d * t → (p : ℤ_[p]) ∣ (w d).toAdd - ((e d₂).toAdd - (e d₁).toAdd))
    (hf : ∀ a ∈ fx (Qb p) T.af (O ⊓ V), v (q * p * D a / a) ≤ r)
    (vq : v q ≤ r) (h₀ : IsLeadApproximation T v D ζ e₀ ξ₀ r) (h : IsLeadApproximation T v D ζ e ξ 1) (k : IsLeadApproximation T v D ζ l η r) : v (η - ξ₀ - q * (T.af t ξ - ξ)) ≤ r := by
  obtain ⟨m, m1, h₀, h, k⟩ := ((eventually_ge_atTop 1).and (h₀.2.and (h.2.and k.2))).exists
  obtain ⟨y, o⟩ := ky m
  obtain ⟨y₀, o₀⟩ := ky₀ m
  obtain ⟨y₁, o₁⟩ := kw m
  let χ : Multiplicative ℤ_[p] →* Qb p := ⟨⟨fun a => ζ m ^ a.toAdd.appr m, by rw [pow_appr_eq_pow_of_toZModPow_eq (a := 0) (hz m).pow_eq_one (by simp), pow_zero]⟩, fun a b => xa_appr (hz m).pow_eq_one _ _⟩
  have χ1 : ∀ a, χ a ^ p ^ m = 1 := fun a => by change (ζ m ^ a.toAdd.appr m) ^ p ^ m = 1; rw [pow_right_comm, (hz m).pow_eq_one, one_pow]
  have y0 := o.1
  have w0 := o₀.1
  have w1 := o₁.1
  have t0 : T.af t y ≠ 0 := (map_ne_zero _).2 y0
  have pw : ∀ (a : T.KK) (q : ℕ), a ≠ 0 → D (a ^ q) = q * (D a / a) * a ^ q := fun a q a0 => by
    cases q with
    | zero => simp
    | succ q =>
      rw [D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]
      field_simp
  replace k := k (y₀ * y₁ ^ q) ⟨by simp [w0, w1], fun d => by
    have a : T.af d y₀ = χ _ • y₀ := o₀.2 ⟨d, d.2.1⟩
    have b : T.af d y₁ = χ _ • y₁ := o₁.2 ⟨d, d.2.2⟩
    change _ = χ _ • _
    rw [hl d ⟨d, d.2.1⟩ ⟨d, d.2.2⟩ rfl rfl]
    simp only [map_mul, map_pow, a, b, Algebra.smul_def]
    ring⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m1
  replace hf := hf ((y₁ * y / T.af t y) ^ p ^ m) ((tower_mem_fixedField_iff T _ _).2 fun d i => by
    have i' : t⁻¹ * d * t ∈ O ⊓ V := ⟨n.conj_mem' _ i.1 t, V.mul_mem (V.mul_mem (V.inv_mem tV) i.2) tV⟩
    have a : T.af d y₁ = χ _ • y₁ := o₁.2 ⟨d, i.1⟩
    have b : T.af d y = χ _ • y := o.2 ⟨d, i⟩
    have c : T.af (t⁻¹ * d * t) y = χ _ • y := o.2 ⟨_, i'⟩
    replace c := congrArg (T.af t) c
    rw [fieldAction_smul, ← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply] at c
    obtain ⟨z, f⟩ := hw ⟨d, i.1⟩ ⟨d, i⟩ ⟨_, i'⟩ rfl rfl
    have g : w ⟨d, i.1⟩ * e ⟨d, i⟩ / e ⟨_, i'⟩ = ofAdd z ^ p := toAdd.injective (by simp only [toAdd_div, toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; linear_combination f)
    replace g := congrArg (fun a => algebraMap _ T.KK (χ a ^ p ^ m)) g
    simp only [map_pow χ, ← pow_mul, ← pow_succ', χ1, map_one] at g
    simp only [map_mul, map_pow, map_div₀, map_div χ, a, b, c, Algebra.smul_def] at g ⊢
    rw [← one_mul ((y₁ * y / T.af t y) ^ _), ← g, ← mul_pow]
    congr 1
    ring)
  have b := h y o
  have c : v (q * (T.af t (p ^ (m + 1) * D y / y - ξ) - (p ^ (m + 1) * D y / y - ξ))) ≤ r := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (val_sub_le_of_le na ((iv _ _).trans_le b.le) b.le)).trans vq
  convert val_sub_le_of_le na (c5_ad na (c5_ad na (h₀ y₀ o₀).le c) hf) k.le using 2
  rw [pw _ _ (div_ne_zero (mul_ne_zero w1 y0) t0), D.leibniz_div, dc]
  simp only [map_sub, map_div₀, map_mul, map_pow, map_natCast, D.leibniz, smul_eq_mul, pw _ _ w1, Nat.cast_pow]
  field_simp
  ring
end
theorem base_function_series_in_coord_pow (pt : OrdinaryDiscPointsLemma) (c3 : C3) : ForAllOrdinaryCyclicData fun p _ _ T v _ x ζ τ _ _ W _ => ∀ j u, ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, IsOrdinaryLevelParameter T x ζ τ W j u → ∃ κ < (1 : ℝ), ∃ g : ℕ → Qb p,
    (∀ b n, ∃ t, PadicElementCondition t ∧ ‖t ^ p ^ b - g n‖ ≤ κ) ∧ ∀ z, IsOrdinaryPointOver T v x W z →
      ∀ M, ‖z a - ∑ n ∈ range M, g n * (z u ^ p ^ j - 1) ^ n‖ ≤ max (p : ℝ)⁻¹ (‖z u ^ p ^ j - 1‖ ^ M) := by
  intro p hp Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm j u a ma uk
  obtain ⟨R, eR, r1, -, -, r4⟩ := exists_subring_stable_act_deriv_div pt p Y T v D x h1 na vc h4 h5 ζ O gd iv hz W s co
  obtain ⟨c0, c3⟩ := c3 p Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm
  obtain ⟨-, -, -, c1, -, c3⟩ := (c3 j uk.1).2 u uk
  obtain ⟨aL, aW⟩ := a1_lr co.1 ma
  obtain ⟨c, fd, ig, -, c3⟩ := c3 a ((eR a).2 (r1 a ma)) fun d _ => (tower_mem_fixedField_top_iff T a).1 aL d
  have cn : ∀ n, ‖c n‖ ≤ 1 := fun n => (ig.2 ⟨n, rfl⟩).trans (co.1.1 a aW)
  obtain ⟨κ, k3, ut⟩ := exists_uniform_teichmuller_pow_approx (adjoin ℚ_[p] (Set.range c))
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Qb p, ∀ n, g n = ∑ i ∈ range (p ^ j), (-1) ^ i * c (p ^ j * n + i) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ n, ‖g n‖ ≤ 1 := fun n => hg n ▸ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by simpa using cn _
  have w1 : ∀ z, IsOrdinaryPointOver T v x W z → ‖z u - 1‖ < 1 := fun z h => (c1 _).2 ⟨z, h, rfl⟩
  have u1 : ∀ z, IsOrdinaryPointOver T v x W z → ‖z u‖ ≤ 1 := fun z h => by simpa using ultrametric_norm_add_le₃ (w1 z h).le norm_one.le
  have av : ∀ z, IsOrdinaryPointOver T v x W z → ∀ M, ‖z a - ∑ n ∈ range M, g n * (z u ^ p ^ j - 1) ^ n‖ ≤ max (p : ℝ)⁻¹ (‖z u ^ p ^ j - 1‖ ^ M) := fun z h M => by
    have it : ∀ k : ℕ, ∃ y, IsOrdinaryPointOver T v x W y ∧ y u = algebraMap _ ℂ_[p] (ζ j) ^ k * z u ∧ y a = z a := fun k => by
      induction k with
      | zero => exact ⟨z, h, by simp, rfl⟩
      | succ k i =>
        obtain ⟨y, i1, i2, i3⟩ := i
        refine ⟨_, ((c0 y i1.1).2 i1 T₀).2 t0, (congrArg y (uk.2.1.2 ⟨T₀, trivial⟩)).trans ?_, (congrArg y ((tower_mem_fixedField_top_iff T a).1 aL T₀)).trans i3⟩
        rw [pow_appr_eq_pow_of_toZModPow_eq (a := 1) (hz j).1.pow_eq_one (by simp [t1]), pow_one, Algebra.smul_def, (r4 y i1.1).mu ((r4 y i1.1).cm _) ((eR u).1 uk.2.2.1), i1.1.1, i2, pow_succ', mul_assoc]; rfl
    simpa [hg, PadicComplex.coe_eq] using invariant_series_eq_series_in_pow Y.odd ((hz j).1.map_of_injective (algebraMap _ ℂ_[p]).injective) (u1 z h) (c := fun n => c n) (fun n => (PadicComplex.norm_extends ..).trans_le (cn n))
      (fun k => let ⟨y, i1, i2, i3⟩ := it k; i2 ▸ i3 ▸ (c3 y i1).1) M
  exact ⟨κ, k3, g, fun b n => ut (g n) (hg n ▸ sum_mem fun i _ => mul_mem (pow_mem (neg_mem (one_mem _)) _) (subset_adjoin _ _ ⟨_, rfl⟩)) (g1 n) b, av⟩
theorem parameter_series_in_coord_pow (pt : OrdinaryDiscPointsLemma) (c3 : C3) : ForAllOrdinaryCyclicData fun p _ _ T v _ x ζ τ _ _ W s => ∀ j u, ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, IsOrdinaryLevelParameter T x ζ τ W j u → W.valuation a = W.valuation s → ∃ κ < (1 : ℝ), ∃ g : ℕ → Qb p,
    (∀ b, ∃ t : ℕ → Qb p, (∀ n, PadicElementCondition (t n) ∧ ‖t n ^ p ^ b - g n‖ ≤ κ) ∧ t 0 = 0 ∧ t 1 ≠ 0) ∧ ∀ z, IsOrdinaryPointOver T v x W z → ‖z u ^ p ^ j - 1‖ ≤ max κ ‖z a‖ ∧
      ∀ M, ‖z a - ∑ n ∈ range M, g n * (z u ^ p ^ j - 1) ^ n‖ ≤ max (p : ℝ)⁻¹ (‖z u ^ p ^ j - 1‖ ^ M) := by
  intro p hp Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm j u a ma uk wa
  obtain ⟨R, eR, r1, -, -, r4⟩ := exists_subring_stable_act_deriv_div pt p Y T v D x h1 na vc h4 h5 ζ O gd iv hz W s co
  obtain ⟨κ, k3, g, ut, av⟩ := base_function_series_in_coord_pow pt c3 p Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm j u a ma uk
  obtain ⟨-, c3⟩ := c3 p Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm
  obtain ⟨-, -, -, c1, c2, -⟩ := (c3 j uk.1).2 u uk
  obtain ⟨aL, aW⟩ := a1_lr co.1 ma
  have a0 : a ≠ 0 := by
    rintro rfl
    simp [show s = 0 by simpa using wa.symm] at wm
  obtain ⟨b, mb, hb⟩ := gd.2.2 W co.1 (s / a) (div_mem co.2.2.1 aL) (by rw [← W.valuation_le_one_iff, map_div₀, ← wa, div_self (by simpa using a0)])
  have k1 : v (s - b * a) < 1 := by
    rw [← div_mul_cancel₀ s a0, ← sub_mul, map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (co.1.1 a aW)).trans_lt hb
  obtain ⟨o, po, o1⟩ := (c1 1).1 (by simp)
  have k2 := po.1.2.2 s co.2.1 co.2.2.2.1
  have w1 : ∀ z, IsOrdinaryPointOver T v x W z → ‖z u - 1‖ < 1 := fun z h => (c1 _).2 ⟨z, h, rfl⟩
  have u1 : ∀ z, IsOrdinaryPointOver T v x W z → ‖z u‖ ≤ 1 := fun z h => by simpa using ultrametric_norm_add_le₃ (w1 z h).le norm_one.le
  have k4 : ‖(g 0 : ℂ_[p])‖ < 1 := by
    simpa using ultrametric_norm_sub_lt₄ (po.1.2.2 a ma (wa ▸ co.2.2.2.1)) ((av o po 1).trans_lt (by simp [o1, inv_prime_lt_one₄]))
  obtain ⟨ι, i0, i1, i2, i3, i4, i5⟩ : ∃ ι < (1 : ℝ), v (s - b * a) ≤ ι ∧ ‖o s‖ ≤ ι ∧ κ ≤ ι ∧ ‖(g 0 : ℂ_[p])‖ ≤ ι ∧ (p : ℝ)⁻¹ ≤ ι :=
    ⟨_, max_lt k1 (max_lt k2 (max_lt k3 (max_lt k4 (inv_prime_lt_one₄ (p := p))))), by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  have lo : ∀ z, IsOrdinaryPointOver T v x W z → ‖z u ^ p ^ j - 1‖ ≤ max ι ‖z a‖ := fun z h => by
    have H := r4 z h.1
    have n := mul_mem (r1 b mb) (r1 a ma)
    have := ultrametric_norm_add_le₃ (((H.le (sub_mem (r1 s co.2.1) n)).trans i1).trans (le_max_left _ ‖z a‖)) ((norm_mul_le_right_of_norm_le_one ((H.le (r1 b mb)).trans (co.1.1 b (a1_lr co.1 mb).2))).trans (le_max_right _ _))
    rw [H.sub (r1 s co.2.1) n, H.mu (r1 b mb) (r1 a ma), sub_add_cancel] at this
    simpa only [(c2 z o h po).1, o1, one_pow] using norm_sub_le_of_norm_le_of_norm_le this (i2.trans (le_max_left _ _))
  have k5 : ¬ ‖g 1‖ < 1 := fun l => by
    obtain ⟨y, y1, y2⟩ := c5_y (p := p) i0 j
    obtain ⟨z, h, rfl⟩ := (c1 y).1 y1
    have y3 : ‖z u ^ p ^ j - 1‖ < 1 := by simpa using (norm_pow_sub_pow_le_norm_sub₇ (u1 z h) norm_one.le (p ^ j)).trans_lt y1
    have y4 := ((norm_nonneg _).trans i4).trans_lt y2
    have := ultrametric_norm_add_lt₇ ((av z h 2).trans_lt (max_lt (i5.trans_lt y2) (pow_lt_self_of_lt_one₀ y4 y3 one_lt_two))) (ultrametric_norm_add_lt₇ (i4.trans_lt y2) (show ‖(g 1 : ℂ_[p]) * (z u ^ p ^ j - 1)‖ < _ by
      rw [norm_mul, PadicComplex.norm_extends]; exact mul_lt_of_lt_one_left y4 l))
    exact (lo z h).not_gt (max_lt y2 (by simpa [sum_range_succ] using this))
  refine ⟨ι, i0, g, fun b => ?_, fun z h => ⟨lo z h, av z h⟩⟩
  choose t s1 s2 using ut b
  refine ⟨fun n => if n = 0 then 0 else t n, fun n => ?_, rfl, fun (e : t 1 = 0) => k5 (lt_of_le_of_lt (by simpa [e, hp.out.ne_zero] using s2 1) k3)⟩
  beta_reduce
  split_ifs with e
  · exact ⟨⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa [e, hp.out.ne_zero] using PadicComplex.norm_extends p (g 0) ▸ i4⟩
  · exact ⟨s1 n, (s2 n).trans i3⟩
end ProPGrothendieck.CurveTowers.A.P
