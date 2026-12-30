import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
section
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem norm_coeff_quotient_mul_pow_le {φ ψ χ : K⟦X⟧} {ρ B C : ℝ} (r : 0 < ρ) (c : 1 ≤ C) (e : φ = ψ * χ) (h : ∀ n, ‖coeff n φ‖ * ρ ^ n ≤ B) (k : ∀ n, ‖coeff n ψ‖ * ρ ^ n ≤ C) (o : 1 ≤ ‖coeff 0 ψ‖) (n : ℕ) :
    ‖coeff n χ‖ * (ρ / C) ^ n ≤ B := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  have b0 : 0 ≤ B := le_trans (by positivity) (h 0)
  have q : 0 < (ρ / C) ^ n := by positivity
  have := congrArg (coeff n) e
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i ψ * coeff j χ, Finset.sum_range_succ', ← sub_eq_iff_eq_add', Nat.sub_zero, sub_eq_add_neg] at this
  rw [← le_div_iff₀ q]
  refine (le_mul_of_one_le_left (norm_nonneg _) o).trans ?_
  rw [← norm_mul, ← this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((le_div_iff₀ q).2 (le_trans ?_ (h n))) ?_)
  · gcongr; exact div_le_self r.le c
  rw [norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => (le_div_iff₀ q).2 ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Finset.mem_range.1 m))
  rw [Nat.add_sub_cancel_left, norm_mul, pow_add, mul_mul_mul_comm]
  refine (mul_le_of_le_one_left (by positivity) ?_).trans (ih j (by omega))
  rw [div_pow, ← mul_div_assoc]
  exact div_le_one_of_le₀ ((k _).trans (le_self_pow₀ c i.succ_ne_zero)) (by positivity)
end
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (δ : Derivation k F F)
theorem exists_ringHom_taylor_series {K : Type} [Field K] [CharZero K] {R : Subring F} (h : ∀ a ∈ R, δ a ∈ R) {z : F → K} (z1 : z 1 = 1) (hz : ∀ a ∈ R, ∀ b ∈ R, z (a + b) = z a + z b ∧ z (a * b) = z a * z b) :
    ∃ τ : R →+* K⟦X⟧, ∀ a, τ a = PowerSeries.mk fun n => z (δ^[n] a) / n.factorial := by
  let τ : F → K⟦X⟧ := fun a => PowerSeries.mk fun n => z (δ^[n] a) / n.factorial
  have d : ∀ a, derivative (R := K) (τ a) = τ (δ a) := fun a => by
    ext n
    have : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    simp only [coeff_derivative, τ, coeff_mk, Function.iterate_succ_apply, Nat.factorial_succ]
    push_cast; field_simp
  have i : ∀ n, ∀ a ∈ R, δ^[n] a ∈ R := fun n a m => by
    induction n with
    | zero => exact m
    | succ n j => rw [Function.iterate_succ_apply']; exact h _ j
  have ad : ∀ a ∈ R, ∀ b ∈ R, τ (a + b) = τ a + τ b := fun a m b m' => by
    ext n; simp only [τ, map_add, coeff_mk, iterate_map_add, (hz _ (i n a m) _ (i n b m')).1, add_div]
  have mu : ∀ n, ∀ a ∈ R, ∀ b ∈ R, coeff n (τ (a * b)) = coeff n (τ a * τ b) := fun n => by
    induction n with
    | zero => intro a m b m'; simp [τ, (hz a m b m').2]
    | succ n j =>
      intro a m b m'
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
      rw [← coeff_derivative, ← coeff_derivative, d, δ.leibniz, Derivation.leibniz, d, d, smul_eq_mul, smul_eq_mul, ad _ (mul_mem m (h b m')) _ (mul_mem m' (h a m)), map_add, map_add, j _ m _ (h b m'), j _ m' _ (h a m)]
      rfl
  refine ⟨.mk' ⟨⟨fun a => τ a, mul_left_cancel₀ (a := τ 1) (fun o => by simpa [τ, z1] using congrArg (coeff 0) o) ?_⟩, fun a b => PowerSeries.ext fun n => mu n _ a.2 _ b.2⟩ fun a b => ad _ a.2 _ b.2, fun _ => rfl⟩
  ext n; simpa using (mu n 1 (one_mem _) 1 (one_mem _)).symm
theorem logDeriv_mul_eq_add_of_ne_zero {a b : F} (a0 : a ≠ 0) (b0 : b ≠ 0) : δ (a * b) / (a * b) = δ a / a + δ b / b := by
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
theorem derivation_zpow_div {a : F} (a0 : a ≠ 0) (n : ℤ) : δ (a ^ n) / a ^ n = n * (δ a / a) := by
  rw [δ.leibniz_zpow, zpow_sub_one₀ a0, zsmul_eq_mul, smul_eq_mul]; have := zpow_ne_zero n a0; field_simp
theorem derivation_pow_div {a : F} (a0 : a ≠ 0) (n : ℕ) : δ (a ^ n) / a ^ n = n * (δ a / a) := by simpa using derivation_zpow_div δ a0 n
theorem logDeriv_finset_prod_eq_sum {I : Type} (s : Finset I) {f : I → F} (h : ∀ i ∈ s, f i ≠ 0) : δ (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, δ (f i) / f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s n i =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert n, Finset.sum_insert n, logDeriv_mul_eq_add_of_ne_zero δ h.1 (Finset.prod_ne_zero_iff.2 h.2), i h.2]
end
def abvBallAddSubgroup {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {C : ℝ} (c : 1 ≤ C) : AddSubgroup F :=
  ⟨⟨⟨{a | v a ≤ C}, abv_add_le_of_le_of_le na⟩, v.map_zero.trans_le (zero_le_one.trans c)⟩, fun {a} h => (v.map_neg a).trans_le h⟩
theorem exists_logDeriv_add_eq_sum_div₂ {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {O : Subgroup Y.Q} {P : ValuationSubring T.KK → Prop} {t : T.KK} (H : mxH T v O P t) [Fintype (Y.Q ⧸ O)]
    (δ : Derivation (Qb p) T.KK T.KK) (dR : ∀ a ∈ regularAtPlacesSubring P, δ a ∈ regularAtPlacesSubring P) {B : ℝ} (b1 : 1 ≤ B) (dL : ∀ a ∈ fx (Qb p) T.af O, δ a ∈ fx (Qb p) T.af O ∧ v (δ a) ≤ B * v a) :
    ∃ C : ℝ, B ≤ C ∧ ∀ y ≠ 0, (∀ d ∈ O, ∃ c : Qb p, c ≠ 0 ∧ T.af d y = c • y) → ∃ η ∈ fx (Qb p) T.af O, v η ≤ C ∧ ∀ Z : T.KK → Prop, ¬ Z 0 → (∀ e : Y.Q ⧸ O → T.KK, (∀ q, e q ∈ regularAtPlacesSubring P) → ∑ q, e q = 1 → ∃ q, Z (e q)) →
      ∃ g ∈ fx (Qb p) T.af O, ∃ (S : Finset (Qb p)) (u r : Qb p → T.KK) (N : ℕ), (∀ c, Z (u c) ∧ u c ∈ regularAtPlacesSubring P ∧ u c ∈ fx (Qb p) T.af O ∧ v (u c) ≤ C) ∧ (∀ c ∈ S, r c ∈ regularAtPlacesSubring P ∧ r c ∈ fx (Qb p) T.af O ∧ v (r c) ≤ C) ∧
        g ≠ 0 ∧ g * y ∈ regularAtPlacesSubring P ∧ (∏ c ∈ S, u c) ^ N / (g * y) ∈ regularAtPlacesSubring P ∧ δ g / g + η = ∑ c ∈ S, r c / u c := by
  obtain ⟨C, c1, h⟩ := exists_fibre_valuation_eq_zpow H
  have c2 : C ≤ C * B := le_mul_of_one_le_right (zero_le_one.trans c1) b1
  have c3 : C * B ≤ C * (C * B) := le_mul_of_one_le_left (by positivity) c1
  have c4 := c1.trans (c2.trans c3)
  refine ⟨C * (C * B), (le_mul_of_one_le_left (zero_le_one.trans b1) c1).trans c3, fun y y0 hy => ?_⟩
  choose e n e1 e2 e3 using h y y0 hy
  obtain ⟨S, hS⟩ := (H.fn y0).exists_finset
  obtain ⟨t', ht⟩ : ∃ t' : Qb p → T.KK, ∀ c, t - algebraMap _ _ c = t' c := ⟨_, fun _ => rfl⟩
  have tL : ∀ c, t' c ∈ fx (Qb p) T.af O := fun c => ht c ▸ sub_mem ((tower_mem_fixedField_iff T _ _).2 fun d _ => H.tM d) (IntermediateField.algebraMap_mem _ c)
  have t1 : ∀ c ∈ S, v (t' c) = 1 := fun c m => ((hS c).1 m).elim fun _ k => ht c ▸ abv_sub_algebraMap_eq_one₂ H k.1 k.2.1
  have t0 : ∀ c ∈ S, t' c ≠ 0 := fun c m => v.ne_zero_iff.1 (t1 c m ▸ one_ne_zero)
  have t2 : ∀ c ∈ S, ∀ q, v (e c q * (δ (t' c) / t' c)) ≤ C * B := fun c m q => by
    rw [map_mul, map_div₀, t1 c m, div_one]
    exact mul_le_mul (e2 c q).2.2 (by simpa [t1 c m] using (dL _ (tL c)).2) (v.nonneg _) (zero_le_one.trans c1)
  have t3 : ∀ c q, e c q * (δ (t' c) / t' c) ∈ fx (Qb p) T.af O := fun c q => mul_mem (e2 c q).2.1 (div_mem (dL _ (tL c)).1 (tL c))
  refine ⟨∑ c ∈ S, ∑ q, n c q • (e c q * (δ (t' c) / t' c)), sum_mem fun c _ => sum_mem fun q _ => zsmul_mem (t3 c q) _,
    sum_mem (S := abvBallAddSubgroup H.na c4) fun c m => sum_mem fun q _ => zsmul_mem ((t2 c m q).trans c3) _, fun Z z0 hZ => ?_⟩
  choose κ hκ using fun c => hZ (e c) (fun q => (e2 c q).1) (e1 c)
  have u0 : ∀ c, e c (κ c) ≠ 0 := fun c o => z0 (o ▸ hκ c)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ c ∈ S, ∀ q q', n c q - n c q' ≤ N := ⟨S.sup fun c => Finset.univ.sup fun i : (Y.Q ⧸ O) × (Y.Q ⧸ O) => (n c i.1 - n c i.2).toNat, fun c m q q' =>
    Int.toNat_le.1 (Finset.le_sup_of_le m (Finset.le_sup_of_le (Finset.mem_univ (q, q')) le_rfl))⟩
  have U0 := Finset.prod_ne_zero_iff.2 fun c (_ : c ∈ S) => u0 c
  have T0 := Finset.prod_ne_zero_iff.2 fun c m => zpow_ne_zero (-n c (κ c)) (t0 c m)
  have K : ∀ V, P V → V.valuation ((∏ c ∈ S, e c (κ c)) ^ N) ≤ V.valuation ((∏ c ∈ S, t' c ^ (-n c (κ c))) * y) ∧ V.valuation ((∏ c ∈ S, e c (κ c)) ^ N) ≤ (V.valuation ((∏ c ∈ S, t' c ^ (-n c (κ c))) * y))⁻¹ := fun V k => by
    have l : ∀ s : Finset (Qb p), V.valuation (∏ c ∈ s, e c (κ c)) ≤ 1 := fun s => (V.valuation_le_one_iff _).2 (prod_mem fun c _ => (e2 c _).1 V k)
    obtain ⟨c, -, o⟩ := H.t2 k
    have := valuation_prod_sub_algebraMap_zpow₂ H k o S fun c => -n c (κ c)
    obtain ⟨q, q1, q2⟩ := e3 c V k o
    have ur := H.ur k o
    simp only [mxE, ht] at this q1 ur o
    rw [map_mul, map_pow, this]
    split_ifs with m
    · have p0 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 (t0 c m))
      rw [q1, ← zpow_add₀ p0.ne', ← zpow_neg]
      obtain rfl | j := eq_or_ne (κ c) q
      · simpa using pow_le_one' (l S) N
      have : V.valuation (∏ c ∈ S, e c (κ c)) ^ N ≤ V.valuation (t' c) ^ (N : ℤ) := by
        rw [zpow_natCast, ← Finset.prod_erase_mul _ _ m, map_mul]
        exact pow_le_pow_left' ((mul_le_of_le_one_left' (l _)).trans (ur _ (q2 _ j))) N
      have := hN c m q (κ c)
      have := hN c m (κ c) q
      constructor <;> exact le_trans ‹_› (zpow_le_zpow_right_of_le_one₀ p0 o.le (by omega))
    · rw [show V.valuation y = 1 from by_contra fun j => m ((hS c).2 ⟨V, k, by rwa [mxE, ht], j⟩)]
      simpa using pow_le_one' (l S) N
  refine ⟨(∏ c ∈ S, e c (κ c)) ^ N * ∏ c ∈ S, t' c ^ (-n c (κ c)), mul_mem (pow_mem (prod_mem fun c _ => (e2 c _).2.1) _) (prod_mem fun c _ => zpow_mem (tL c) _), S, fun c => e c (κ c),
    fun c => N • δ (e c (κ c)) + ∑ q, (n c q - n c (κ c)) • (e c (κ c) * (e c q * (δ (t' c) / t' c))), N + N, fun c => ⟨hκ c, (e2 c _).1, (e2 c _).2.1, (e2 c _).2.2.trans (c2.trans c3)⟩,
    fun c m => ⟨add_mem (nsmul_mem (dR _ (e2 c _).1) _) (sum_mem fun q _ => ?_), add_mem (nsmul_mem (dL _ (e2 c _).2.1).1 _) (sum_mem fun q _ => zsmul_mem (mul_mem (e2 c _).2.1 (t3 c q)) _),
      (abvBallAddSubgroup H.na c4).add_mem (nsmul_mem ((dL _ (e2 c _).2.1).2.trans (le_trans ?_ c3)) _) (sum_mem fun q _ => zsmul_mem ((v.map_mul _ _).trans_le (mul_le_mul (e2 c _).2.2 (t2 c m q) (v.nonneg _) (zero_le_one.trans c1))) _)⟩,
    mul_ne_zero (pow_ne_zero _ U0) T0, fun V k => ?_, fun V k => ?_, ?_⟩
  · obtain rfl | j := eq_or_ne (κ c) q
    · simp
    have := mul_mem (div_sub_mem_regularAtPlacesSubring H (c := c) (mul_mem (e2 c (κ c)).1 (e2 c q).1) fun V k o => by
      obtain ⟨q', -, q2⟩ := e3 c V k o
      rw [map_mul]
      obtain rfl | j' := eq_or_ne q q'
      · exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 ((e2 c _).1 V k))).trans_lt (q2 _ j)
      · exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ((e2 c _).1 V k))).trans_lt (q2 _ j')) (dR _ (sub_algebraMap_mem_regularAtPlacesSubring₃ H c))
    rw [ht] at this
    exact zsmul_mem (by convert this using 1; ring) _
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (e2 c _).2.2 (zero_le_one.trans b1)
  · rw [← V.valuation_le_one_iff, mul_assoc, map_mul]
    exact (mul_le_mul_left (K V k).2 _).trans (inv_mul_le_one_of_le₀ le_rfl zero_le)
  · rw [← V.valuation_le_one_iff, mul_assoc, pow_add, mul_div_mul_left _ _ (pow_ne_zero _ U0), map_div₀]
    exact div_le_one_of_le₀ (K V k).1 zero_le
  · rw [logDeriv_mul_eq_add_of_ne_zero δ (pow_ne_zero _ U0) T0, derivation_pow_div δ U0, logDeriv_finset_prod_eq_sum δ S fun c _ => u0 c, logDeriv_finset_prod_eq_sum δ S fun c m => zpow_ne_zero _ (t0 c m), Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c m => ?_
    simp only [← mul_smul_comm _ (e c (κ c)), ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ (u0 c)]
    simp only [derivation_zpow_div δ (t0 c m), zsmul_eq_mul, nsmul_eq_mul, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e1]
    push_cast; ring
theorem poleRemovalLemma_of (ds : ResidueDiscLemma) (pt : DiscPointsLemma) (sh : SheetsOfOneRadius₂) : PoleRemovalLemma := by
  intro p hp Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi hζ W s co
  obtain ⟨s0, t, H⟩ := deriv_ne_zero_and_exists_disc_parameter ds pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi hζ W s co
  obtain ⟨p1, -, p3, -⟩ := pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi hζ W s co
  obtain ⟨ρ, r0, sh⟩ := sh p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi hζ W s co
  have : Finite (Y.Q ⧸ O.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ O.isOpen
  have := Fintype.ofFinite (Y.Q ⧸ O.toSubgroup)
  have sm := gd.1.2.2.2.2
  simp only [dx, v.map_one, mul_one] at sm
  obtain ⟨B, b1, hB⟩ := exists_abv_deriv_le_mul_on_fixedField H fun a m => (sm a m).2
  obtain ⟨δ, hδ⟩ : ∃ δ : Derivation (Qb p) T.KK T.KK, ∀ a, D a / D s = δ a := ⟨(D s)⁻¹ • D, fun a => by simp [div_eq_inv_mul]⟩
  have eR : DiscRegularFunctions₂ T x W = regularAtPlacesSubring (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W) := Set.ext p3
  have et : ∀ z a, ty T D s z a = fun n => z (δ^[n] a) / n.factorial := fun z a => by ext n; simp only [ty, hδ]
  simp only [IsFormApproximation, hδ, et, eR, SetLike.mem_coe] at p1 sh ⊢
  have dL : ∀ a ∈ fx (Qb p) T.af O, δ a ∈ fx (Qb p) T.af O ∧ v (δ a) ≤ max 1 (B / v (D s)) * v a := fun a m => by
    rw [← hδ, map_div₀]
    refine ⟨div_mem ((tower_mem_fixedField_iff T _ _).2 fun d o => by rw [← derivation_act_comm T D fun a m => (sm a m).1, (tower_mem_fixedField_iff T _ _).1 m d o]) (tower_fixedField_top_le T _ (sm s co.2.2.1).1), le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (v.nonneg a))⟩
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hB a m) (v.nonneg _)
  obtain ⟨C, c0, hC⟩ := exists_logDeriv_add_eq_sum_div₂ H δ p1 (le_max_left _ _) dL
  have c1 : 1 ≤ C := (le_max_left _ _).trans c0
  have lg : ∀ a ∈ fx (Qb p) T.af O, v (δ a / a) ≤ C := fun a m => by
    rw [map_div₀]; exact div_le_of_le_mul₀ (v.nonneg _) (by positivity) ((dL a m).2.trans (mul_le_mul_of_nonneg_right c0 (v.nonneg a)))
  have c2 : C ≤ (v (D s) + 1) * C := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (v.nonneg _))
  refine ⟨ρ / C, by positivity, (v (D s) + 1) * C, fun l m y cl km => ?_⟩
  have pp : (0 : ℝ) < p ^ m := pow_pos (Nat.cast_pos.2 hp.out.pos) m
  have vp : ∀ {a}, v a ≤ C → v ((p ^ m : ℕ) * a) ≤ C / p ^ m := fun h => by
    rw [map_mul, Nat.cast_pow, map_pow, ← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p, inv_pow, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right h pp.le
  have z1 (n) := (hζ n).1.pow_eq_one
  have z0 (n) := (hζ n).1.ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have y0 := km.1
  obtain ⟨η, mη, vη, hη⟩ := hC y y0 fun d o => ⟨_, pow_ne_zero _ (z0 m), km.2 ⟨d, o⟩⟩
  have mF : y ^ p ^ m ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, km.2 ⟨d, o⟩, smul_pow, pow_right_comm, z1, one_pow, one_smul]
  have mR : (p ^ m : ℕ) * (δ y / y - η) ∈ regularAtPlacesSubring (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W) := mul_mem (natCast_mem _ _) fun V k => by
    obtain ⟨g, -, S, u, r, N, h1, h2, g0, h3, h4, h5⟩ := hη (V.valuation · = 1) (by simp) fun e i j => by_contra fun o => by
      simpa [j] using V.valuation.map_sum_lt (s := Finset.univ) one_ne_zero fun q _ => ((V.valuation_le_one_iff _).2 (i q V k)).lt_of_ne fun w => o ⟨q, w⟩
    have dv : ∀ a ∈ V, ∀ b, 1 ≤ V.valuation b → a / b ∈ V := fun a i b j => by
      rw [← V.valuation_le_one_iff, map_div₀] at *; exact div_le_one_of_le₀ (i.trans j) zero_le
    rw [show δ y / y - η = δ (g * y) / (g * y) - ∑ c ∈ S, r c / u c by rw [logDeriv_mul_eq_add_of_ne_zero δ g0 y0, ← h5]; ring]
    refine sub_mem (dv _ (p1 _ h3 V k) _ ?_) (sum_mem fun c i => dv _ ((h2 c i).1 V k) _ (h1 c).1.ge)
    have := (V.valuation_le_one_iff _).2 (h4 V k)
    rwa [map_div₀, map_pow, map_prod, Finset.prod_eq_one fun c _ => (h1 c).1, one_pow, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (mul_ne_zero g0 y0)))] at this
  refine ⟨_, ⟨mR, ?_, cl, (eventually_ge_atTop m).mono fun n le w hw => ?_⟩, ?_, fun z pn => ?_⟩
  · rw [mul_sub, ← derivation_pow_div δ y0]
    exact sub_mem (div_mem (dL _ mF).1 mF) (mul_mem (natCast_mem _ _) mη)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    have c : ζ (m + j) ^ p ^ j = ζ m := by
      clear le hw
      induction j with
      | zero => simp
      | succ j i => rw [pow_succ', pow_mul, ← add_assoc, (hζ _).2, i]
    have f : w ^ p ^ j * y ^ (-1 : ℤ) ∈ fx _ T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => by
      rw [zpow_neg_one, ← div_eq_mul_inv, map_div₀, map_pow, km.2 ⟨d, o⟩, hw.2 ⟨d, o⟩, smul_pow, pow_right_comm, c, ← pow_appr_eq_pow_of_toZModPow_eq (z1 m) ((PadicInt.cast_toZModPow m _ le _).symm.trans (ZMod.cast_natCast (pow_dvd_pow p le) _)),
        Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ (z0 m)))]
    have := mul_le_mul_of_nonneg_left (vp (abv_add_le_of_le_of_le na (lg _ f) vη)) (v.nonneg (D s))
    rw [← map_mul, logDeriv_mul_eq_add_of_ne_zero δ (pow_ne_zero _ hw.1) (zpow_ne_zero _ y0), derivation_pow_div δ hw.1, derivation_zpow_div δ y0] at this
    refine ((congrArg v ?_).trans_le this).trans_lt (by rw [← mul_div_assoc]; gcongr; exact lt_add_one _)
    rw [(div_eq_iff s0).1 (hδ w)]; push_cast; ring
  · rw [mul_sub, ← derivation_pow_div δ y0, ← nsmul_eq_mul]
    exact (abv_sub_le_of_le_of_le na (lg _ mF) (nsmul_mem (S := abvBallAddSubgroup na c1) vη _)).trans c2
  obtain ⟨τ, hτ⟩ := exists_ringHom_taylor_series δ p1 (z := z) (by simpa [PadicComplex.coe_eq] using pn.1 1) (by simpa only [eR, SetLike.mem_coe] using pn.2.1)
  have zc : ∀ a, constantCoeff (τ a) = z a := fun a => by simp [hτ]
  obtain ⟨g, mg, S, u, r, N, h1, h2, g0, h3, h4, h5⟩ := hη (1 ≤ ‖z ·‖) (by simp [show z 0 = 0 by simpa using (zc 0).symm]) fun e i j => by
    obtain ⟨q, -, o⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty fun q => constantCoeff (τ ⟨_, i q⟩)
    rw [← map_sum, ← map_sum, show ∑ q, (⟨_, i q⟩ : regularAtPlacesSubring _) = 1 from Subtype.ext (by simpa using j), map_one, map_one, norm_one, zc] at o
    exact ⟨q, o⟩
  have u0 : ∀ c, constantCoeff (τ ⟨_, (h1 c).2.1⟩) ≠ 0 := fun c => by rw [zc]; exact norm_pos_iff.1 (one_pos.trans_le (h1 c).1)
  have f0 : constantCoeff (τ (⟨_, h3⟩ ^ p ^ m)) ≠ 0 := by
    have : constantCoeff (τ ((∏ c ∈ S, ⟨_, (h1 c).2.1⟩) ^ N)) ≠ 0 := by rw [map_pow, map_pow, map_prod, map_prod]; exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => u0 c)
    rw [show (∏ c ∈ S, (⟨_, (h1 c).2.1⟩ : regularAtPlacesSubring _)) ^ N = ⟨_, h4⟩ * ⟨_, h3⟩ from Subtype.ext (by simp [div_mul_cancel₀ _ (mul_ne_zero g0 y0)]), map_mul, map_mul] at this
    rw [map_pow, map_pow]; exact pow_ne_zero _ (right_ne_zero_of_mul this)
  let G : AddSubmonoid T.KK :=
    { carrier := {a | ∃ u r φ, τ u ≠ 0 ∧ r.1 = u.1 * a ∧ τ r = τ u * φ ∧ ∀ n, ‖coeff n φ‖ * (ρ / C) ^ n ≤ C / p ^ m}
      zero_mem' := ⟨1, 0, 0, by simp, by simp, by simp, fun n => by simp; positivity⟩
      add_mem' := fun ⟨u, r, φ, a, b, c, d⟩ ⟨u', r', φ', a', b', c', d'⟩ => ⟨u * u', r * u' + r' * u, φ + φ', by rw [map_mul]; exact mul_ne_zero a a', by push_cast; rw [b, b']; ring,
        by simp only [map_add, map_mul, c, c']; ring, fun n => by
          rw [map_add]
          rcases le_max_iff.1 (IsUltrametricDist.norm_add_le_max (coeff n φ) (coeff n φ')) with l | l
          exacts [le_trans (by gcongr) (d n), le_trans (by gcongr) (d' n)]⟩ }
  obtain ⟨a, b, φ, k1, k2, k3, k4⟩ : ∑ c ∈ S, (p ^ m : ℕ) * (r c / u c) ∈ G := sum_mem fun c i => by
    have mr := mul_mem (natCast_mem _ (p ^ m)) (h2 c i).1
    have e : τ ⟨_, mr⟩ = τ ⟨_, (h1 c).2.1⟩ * ((τ ⟨_, (h1 c).2.1⟩)⁻¹ * τ ⟨_, mr⟩) := by rw [← mul_assoc, PowerSeries.mul_inv_cancel _ (u0 c), one_mul]
    refine ⟨_, _, _, fun o => u0 c (by rw [o, map_zero]), ?_, e, norm_coeff_quotient_mul_pow_le r0 c1 e (fun n => ?_) (fun n => ?_) (by simpa [zc] using (h1 c).1)⟩
    · rw [mul_left_comm, mul_div_cancel₀ _ fun o => u0 c (by simp [show (⟨_, (h1 c).2.1⟩ : regularAtPlacesSubring _) = 0 from Subtype.ext o])]
    · rw [hτ, coeff_mk]; exact ((sh z pn).1 _ mr (mul_mem (natCast_mem _ _) (h2 c i).2.1) n).trans (vp (h2 c i).2.2)
    · rw [hτ, coeff_mk]; exact ((sh z pn).1 _ (h1 c).2.1 (h1 c).2.2.1 n).trans (h1 c).2.2.2
  refine ⟨g, mg, ?_⟩
  rintro _ rfl
  have mf := pow_mem h3 (p ^ m)
  refine ⟨mf, (zc ⟨_, mf⟩).symm.trans_ne f0, fun n => le_trans (Eq.trans_le ?_ (k4 n)) (by gcongr)⟩
  have e : b * ⟨_, mf⟩ = a * (⟨_, p1 _ mf⟩ - ⟨_, mR⟩ * ⟨_, mf⟩) := Subtype.ext (by
    have := (div_eq_iff (pow_ne_zero _ (mul_ne_zero g0 y0))).1 (derivation_pow_div δ (mul_ne_zero g0 y0) (p ^ m))
    rw [logDeriv_mul_eq_add_of_ne_zero δ g0 y0] at this
    simp only [Subring.coe_mul, AddSubgroupClass.coe_sub, k2, this, ← Finset.mul_sum, ← h5]
    ring)
  replace e := congrArg τ e
  rw [map_mul, map_mul, k3, mul_assoc, mul_right_inj' k1, map_sub, map_mul, eq_sub_iff_add_eq, ← add_mul] at e
  rw [← hτ ⟨_, p1 _ mf⟩, ← hτ ⟨_, mf⟩, ← e, mul_assoc, PowerSeries.mul_inv_cancel (τ ⟨_, mf⟩) f0, mul_one, map_add, hτ, coeff_mk, add_sub_cancel_right]
end ProPGrothendieck.CurveTowers.O
