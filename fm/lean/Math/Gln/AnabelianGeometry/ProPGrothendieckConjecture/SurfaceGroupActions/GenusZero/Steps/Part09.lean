import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.IntegralFamilies

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Unique σ]
def exponentialPowerSeries (a : ℂ_[p]) : PS p σ := fun I => a ^ I default / (I default).factorial
theorem expSeries_add₃ (a b : ℂ_[p]) : (exponentialPowerSeries (a + b) : PS p σ) = exponentialPowerSeries a * exponentialPowerSeries b := MvPowerSeries.ext fun I => by
  rw [coeff_mul, Finsupp.unique_single I, Finsupp.antidiagonal_single, Finset.sum_map]
  simp only [coeff_apply, exponentialPowerSeries, Finsupp.single_eq_same, (Commute.all a b).add_pow', Finset.sum_div]
  refine Finset.sum_congr rfl fun x m => ?_
  simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_fst, Prod.map_snd, Finsupp.single_eq_same]
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, nsmul_eq_mul, Nat.cast_add_choose]
  field_simp [(Nat.cast_ne_zero (R := ℂ_[p])).2 (x.1 + x.2).factorial_ne_zero]
theorem expSeries_zero : (exponentialPowerSeries 0 : PS p σ) = 1 := MvPowerSeries.ext fun I => by
  rw [coeff_one]; split_ifs with h
  · simp [h, coeff_apply, exponentialPowerSeries]
  · simp [coeff_apply, exponentialPowerSeries, show I default ≠ 0 from fun e => h (Finsupp.unique_ext e)]
theorem norm_prime_pow_div_factorial_le_one₂ (k : ℕ) : ‖(p : ℂ_[p]) ^ k / k.factorial‖ ≤ 1 := by
  have h : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_pow, ← map_div₀, norm_algebraMap', norm_div, Padic.norm_p_pow,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 k.factorial_ne_zero), Padic.valuation_natCast]
  exact div_le_one_of_le₀ (zpow_le_zpow_right₀ h (by simpa using padicValNat_factorial_le p k)) (by positivity)
theorem IK_of_AN (an : LogarithmConvergenceBounds₂) : IK := by
  intro p _ X V f σ n _ _ _ g o h b
  obtain ⟨E, e⟩ : ∃ E : ℂ_[p] → X.Q → PS p σ, ∀ c q, E c q = if q ∈ V then exponentialPowerSeries (c * f q) else 0 := ⟨_, fun _ _ => rfl⟩
  have e2 : ∀ c, ∀ x ∈ V, ∀ y, E c (x * y) = E c x * E c y := fun c x m y => by
    by_cases u : y ∈ V <;> simp [e, m, u, V.mul_mem_cancel_left m]
    rw [h.2.2 x m y u, mul_add, expSeries_add₃]
  have m : ∀ x q y, (g x)⁻¹ * q * g y ∈ V ↔ (g y : X.Q ⧸ V) = (q⁻¹ * g x : X.Q) := fun x q y => by rw [eq_comm, QuotientGroup.eq]; simp
  obtain ⟨R, r⟩ : ∃ R : ℂ_[p] → X.Q →* Matrix n n (PS p σ), ∀ c q k l, R c q k l = E c ((g k)⁻¹ * q * g l) :=
    ⟨fun c => ⟨⟨fun q => of fun x y => E c ((g x)⁻¹ * q * g y), Matrix.ext fun x y => by
      obtain rfl | u := eq_or_ne x y
      · simp [e, show f 1 = 0 by simpa using h.2.2 1 V.one_mem 1 V.one_mem, expSeries_zero]
      · rw [one_apply_ne u]; exact (e _ _).trans (if_neg fun w => u (b.1 (by simpa using ((m _ _ _).1 w).symm)))⟩, fun a d => Matrix.ext fun x y => by
      obtain ⟨z, w⟩ := b.2 (a⁻¹ * g x : X.Q)
      simp only [mul_apply, of_apply]
      rw [Finset.sum_eq_single z (fun v _ u => by rw [e, if_neg fun s => u (b.1 (((m _ _ _).1 s).trans w.symm)), zero_mul]) (by simp), ← e2 _ _ ((m _ _ _).2 w)]
      simp [mul_assoc]⟩, fun _ _ _ _ => rfl⟩
  have v : ∀ c q I, E c q I = if q ∈ V then (c * f q) ^ I default / (I default).factorial else 0 := fun c q I => by rw [e]; split_ifs <;> rfl
  have cl : IsClopen (V : Set X.Q) := ⟨V.isClosed_of_isOpen o, o⟩
  have lc : ∀ k l, IsLocallyConstant fun q => R 0 q k l 0 := fun k l => by
    simp only [r]
    refine IsLocallyConstant.comp_continuous (g := fun q => E 0 q 0) ?_ (by fun_prop)
    convert ((LocallyConstant.const X.Q (1 : ℂ_[p])).indicator cl).2 with q
    simp [v, Set.indicator]
  obtain ⟨P, u⟩ := in_tr an ((constantCoeff.mapMatrix : _ →+* Matrix n n ℂ_[p]).toMonoidHom.comp (R 0)) lc
  obtain ⟨M, m⟩ := (Set.finite_range fun x : n × n × n × n => ‖P⁻¹.1 x.1 x.2.1 * P.1 x.2.2.1 x.2.2.2‖).bddAbove
  obtain ⟨B, hB⟩ := (isCompact_range h.1.norm).bddAbove
  obtain ⟨t, t0, t1⟩ := NormedField.exists_norm_lt ℂ_[p] (show 0 < (max 1 M)⁻¹ / max 1 B by positivity)
  have t2 : ∀ q, ‖t * f q‖ ≤ (max 1 M)⁻¹ := fun q => (norm_mul_le_of_le le_rfl ((hB ⟨q, rfl⟩).trans (le_max_right 1 B))).trans ((le_div_iff₀ (by positivity)).1 t1.le)
  obtain ⟨ρ, s⟩ : ∃ ρ : X.Q →* Matrix n n (PS p σ), ∀ q, ρ q = P⁻¹.1.map C * R (p * t) q * P.1.map C :=
    ⟨(MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (GeneralLinearGroup.map (C : ℂ_[p] →+* PS p σ) P⁻¹))).toMonoidHom.comp (R _), fun _ => rfl⟩
  have w : ∀ q k l I, ρ q k l I = ∑ j, ∑ i, P⁻¹.1 k i * P.1 j l * R (p * t) q i j I := fun q k l I => by simpa [s] using ProPGrothendieck.SurfaceGroupOuterActions.M.in_co P⁻¹.1 P.1 1 (R (p * t) q) k l I
  have z : ∀ q k l, ρ q k l 0 = (P⁻¹.1 * (R 0 q).map constantCoeff * P.1) k l := fun q k l => by
    simp only [w, mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => (mul_right_comm _ _ _).trans (congrArg (_ * · * _) (show _ = R 0 q i j 0 by simp [r, v]))
  refine ⟨p * t, .map C P, ρ, mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (norm_pos_iff.1 t0), fun k l I => ⟨?_, fun q => ⟨?_, (congrArg norm (congrArg₂ (· - ·) (z q k l)
    (congrFun₂ (map_one (constantCoeff.mapMatrix : _ →+* Matrix n n ℂ_[p])) k l))).trans_lt (u q k l)⟩⟩, fun k l => ?_, fun q k l I => ?_⟩
  · simp only [w, r]
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => (Continuous.comp (g := fun q => E _ q I) ?_ (by fun_prop)).const_mul _
    simp only [v]
    exact .if (by simp [cl.frontier_eq]) (((h.1.const_mul _).pow _).div_const _) continuous_const
  · obtain rfl | y := eq_or_ne I 0
    · rw [z, ← sub_add_cancel (_ * P.1) 1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u q k l).le (by rw [one_apply]; split_ifs <;> simp))
    rw [w]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
      (norm_mul_le_of_le ((m ⟨(k, i, j, l), rfl⟩).trans (le_max_right 1 M)) ?_).trans mul_inv_le_one
    rw [r, v]; split_ifs
    · rw [mul_assoc, mul_pow, mul_div_right_comm, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (norm_prime_pow_div_factorial_le_one₂ _)).trans ((pow_le_of_le_one (norm_nonneg _) ((t2 _).trans (inv_le_one_of_one_le₀ (le_max_left _ _)))
        fun e => y (Finsupp.unique_ext e)).trans (t2 _))
    · simp
  · exact (funext (z · k l) : _ = _) ▸ (((IsLocallyConstant.iff_eventually_eq fun q => (R 0 q).map constantCoeff).2 fun q => (Filter.eventually_all.2 fun i =>
      Filter.eventually_all.2 fun j => (lc i j).eventually_eq q).mono fun _ => Matrix.ext).comp fun A => (P⁻¹.1 * A * P.1) k l :)
  · rw [← v, ← r, s]
    show (P.1.map C * (_ : Matrix n n (PS p σ)) * P⁻¹.1.map C : Matrix n n (PS p σ)) k l I = _
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (P.1.map C), ← Matrix.map_mul]
    simp
end ProPGrothendieck.SurfaceGroupOuterActions.K
