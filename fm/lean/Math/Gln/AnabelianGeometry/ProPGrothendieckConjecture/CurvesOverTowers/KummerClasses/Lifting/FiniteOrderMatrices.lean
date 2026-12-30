import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PadicInt Topology
variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime] {ζ : ℕ → Qb p} {σ : padicAbsGaloisGroup p} {x y : ℂ_[p]} {a b : ℤ_[r]}
theorem k1_p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem k1_nz (a : ℤ_[p]) : ‖zC p a‖ = ‖a‖ := padicComplex_norm_algebraMap _
theorem k1_sz (σ : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ • zC p a = zC p a := padicAbsGalois_smul_algebraMap σ _
theorem k1_div (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a / b) = σ • a / σ • b := map_div₀ (galoisExtendCompletion σ) a b
theorem k1_fz (z : IsCompatibleRootsOfUnity₃ r ζ) (h : HasKummerExponent ζ σ x a) (m : ℕ) : σ (ζ m) = ζ m := (algebraMap (Qb p) ℂ_[p]).injective ((padicAbsGalois_smul_coe σ _).symm.trans ((smul_eq_self_of_Ka z h).2 m))
variable (hp : p ≠ 2) (z : IsCompatibleRootsOfUnity₃ r ζ)
include hp z
theorem k1_ex (f : ∀ m, σ (ζ m) = ζ m) (n : x ≠ 0) (e : σ • x = x) : ∃ a : ℤ_[r], HasKummerExponent ζ σ x a := (((kummerExponentsExist_holds p hp r).2 ζ z σ x).1 f n e).exists
theorem hasKummerExponent_unique (h : HasKummerExponent ζ σ x a) (k : HasKummerExponent ζ σ x b) : a = b := (((kummerExponentsExist_holds p hp r).2 ζ z σ x).1 (k1_fz z h) h.1 (smul_eq_self_of_Ka z h).1).unique h k
theorem k1_mul (h : HasKummerExponent ζ σ x a) (k : HasKummerExponent ζ σ y b) : HasKummerExponent ζ σ (x * y) (a + b) := (((kummerExponentsExist_holds p hp r).2 ζ z σ x).2 a b h).1 y k
theorem hasKummerExponent_galois_pow (h : HasKummerExponent ζ σ x a) (K : ℕ) : HasKummerExponent ζ (σ ^ K) x ((K : ℤ_[r]) * a) := by
  induction K with
  | zero => exact ⟨h.1, fun m y _ => (instMulSemiringActionAbsGaloisPadicComplex.one_smul y).trans (by simp)⟩
  | succ K ih => simpa only [pow_succ, Nat.cast_succ, add_one_mul] using (((kummerExponentsExist_holds p hp r).2 ζ z _ x).2 _ a ih).2.1 σ h
theorem hasKummerExponent_pow_succ (h : HasKummerExponent ζ σ x a) (n : ℕ) : HasKummerExponent ζ σ (x ^ (n + 1)) (((n : ℤ_[r]) + 1) * a) := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa only [pow_succ _ (n + 1), Nat.cast_succ, add_one_mul (n + 1 : ℤ_[r])] using k1_mul hp z ih h
theorem k1_q (h : HasKummerExponent ζ σ x a) (k : HasKummerExponent ζ σ y b) : HasKummerExponent ζ σ (x / y) (a - b) := by
  obtain ⟨c, e⟩ := k1_ex hp z (k1_fz z h) (div_ne_zero h.1 k.1) (by rw [k1_div, (smul_eq_self_of_Ka z h).1, (smul_eq_self_of_Ka z k).1])
  have := k1_mul hp z e k
  rw [div_mul_cancel₀ _ k.1] at this
  rwa [hasKummerExponent_unique hp z h this, add_sub_cancel_right]
theorem k1_tame (ne : r ≠ p) (h : σ ∈ padicInertiaSubgroup p) {J n : ℕ} (J0 : J ≠ 0) (k : HasKummerExponent ζ (σ ^ J) x a) (k' : HasKummerExponent ζ (σ ^ J) y a) (e : ‖x‖ = ‖(p : ℂ_[p]) ^ (n + 1) * y‖) : HasKummerExponent 1 σ p (0 : ℤ_[r]) := by
  obtain ⟨c, q⟩ := k1_ex hp z (σ := σ) (x := p) (fun m => padicInertiaSubgroup_fix_K0 ⟨σ, h⟩ _ (IntermediateField.subset_adjoin _ _ ⟨r ^ m, NeZero.pos _,
    fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((Fact.out : p.Prime).dvd_of_dvd_pow d)).symm, (z m).1.pow_eq_one⟩)) (NeZero.ne _) (map_natCast (galoisExtendCompletion σ) p)
  have u := k1_mul hp z (hasKummerExponent_pow_succ hp z (hasKummerExponent_galois_pow hp z q J) n) k'
  have := (((kummerExponentsExist_holds p hp r).2 ζ z _ _).2 _ 0 (k1_q hp z k u)).2.2.2 ne (pow_mem h J) (by rw [norm_div, e, div_self (norm_ne_zero_iff.2 u.1)])
  obtain rfl : c = 0 := by simpa [J0, Nat.cast_add_one_ne_zero] using this
  exact ⟨q.1, fun m y e => by simpa using q.2 m y e⟩
omit hp z
variable {φ : ℕ → ℂ_[p]} {ρ : ℝ}
theorem norm_coeff_mul_pow_le_inv_pow (h : Bd φ ρ) (n : ‖x‖ ≤ ρ) (k : ℕ) : ‖φ k * x ^ k‖ ≤ (p : ℝ)⁻¹ ^ k := by
  have := k1_p1 (p := p)
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), norm_mul, norm_pow, mul_assoc, ← mul_pow, mul_comm ‖x‖]
  exact (by gcongr : _ ≤ ‖φ k‖ * (p * ρ) ^ k).trans (h.2 k)
theorem summable_coeff_mul_pow_of_norm_le (h : Bd φ ρ) (n : ‖x‖ ≤ ρ) : Summable fun k => φ k * x ^ k :=
  .of_norm_bounded (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ k1_p1)) (norm_coeff_mul_pow_le_inv_pow h n)
theorem k1_th (h : Bd φ ρ) (o : 0 ≤ ρ) : Bd (th φ) ρ := ⟨by simp [th], fun k => le_trans (by
  rw [th, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ k)) (by positivity)) (h.2 k)⟩
theorem k1_sr (h : Bd φ ρ) (n : ‖x‖ ≤ ρ) (f : ∀ k, σ • φ k = φ k) : σ • ser φ x = ser φ (σ • x) :=
  ((summable_coeff_mul_pow_of_norm_le h n).map_tsum (galoisExtendCompletion σ) (galoisExtendCompletion_continuous σ)).trans (tsum_congr fun k => by rw [← padicAbsGalois_smul_def, padicComplex_galois_smul_mul₂, padicComplex_galois_smul_pow, f])
theorem norm_ser_le_inv (h : Bd φ ρ) (n : ‖x‖ ≤ ρ) : ‖ser φ x‖ ≤ (p : ℝ)⁻¹ := IsUltrametricDist.norm_tsum_le_of_forall_le fun k => by
  rcases k with _ | k
  · simp [h.1]
  · exact (norm_coeff_mul_pow_le_inv_pow h n _).trans (pow_le_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ k1_p1).le k.succ_ne_zero)
theorem eq_of_ser_eq_of_norm_eq (h : Bd φ ρ) (n : ‖x‖ ≤ ρ) (e : ‖y‖ = ‖x‖) (l : ‖x‖ < ‖φ 1‖ * (p * ρ) ^ 2) (q : ser φ x = ser φ y) : x = y := by
  by_contra ne
  have p1 := k1_p1 (p := p)
  have o := (norm_nonneg x).trans n
  have d k : ‖x ^ (k + 1) - y ^ (k + 1)‖ ≤ ‖x‖ ^ k * ‖x - y‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show x ^ (k + 1 + 1) - y ^ (k + 1 + 1) = x * (x ^ (k + 1) - y ^ (k + 1)) + y ^ (k + 1) * (x - y) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_mul, norm_pow, e]))
      rw [norm_mul, pow_succ' ‖x‖, mul_assoc]
      gcongr
  have s := (summable_coeff_mul_pow_of_norm_le h n).sub (summable_coeff_mul_pow_of_norm_le h (e.trans_le n))
  have t := s.sum_add_tsum_nat_add 2
  rw [(summable_coeff_mul_pow_of_norm_le h n).tsum_sub (summable_coeff_mul_pow_of_norm_le h (e.trans_le n)), sub_eq_zero.2 (show ∑' k, φ k * x ^ k = ∑' k, φ k * y ^ k from q), add_eq_zero_iff_eq_neg] at t
  have r0 : 0 < (p * ρ) ^ 2 := pos_of_mul_pos_right ((norm_nonneg _).trans_lt l) (norm_nonneg _)
  have b := IsUltrametricDist.norm_tsum_le_of_forall_le (f := fun k => φ (k + 2) * x ^ (k + 2) - φ (k + 2) * y ^ (k + 2)) (C := ‖x‖ / (p * ρ) ^ 2 * ‖x - y‖) fun k => by
    rw [← mul_sub, norm_mul]
    refine (mul_le_mul_of_nonneg_left (d _) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have : ‖x‖ ≤ p * ρ := n.trans (le_mul_of_one_le_left o p1.le)
    rw [le_div_iff₀ r0]
    calc _ = ‖φ (k + 2)‖ * (‖x‖ ^ k * (p * ρ) ^ 2) * ‖x‖ := by ring
      _ ≤ ‖φ (k + 2)‖ * ((p * ρ) ^ k * (p * ρ) ^ 2) * ‖x‖ := by gcongr
      _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) (pow_add (p * ρ) k 2 ▸ h.2 _)
  rw [← norm_neg, ← t] at b
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, sub_self, zero_add, pow_one, ← mul_sub, norm_mul, mul_zero] at b
  exact ((div_lt_iff₀ r0).2 l).not_ge (le_of_mul_le_mul_right b (norm_pos_iff.2 (sub_ne_zero.2 ne)))
def k1_N (σ : padicAbsGaloisGroup p) (c : ℤ_[p]ˣ) (n v : ℕ) (a z s : ℂ_[p]) : Prop :=
  σ • z = z ∧ σ • s = s ∧ ‖s‖ ≤ (p : ℝ)⁻¹ ∧ ‖z * a + zC p (p ^ v * c)‖ * p ^ (v + n + 1) ≤ 1 ∧ ‖s + zC p (p ^ v * c)‖ * p ^ (v + n + 1) ≤ 1
theorem norm_mul_pow_eq_one_of_norm_add_unit_le {c : ℤ_[p]ˣ} {n v : ℕ} (h : ‖x + zC p (p ^ v * c)‖ * p ^ (v + n + 1) ≤ 1) : ‖x‖ * p ^ v = 1 := by
  have p1 := k1_p1 (p := p)
  have e : ‖zC p (p ^ v * c)‖ * p ^ v = 1 := by rw [k1_nz, norm_mul, norm_units, norm_pow, norm_p, mul_one, inv_pow, inv_mul_cancel₀ (by positivity)]
  have l : ‖x + zC p (p ^ v * c)‖ < ‖-zC p (p ^ v * c)‖ := by
    refine lt_of_mul_lt_mul_right (h.trans_lt ?_) (by positivity)
    rw [norm_neg, add_assoc, pow_add, ← mul_assoc, e, one_mul]
    exact one_lt_pow₀ p1 n.succ_ne_zero
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne
  rw [add_neg_cancel_right, max_eq_right l.le, norm_neg] at this
  rwa [this]
theorem k1_df {w : ℂ_[p]} {δ : ℝ} (o : 0 ≤ δ) (h : ‖x + w‖ * δ ≤ 1) (k : ‖y + w‖ * δ ≤ 1) : ‖x - y‖ * δ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (x + w) (-(y + w))
  rw [norm_neg, show x + w + -(y + w) = x - y by ring] at this
  exact (mul_le_mul_of_nonneg_right this o).trans (by rw [max_mul_of_nonneg _ _ o]; exact max_le h k)
theorem k1_side (hp : p ≠ 2) (hz : IsCompatibleRootsOfUnity₃ p ζ) {c : ℤ_[p]ˣ} {n v K : ℕ} {a z s : Fin 2 → ℂ_[p]} {u : ℤ_[p]} {A B : Fin 2 → ℤ_[p]} (k : HasKummerExponent ζ σ (a 0 / a 1) u) (h : ∀ i, k1_N σ c n v (a i) (z i) (s i))
    (hA : ∀ i, HasKummerExponent ζ (σ ^ K) (z i) (A i)) (hB : ∀ i, HasKummerExponent ζ (σ ^ K) (exp (s i)) (B i)) : ∃ w : ℤ_[p], p ^ v * c.1 * (A 0 - A 1) + (B 0 - B 1) = K * p ^ v * (p ^ n * w - c.1 * u) := by
  have p1 := k1_p1 (p := p)
  choose A' a1 using fun i => k1_ex hp hz (k1_fz hz k) (hA i).1 (h i).1
  choose B' b1 using fun i => k1_ex hp hz (k1_fz hz k) (hB i).1 ((act_exp ex_holds₂ hp norm_one.le norm_padicAbsGalois_smul σ (h i).2.2.1).trans (congrArg exp (h i).2.1))
  have a0 : a 1 ≠ 0 := (div_ne_zero_iff.1 k.1).2
  have z0 := (hA 1).1
  obtain ⟨w, e⟩ := (((kummerExponentsExist_holds p hp p).2 ζ hz _ _).2 _ 0 (k1_q hp hz (k1_mul hp hz (a1 0) k) (a1 1))).2.2.1 rfl n (by
    rw [show z 0 * (a 0 / a 1) / z 1 - 1 = (z 0 * a 0 - z 1 * a 1) / (z 1 * a 1) by field_simp, norm_div, eq_inv_of_mul_eq_one_left (norm_mul_pow_eq_one_of_norm_add_unit_le (h 1).2.2.2.1), div_inv_eq_mul, mul_assoc, ← pow_add, ← add_assoc]
    exact k1_df (by positivity) (h 0).2.2.2.1 (h 1).2.2.2.1)
  obtain ⟨w', e'⟩ := (((kummerExponentsExist_holds p hp p).2 ζ hz _ _).2 _ 0 (k1_q hp hz (b1 0) (b1 1))).2.2.1 rfl (v + n) (by
    have l : ‖exp (s 1) - 1‖ < ‖(1 : ℂ_[p])‖ := by rw [exp_norm ex_holds₂ hp norm_one.le (h 1).2.2.1, norm_one]; exact (h 1).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ p1)
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne
    rw [sub_add_cancel, max_eq_right l.le, norm_one] at this
    rw [div_sub_one (b1 1).1, norm_div, this, div_one, ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ _ (h 0).2.2.1 (h 1).2.2.1).2.1]
    exact k1_df (by positivity) (h 0).2.2.2.2 (h 1).2.2.2.2)
  refine ⟨c * w + w', ?_⟩
  simp only [fun i => hasKummerExponent_unique hp hz (hA i) (hasKummerExponent_galois_pow hp hz (a1 i) K), fun i => hasKummerExponent_unique hp hz (hB i) (hasKummerExponent_galois_pow hp hz (b1 i) K)]
  linear_combination (K * p ^ v * c.1) * e + K * e'
theorem k1_gl (ne : r ≠ p) {k : ℕ} (N : Matrix (Fin k) (Fin k) ℤ_[p]) (h : Tendsto (fun j => N ^ r ^ j) atTop (𝓝 1)) : ∃ j, N ^ r ^ j = 1 := by
  have H ε (o : 0 < ε) : ∀ᶠ j in atTop, ∀ a b, ‖(N ^ r ^ j - 1) a b‖ < ε := eventually_all.2 fun a => eventually_all.2 fun b =>
    (Metric.tendsto_nhds.1 (((continuous_id.matrix_elem a b).tendsto _).comp h) ε o).mono fun j q => by simpa [dist_eq_norm] using q
  obtain ⟨j, q⟩ := (H 1 one_pos).exists
  refine ⟨j, sub_eq_zero.1 (Matrix.ext fun a b => norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε o => ?_))⟩
  obtain ⟨i, q', l⟩ := ((H ε o).and (eventually_ge_atTop j)).exists
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, pow_mul] at q'
  generalize N ^ r ^ j = M at q q'
  have m : (toZMod (p := p)).mapMatrix M = 1 := by
    rw [← sub_eq_zero, ← map_one (toZMod (p := p)).mapMatrix, ← map_sub]
    exact Matrix.ext fun a b => ker_toZMod.ge (mem_nonunits.2 (q a b))
  obtain ⟨S, e⟩ : IsUnit (∑ i ∈ Finset.range (r ^ d), M ^ i) := (Matrix.isUnit_iff_isUnit_det _).2 (by_contra fun n => by
    have : toZMod (Matrix.det _) = 0 := ker_toZMod.ge n
    simp only [RingHom.map_det, map_sum, map_pow, m, one_pow, Finset.sum_const, Finset.card_range] at this
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), Matrix.det_smul, Matrix.det_one, mul_one, Nat.cast_pow, ← pow_mul] at this
    exact ne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((ZMod.natCast_eq_zero_iff _ _).1 (pow_eq_zero_iff'.1 this).1)).symm)
  rw [← geom_sum_mul, ← e] at q'
  rw [← S.inv_mul_cancel_left (M - 1), Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg o.le fun c _ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _)).trans (q' _ _).le
end ProPGrothendieck.CurvesOverTowers
