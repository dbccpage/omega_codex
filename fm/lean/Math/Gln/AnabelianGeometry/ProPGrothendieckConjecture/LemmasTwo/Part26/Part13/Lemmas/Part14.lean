import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary comapRingAut)
open AbsoluteGrothendieck.L0 (Qb)
open Topology
theorem exists_openNormalSubgroup_of_eventually_nhds_one₄ {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {R : P → Prop} (h : ∀ᶠ d in 𝓝 1, R d) : ∃ U : OpenNormalSubgroup P, ∀ d ∈ U, R d := by
  obtain ⟨S, a, b, c⟩ := eventually_nhds_iff.1 h
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
  exact ⟨U, fun d m => a d (u m)⟩
theorem eventually_nhds_one_mem_of_isOpen {P : Type} [Group P] [TopologicalSpace P] {O : Subgroup P} (o : IsOpen (O : Set P)) : ∀ᶠ d in 𝓝 1, d ∈ O := o.mem_nhds O.one_mem
variable {p : ℕ} [hp : Fact p.Prime]
theorem one_lt_prime_cast_real₆ : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
theorem eq_rpow_div_of_pow_eq_rpow {a : ℝ} {t : ℝ} {n : ℕ} (a0 : 0 ≤ a) (n0 : n ≠ 0) (h : a ^ n = (p : ℝ) ^ t) : a = (p : ℝ) ^ (t / n) :=
  (pow_left_inj₀ a0 (by positivity) n0).1 (by rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (Nat.cast_ne_zero.2 n0)])
theorem prime_rpow_pow_eq_rpow_mul (t : ℝ) (n : ℕ) : ((p : ℝ) ^ t) ^ n = (p : ℝ) ^ (t * n) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
theorem norm_prime_eq_rpow_neg_one : ‖(p : Qb p)‖ = (p : ℝ) ^ (-1 : ℝ) := ProPGrothendieck.CurveTowers.R.hasValuationEq_prime_one
theorem exists_norm_eq_prime_rpow_neg_rat (t : ℚ) : ∃ κ : Qb p, ‖κ‖ = (p : ℝ) ^ (-(t : ℝ)) := by
  obtain ⟨κ, h⟩ := IsAlgClosed.exists_pow_nat_eq ((p : Qb p) ^ t.num) t.den_pos
  refine ⟨κ, (eq_rpow_div_of_pow_eq_rpow (t := -t.num) (norm_nonneg _) t.den_nz ?_).trans (by rw [neg_div, Rat.cast_def])⟩
  rw [← norm_pow, h, norm_zpow, norm_prime_eq_rpow_neg_one, ← Real.rpow_intCast, ← Real.rpow_mul (by positivity), neg_one_mul]
theorem norm_primitiveRoot_sub_one_pow_eq_rpow {z : Qb p} {k : ℕ} (h : IsPrimitiveRoot z (p ^ (k + 1))) (J : ℕ) : ‖z - 1‖ ^ J = (p : ℝ) ^ (-(J / ((p - 1) * p ^ k)) : ℝ) := by
  have := ProPGrothendieck.CurveTowers.W.norm_one_sub_primitiveRoot_pow_totient h
  rw [Nat.totient_prime_pow_succ hp.out, norm_prime_eq_rpow_neg_one, norm_sub_rev] at this
  rw [eq_rpow_div_of_pow_eq_rpow (norm_nonneg _) (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (Nat.sub_ne_zero_of_lt hp.out.one_lt)) this, prime_rpow_pow_eq_rpow_mul, Nat.cast_mul, Nat.cast_pred hp.out.pos]
  congr 1
  push_cast
  ring
theorem exists_pos_forall_lt_prime_rpow_neg {δ : ℝ} (h : δ < 1) : ∃ η > (0 : ℝ), ∀ t ≤ η, δ < (p : ℝ) ^ (-t) := by
  have c : Continuous fun t : ℝ => (p : ℝ) ^ (-t) := (Real.continuous_const_rpow (one_pos.trans one_lt_prime_cast_real₆).ne').comp continuous_neg
  obtain ⟨η, a, b⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Set.Ioi 0) ((c.tendsto' 0 1 (by simp)).eventually_const_lt h)).and self_mem_nhdsWithin).exists
  exact ⟨η, b, fun t l => a.trans_le (Real.rpow_le_rpow_of_exponent_le one_lt_prime_cast_real₆.le (neg_le_neg l))⟩
theorem eventually_div_prime_pow_lt (x : ℝ) {η : ℝ} (h : 0 < η) : ∀ᶠ a : ℕ in atTop, x / p ^ a < η := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_prime_cast_real₆).const_div_atTop x).eventually_lt_const h
variable {X : Fr p} {ζ : ℕ → Qb p} {N U O : Subgroup X.P} {τ : X.P →* Multiplicative ℤ_[p]} {m ξ h h' : X.T.KK} {γ γ' : ℝ} {a a' : ℕ} {g φ : ℕ → X.T.KK} {l κ : Qb p}
theorem isFormOfClassKillingN_mono (c : IsFormOfClassKillingN X ζ N U ξ γ) (o : γ ≤ γ') : IsFormOfClassKillingN X ζ N U ξ γ' := ⟨c.1, c.2.imp fun _ b => ⟨b.1, leafData_mono_radius b.2 o⟩⟩
theorem isCompatibleRootSystem_mono (c : IsCompatibleRootSystem X τ γ a g) (o : γ ≤ γ') (i : a ≤ a') : IsCompatibleRootSystem X τ γ' a' g := fun b j => (c b (i.trans j)).imp_right fun k => k.trans (mul_le_mul_of_nonneg_right o (by positivity))
theorem layerField_gt (c : IsTowerOfRatios X ζ N τ m γ g) (o : γ ≤ γ') : IsTowerOfRatios X ζ N τ m γ' g := let ⟨a, b, c, d, e, f, i, j⟩ := c; ⟨a, isCompatibleRootSystem_mono b o le_rfl, c, d, e, f, isFormOfClassKillingN_mono i o, fun x y => isFormOfClassKillingN_mono (j x y) o⟩
theorem normsHaveLeadingTerm_mono (c : NormsHaveLeadingTerm X τ O γ a φ l h) (o : γ ≤ γ') (i : a ≤ a') : NormsHaveLeadingTerm X τ O γ' a' φ l h := let ⟨a, b, β, c, H, d, e, f⟩ := c; ⟨a, b, β, c, H, d, isCompatibleRootSystem_mono e o i, fun x y => f x (i.trans y)⟩
theorem cl_of_le {N' : Subgroup X.P} (c : IsFormOfClassKillingN X ζ N U ξ γ) (o : N' ≤ N) : IsFormOfClassKillingN X ζ N' U ξ γ := ⟨c.1, c.2.imp fun _ b => ⟨⟨o.trans b.1.1, b.1.2.1, fun d i => b.1.2.2 d (o i)⟩, b.2⟩⟩
theorem abv_smul_eq_norm_mul_of_Nv {w : AbsoluteValue X.T.KK ℝ} (n : NormalizedValueCondition p w) (c : Qb p) (y : X.T.KK) : w (c • y) = ‖c‖ * w y := by rw [Algebra.smul_def, map_mul, n.2]
theorem Xm_of_cv_sub_lt_one {J : Type} {s : J → X.P} (c : ScaledRootIsLeadingTerm X ζ s N U κ a h) (o : ∀ j, cv X (s j) (h - h') < 1) : ScaledRootIsLeadingTerm X ζ s N U κ a h' := c.imp fun μ b => ⟨b.1, fun j => by
  have n := (exists_element_for_conjugate_value (s j)).elim fun _ y => y.1
  rw [← sub_add_sub_cancel _ (κ ^ p ^ a • h), ← smul_sub]
  exact (n.1 _ _).trans_lt (max_lt (b.2 j) (by rw [abv_smul_eq_norm_mul_of_Nv n, norm_pow]; exact mul_lt_of_lt_one_right (((cv X (s j)).nonneg _).trans_lt (b.2 j)) (o j)))⟩
theorem nonarch_le_and_pow_sub_pow_lt {w : AbsoluteValue X.T.KK ℝ} (n : IsNonarchimedean w) {x y : X.T.KK} {r : ℝ} (b : w y ≤ r) (c : w (x - y) < r) (k : ℕ) : w x ≤ r ∧ w (x ^ k - y ^ k) < r ^ k := by
  have r0 := (w.nonneg _).trans_lt c
  have e : w x ≤ r := by rw [← sub_add_cancel x y]; exact (n _ _).trans (max_le c.le b)
  refine ⟨e, ?_⟩
  induction k with
  | zero => simp
  | succ k i =>
    rw [show _ - _ = (x ^ k - y ^ k) * x + y ^ k * (x - y) by ring, pow_succ]
    refine (n _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_mul_of_nonneg_left e (w.nonneg _)).trans_lt (mul_lt_mul_of_pos_right i r0)
    · exact (mul_le_mul_of_nonneg_right (map_pow w y k ▸ pow_le_pow_left₀ (w.nonneg _) b k) (w.nonneg _)).trans_lt (mul_lt_mul_of_pos_left c (pow_pos r0 k))
theorem exists_openSubgroup_Cl_pow_sub_smul_lt (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (c : GoodReductionTowerFrames.ScaledRootLeadingTerm X ζ U N κ a h) : ∃ (W : OpenSubgroup X.P) (ξ : _), W.toSubgroup ≤ U ∧ IsFormOfClassKillingN X ζ N W.toSubgroup ξ ‖κ‖ ∧ X.v ξ ≤ ‖κ‖ ∧ X.v (ξ ^ p ^ a - κ ^ p ^ a • h) < ‖κ‖ ^ p ^ a := by
  obtain ⟨μ, ⟨W, e, -, b, c, d⟩, f⟩ := c
  obtain ⟨ξ, i, j, k⟩ := mk_mv z W.isOpen X.gd.1 (one_mul ‖κ‖ ▸ (d ()).2)
  obtain ⟨u, v⟩ := nonarch_le_and_pow_sub_pow_lt X.gd.1 (d ()).1 j (p ^ a)
  exact ⟨W, ξ, b, ⟨i, e, c, k⟩, u, by rw [← sub_add_sub_cancel _ (μ ^ p ^ a)]; exact (X.gd.1 _ _).trans_lt (max_lt v f)⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
