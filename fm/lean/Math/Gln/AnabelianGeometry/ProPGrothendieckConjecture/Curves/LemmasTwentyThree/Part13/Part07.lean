import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part24

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) (vc : ∀ c : Qb p, w (algebraMap _ F c) = ‖c‖)
  {x : F} (hx : ∀ a : Qb p, ‖a‖ ≤ 1 → w (x - algebraMap _ F a) = 1)
include na vc hx
theorem unit_ball_valuation_condition : SurfaceActionWeightCriterion.LiesOverGaussPoint (unitBallValuationSubring₂ p) x (abvValuationSubring w na) :=
  ⟨fun a => show w (algebraMap _ F a) ≤ 1 ↔ ‖a‖ ≤ 1 by rw [vc], fun a h => by
    have e := hx a h
    exact valuation_eq_one_of_inv_mem₅ (show w _ ≤ 1 from e.le) (show w _ ≤ 1 by rw [map_inv₀, e, inv_one]) (w.pos_iff.1 (e ▸ one_pos))⟩
theorem c1_gl (t : Transcendental (Qb p) x) (f : Polynomial (Qb p)) (i : ℕ) : ‖f.coeff i‖ ≤ w (Polynomial.aeval x f) := by
  by_cases f0 : f = 0
  · simp [f0]
  obtain ⟨j, hj, mx⟩ := Finset.exists_max_image f.support (fun i => ‖f.coeff i‖) (Polynomial.nonempty_support_iff.2 f0)
  have c0 : f.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  have le : ‖f.coeff i‖ ≤ ‖f.coeff j‖ := by
    by_cases m : i ∈ f.support
    · exact mx i m
    · rw [Polynomial.notMem_support_iff.1 m, norm_zero]; exact norm_nonneg _
  refine le.trans (not_lt.1 fun l => ?_)
  have h1 := (((MarkedExtensions₂.M.gaussPoints_holds (Qb p) F x t (unitBallValuationSubring₂ p)).2 _ (unit_ball_valuation_condition na vc hx)).1 (Polynomial.C (f.coeff j)⁻¹ * f)).2
  have := h1.1 ((abvValuationSubring_valuation_lt_one_iff na _).2 (by
    rw [map_mul, Polynomial.aeval_C, map_mul, vc, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 c0), mul_one]; exact l)) j
  rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ c0, map_one] at this
  exact lt_irrefl _ this
omit na vc hx
theorem c1_tr {A : Subring F} {φ : A →+* (Qb p)⟦X⟧} {σ : F} (hs : σ ∈ A) (hX : φ ⟨σ, hs⟩ = X) (hC : ∀ (a : A) c, a.1 = algebraMap _ _ c → φ a = C c)
    (dv : ∀ a : A, ∃ (c : A) (b : A), c.1 = algebraMap _ F (coeff 0 (φ a)) ∧ a = c + ⟨σ, hs⟩ * b) (a : A) (M : ℕ) :
    ∃ b : A, a.1 = ∑ n ∈ Finset.range M, algebraMap _ F (coeff n (φ a)) * σ ^ n + σ ^ M * b.1 ∧ ∀ n, coeff n (φ b) = coeff (n + M) (φ a) := by
  induction M with
  | zero => exact ⟨a, by simp, fun n => rfl⟩
  | succ M ih =>
    obtain ⟨b, e, k⟩ := ih
    obtain ⟨c, b', hc, hb⟩ := dv b
    refine ⟨b', ?_, fun n => ?_⟩
    · rw [Finset.sum_range_succ, e, hb, Subring.coe_add, Subring.coe_mul, hc, k 0, zero_add]
      ring
    · have := congrArg (fun f => coeff (n + 1) (φ f)) hb
      simp only [map_add, map_mul, hX, hC c _ hc, coeff_succ_X_mul, coeff_C, Nat.succ_ne_zero, if_false, zero_add] at this
      rw [← this, k, add_assoc, add_comm 1 M]
include na vc hx
theorem isGreatest_norm_coeff_mul_pow (t : Transcendental (Qb p) x) {A : Subring F} {φ : A →+* (Qb p)⟦X⟧} {σ : F} {ϖ : Qb p} (ϖ1 : ‖ϖ‖ < 1) (e : ϖ • x = σ) (le1 : ∀ a ∈ A, w a ≤ 1)
    (tr : ∀ (a : A) M, ∃ b : A, a.1 = ∑ n ∈ Finset.range M, algebraMap _ F (coeff n (φ a)) * σ ^ n + σ ^ M * b.1 ∧ ∀ n, coeff n (φ b) = coeff (n + M) (φ a)) (a : A) :
    IsGreatest (Set.range fun n => ‖coeff n (φ a)‖ * ‖ϖ‖ ^ n) (w a) := by
  have wx : w x = 1 := by simpa using hx 0 (by simp)
  have ws : w σ = ‖ϖ‖ := by rw [← e, Algebra.smul_def, map_mul, vc, wx, mul_one]
  let f : ℕ → Polynomial (Qb p) := fun M => ∑ n ∈ Finset.range M, Polynomial.monomial n (coeff n (φ a) * ϖ ^ n)
  have fa : ∀ M, Polynomial.aeval x (f M) = ∑ n ∈ Finset.range M, algebraMap _ F (coeff n (φ a)) * σ ^ n := fun M => by
    simp only [f, map_sum, Polynomial.aeval_monomial, ← e, Algebra.smul_def, mul_pow, map_mul, map_pow, mul_assoc]
  have fc : ∀ M i, i < M → (f M).coeff i = coeff i (φ a) * ϖ ^ i := fun M i h => by
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, h, if_true]
  have sm : ∀ M (b : A), w (σ ^ M * b.1) ≤ ‖ϖ‖ ^ M := fun M b => by
    rw [map_mul, map_pow, ws]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (le1 _ b.2)
  have up : ∀ n, ‖coeff n (φ a)‖ * ‖ϖ‖ ^ n ≤ w a := fun n => not_lt.1 fun l => by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ((w.nonneg _).trans_lt l) ϖ1
    obtain ⟨b, eb, -⟩ := tr a (max k (n + 1))
    have h1 := c1_gl na vc hx t (f (max k (n + 1))) n
    rw [fc _ _ (lt_of_lt_of_le n.lt_succ_self (le_max_right _ _)), norm_mul, norm_pow, fa, eq_sub_of_add_eq eb.symm] at h1
    exact (h1.trans (s0_sub na _ _)).not_gt (max_lt l (((sm _ b).trans (pow_le_pow_of_le_one (norm_nonneg _) ϖ1.le (le_max_left _ _))).trans_lt hk))
  refine ⟨?_, by rintro _ ⟨n, rfl⟩; exact up n⟩
  by_cases a0 : w a = 0
  · exact ⟨0, le_antisymm (up 0) (a0 ▸ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))⟩
  have ap := lt_of_le_of_ne (w.nonneg _) (Ne.symm a0)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one ap ϖ1
  obtain ⟨b, eb, -⟩ := tr a M
  by_contra no
  have lt : ∀ n, ‖coeff n (φ a)‖ * ‖ϖ‖ ^ n < w a := fun n => lt_of_le_of_ne (up n) fun q => no ⟨n, q⟩
  have := (congrArg w eb).le.trans (na _ _)
  exact this.not_gt (max_lt (valuation_sum_lt na _ _ ap fun n _ => by rw [map_mul, map_pow, ws, vc]; exact lt n) ((sm M b).trans_lt hM))
end ProPGrothendieck.CurveTowers.W
