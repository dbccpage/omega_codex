import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Constructible.Chow
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.Embedding
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Immersion
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SymplecticChange

open Abc.Constructible Abc.Galois
namespace Abc.ThetaFunction

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def BoundedByLowerLevel {k : Type} [NormedField k] (r : ℕ) (θ : RatVector n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ integralLattice n →
    ∃ b', r ^ j • b' ∈ integralLattice n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem exists_norm_aeval_le {σ F k : Type} [Field F] [NormedField k] (e : F →+* k)
    (Q : MvPolynomial σ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → F, (∀ i, ‖e (x i)‖ ≤ 1) → ‖e (aeval x Q)‖ ≤ C := by
  refine ⟨∑ d ∈ Q.support, ‖e (Q.coeff d)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x hx => ?_⟩
  rw [aeval_def, eval₂_eq, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, norm_mul, map_prod, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem exists_norm_coordinate_le_of_no_common_zero {σ A F k : Type} [Fintype σ] [CommRing A]
    [Field F] [IsAlgClosed F]
    [NormedField k] (e : F →+* k) (e₀ : A →+* F) (S : Finset (MvPolynomial σ A)) (J : σ → Prop)
    (h : ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) →
      (∀ j, J j → x j = 0) → x = 0) :
    ∃ C : ℝ, ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) → x ≠ 0 →
      ∀ i, ∃ j, J j ∧ x j ≠ 0 ∧ ‖e (x i)‖ ≤ C * ‖e (x j)‖ := by
  classical
  let Z : Set (σ → F) := {x | ∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0}
  let g : σ → MvPolynomial σ F := fun j => if J j then X j else 0
  have key : ∀ i, ∃ (E : ℕ) (Q : σ → MvPolynomial σ F), ∀ x ∈ Z,
      x i ^ E = ∑ j, aeval x (Q j) * if J j then x j else 0 := fun i => by
    have : (X i : MvPolynomial σ F) ∈ (vanishingIdeal F Z ⊔ Ideal.span (Set.range g)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
      intro x hx
      rw [h x (fun c m hm => ?_) fun j hj => ?_]
      · simp
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F),
          aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
            MvPolynomial σ F) = eval₂ e₀ (fun i => c * y i) m := fun m y => by
          induction m using MvPolynomial.induction_on with
          | C a => simp
          | add p q a b => simp only [eval₂_add, map_add, a, b]
          | mul_X p i a => simp only [eval₂_mul, eval₂_X, map_mul, a, aeval_C, aeval_X,
              Algebra.algebraMap_self, RingHom.id_apply]
        rw [← e1]
        exact hx _ (Ideal.mem_sup_left fun y hy => (e1 m y).trans (hy c m hm))
      · simpa [g, hj] using hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    obtain ⟨E, hE⟩ := this
    obtain ⟨β, hβ, y, hy, e1⟩ := Submodule.mem_sup.1 hE
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
    refine ⟨E, Q, fun x hx => ?_⟩
    have := congrArg (aeval x) e1
    rw [map_add, hβ x hx, zero_add, map_sum, map_pow, aeval_X] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, g]
    split_ifs <;> simp
  choose E Q hQ using key
  choose c c0 hc using fun i j => exists_norm_aeval_le e (Q i j)
  refine ⟨∑ i, ∑ j, c i j, fun x hx x0 i => ?_⟩
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => ‖e (x i)‖
  obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => ‖e (if J j then x j else 0)‖
  have n0 : 0 < ‖e (x i₀)‖ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 x0
    exact (norm_pos_iff.2 ((map_ne_zero e).2 ha)).trans_le (hi a)
  have x1 : x i₀ ≠ 0 := (map_ne_zero e).1 (norm_pos_iff.1 n0)
  have h1 := hQ i₀ (fun a => (x i₀)⁻¹ * x a) fun c m hm => by
    simpa only [mul_assoc] using hx (c * (x i₀)⁻¹) m hm
  simp only [inv_mul_cancel₀ x1, one_pow] at h1
  have h2 : ‖e (x i₀)‖ ≤ (∑ j, c i₀ j) * ‖e (if J j₀ then x j₀ else 0)‖ := by
    have := congrArg (fun z => ‖e (x i₀ * z)‖) h1
    simp only [mul_one, Finset.mul_sum, map_sum] at this
    rw [this, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_left_comm, map_mul, norm_mul]
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _)
      (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases hJ : J j₀
  · rw [ite_eq_left hJ] at h2
    refine ⟨j₀, hJ, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [ite_eq_right hJ, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def intCastVector (l : (n → ℤ) × (n → ℤ)) : RatVector n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_integralLattice_iff_exists_ratLift {a : RatVector n} :
    a ∈ integralLattice n ↔ ∃ l, a = intCastVector l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v hv using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [intCastVector, ← hu])
      (funext fun i => by simp [intCastVector, ← hv])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [intCastVector]⟩, fun i _ => ⟨l.2 i, by simp [intCastVector]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem realVector_nsmul (m : ℕ) (a : RatVector n) :
    toRealVector (m • a) = (m : ℝ) • toRealVector a := by
  ext i <;> simp [toRealVector]

omit [Fintype n] [DecidableEq n] in
theorem realVector_ratLift (l : (n → ℤ) × (n → ℤ)) :
    toRealVector (intCastVector l) = latticeVector l := by
  ext i <;> simp [toRealVector, intCastVector, latticeVector]

omit [Fintype n] [DecidableEq n] in
theorem realVector_characteristic {m : ℕ} (b : LevelIndex n m) :
    toRealVector (ratCharacteristic b) = realCharacteristic b := by
  ext i <;> simp [toRealVector, ratCharacteristic, realCharacteristic]

omit [DecidableEq n] in
theorem symplecticForm_realVector (a b : RatVector n) :
    realSymplectic (toRealVector a) (toRealVector b) = ratSymplectic a b := by
  simp [realSymplectic, ratSymplectic, toRealVector, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem exists_eq_characteristic_add_ratLift {m : ℕ} (hm : m ≠ 0) {b : RatVector n}
    (h : m • b ∈ integralLattice n) :
    ∃ (i : LevelIndex n m) (l : (n → ℤ) × (n → ℤ)), b = ratCharacteristic i + intCastVector l := by
  obtain ⟨l, hl⟩ := mem_integralLattice_iff_exists_ratLift.1 h
  have m0 : (0 : ℤ) < m := by omega
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key : ∀ (q : ℚ) (z : ℤ), m * q = z → ∃ (i : Fin m) (w : ℤ), q = (i : ℚ) / m + w := by
    intro q z e
    have h1 := Int.emod_nonneg z m0.ne'
    have h2 := Int.emod_lt_of_pos z m0
    refine ⟨⟨(z % m).toNat, by omega⟩, z / m, ?_⟩
    have h3 : (((z % m).toNat : ℕ) : ℚ) = (z % m : ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((z % m : ℤ) : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast Int.emod_add_mul_ediv z m
    simp only [h3]
    field_simp
    linear_combination e - h4
  choose u u' hu using fun i => key (b.1 i) (l.1 i) (by
    simpa [intCastVector] using congrFun (congrArg Prod.fst hl) i)
  choose v v' hv using fun i => key (b.2 i) (l.2 i) (by
    simpa [intCastVector] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext hv)⟩

theorem theta_add_latticePoint (h : IsPeriodMatrix Ω) (x : RealVector n) (l : (n → ℤ) × (n → ℤ)) :
    realTheta Ω (x + latticeVector l) = expPiI ((l.1 ⬝ᵥ l.2 : ℤ) - realSymplectic
      (latticeVector l) x) * realTheta Ω x := by
  have := congrFun (h.levelTranslate_latticeVector_realTheta l) x
  simp only [levelTranslate, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (expPiI_ne_zero (realSymplectic (latticeVector l) x)) ?_
  rw [this, ← mul_assoc, ← expPiI_add, add_sub_cancel, expPiI_intCast]

theorem exists_root_of_unity_norm_eq_one (ι : AlgNumbers →+* ℂ) {k : Type} [NormedField k]
    (e : AlgNumbers →+* k) (q : ℚ) :
    ∃ w, ι w = expPiI q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : expPiI q ^ (2 * q.den) = 1 := by
    rw [← expPiI_two_mul_intCast q.num, expPiI, expPiI, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := exists_embedding_eq_of_isAlgebraic ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (expPiI q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by
    rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem exists_isCompact_add_latticePoint : ∃ K : Set (RealVector n), IsCompact K ∧ ∀ a, ∃ x ∈ K,
    ∃ l, a = x + latticeVector l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [latticeVector]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem dense_torsion_pow {r : ℕ} (hr : 2 ≤ r) :
    Dense (toRealVector '' {b : RatVector n | ∃ j, r ^ j • b ∈ integralLattice n}) := by
  rw [Metric.dense_iff]
  intro a ε ε0
  have r1 : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ε⁻¹ r1
  have m0 : (0 : ℝ) < (r : ℝ) ^ j := by positivity
  have r0 : (r : ℚ) ≠ 0 := by positivity
  have key : ∀ x : ℝ, dist ((((⌊(r : ℝ) ^ j * x⌋ : ℚ) / r ^ j : ℚ) : ℝ)) x < ε := by
    intro x
    have h1 := Int.floor_le ((r : ℝ) ^ j * x)
    have h2 := Int.lt_floor_add_one ((r : ℝ) ^ j * x)
    push_cast
    rw [Real.dist_eq, show (⌊(r : ℝ) ^ j * x⌋ : ℝ) / r ^ j - x =
      (⌊(r : ℝ) ^ j * x⌋ - r ^ j * x) / r ^ j by field_simp, abs_div, abs_of_pos m0, div_lt_iff₀ m0]
    have := (inv_lt_iff_one_lt_mul₀' ε0).1 hj
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) this <;> linarith
  refine ⟨_, ?_, (fun i => (⌊(r : ℝ) ^ j * a.1 i⌋ : ℚ) / r ^ j,
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, mem_integralLattice_iff_exists_ratLift.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [intCastVector] <;> field_simp

theorem exists_pow_theta_translate_ne_zero (h : IsPeriodMatrix Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : RealVector n, ∃ b : RatVector n, r ^ j • b ∈ integralLattice n ∧
      realTheta Ω (a + toRealVector b) ≠ 0 := by
  obtain ⟨K, k1, k2⟩ := exists_isCompact_add_latticePoint (n := n)
  have ct := h.isHolomorphicSection_realTheta.continuous
  have up : ∀ {i j : ℕ} {b : RatVector n}, i ≤ j → r ^ i • b ∈ integralLattice n →
    r ^ j • b ∈ integralLattice n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := k1.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : RatVector n, r ^ j • b ∈ integralLattice n →
      realTheta Ω (a + toRealVector b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (ct.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.realTheta_ne_zero (by
      have := Continuous.ext_on (dense_torsion_pow (n := n) hr) (ct.comp (continuous_const_add a))
        (continuous_const (y := 0)) (by
          rintro _ ⟨b, ⟨j, hb⟩, rfl⟩
          exact Set.mem_iInter.1 ha j b hb)
      funext x
      simpa using congrFun this (x - a)))
    (directed_of_isDirected_le fun i j e a ha b hb => ha b (up e hb))
  refine ⟨j, fun a => ?_⟩
  obtain ⟨x, hx, l, rfl⟩ := k2 a
  by_contra! H
  refine Set.disjoint_left.1 hj hx fun b hb => ?_
  have := H b hb
  rw [add_right_comm, theta_add_latticePoint h] at this
  exact (mul_eq_zero.1 this).resolve_left (expPiI_ne_zero _)

theorem holomorphicVector_eq_smul (h : IsPeriodMatrix Ω) (m : ℕ) (a : RealVector n) :
    holomorphicCoordinate m Ω (periodPoint Ω a) =
      (expPiI (m ^ 2 * (complexOfReal a.1 ⬝ᵥ periodPoint Ω a)))⁻¹ • thetaCoordinate m Ω a := by
  rw [h.thetaCoordinate_eq_smul_holomorphicCoordinate, smul_smul,
    inv_mul_cancel₀ (expPiI_ne_zero _), one_smul]

theorem exists_integral_equations_theta_image (h : IsPeriodMatrix Ω) {m : ℕ} (hm : Even m)
    (m0 : m ≠ 0) (ι : AlgNumbers →+* ℂ)
    (ha : ∀ a : RatVector n, ∃ (c : ℂ) (w : LevelIndex n m → AlgNumbers),
      holomorphicCoordinate m Ω (periodPoint Ω (toRealVector a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, LevelIndex n m) AlgIntegers), ∀ P : Unit →
      LevelIndex n m → ℂ, (∀ j, P j ≠ 0) →
      (VanishOnMultiples (ι.comp (algebraMap AlgIntegers AlgNumbers)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • holomorphicCoordinate m Ω u) := by
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  obtain ⟨K, k1, k2⟩ := exists_isCompact_add_latticePoint (n := n)
  have an : ∀ m, AnalyticOnNhd ℂ (holomorphicCoordinate m Ω) Set.univ := fun m =>
    analyticOnNhd_holomorphicCoordinate (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, holomorphicCoordinate m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, holomorphicVector_eq_smul h]
    exact smul_ne_zero (inv_ne_zero (expPiI_ne_zero _)) (h.thetaVector_ne_zero e e0 a)
  have pe : ∀ m, Even m → ∀ x l, ∃ c : ℂ,
    holomorphicCoordinate m Ω (P (x + latticeVector l)) = c • holomorphicCoordinate m Ω (P x) :=
    fun m e x l => ⟨_, by
      rw [hP, holomorphicVector_eq_smul h, h.thetaCoordinate_add_latticeVector e,
        h.thetaCoordinate_eq_smul_holomorphicCoordinate, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, holomorphicCoordinate m Ω u = c • holomorphicCoordinate m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, holomorphicCoordinate 2 Ω u = c • holomorphicCoordinate 2 Ω x :=
    ⟨P '' K, k1.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := k2 a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => pe m hm x l, fun _ => pe 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ :=
    IsCompactMultiImmersion.exists_equations_over (K := Unit) (J := Unit) (g := fun _ =>
    holomorphicCoordinate 2 Ω)
    (f := fun _ => holomorphicCoordinate m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => an 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.eq_zero_of_fderiv_holThetaVector hc⟩ (fun _ => an m)
    (fun u _ _ => ne m hm m0 u) cp
  exact VanishOnMultiples.exists_integral_equations (fun _ => an m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (toRealVector '' {b : RatVector n | ∃ j, 2 ^ j • b ∈ integralLattice n}))
      (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (dense_torsion_pow le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem forall_eval_smul_eq_zero_iff_map {I : Type} (ι : AlgNumbers →+* ℂ)
    (S : Finset (MvPolynomial (Σ _ : Unit, I) AlgIntegers))
    (x : (Σ _ : Unit, I) → AlgNumbers) : (∀ c : AlgNumbers, ∀ p ∈ S,
      eval₂ (algebraMap AlgIntegers AlgNumbers) (fun i => c * x i) p = 0) ↔
      VanishOnMultiples (ι.comp (algebraMap AlgIntegers AlgNumbers)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [VanishOnMultiples.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem bounded_by_lower_level_theta (h : IsPeriodMatrix Ω) {r : ℕ} (hr : 2 ≤ r)
    (ι : AlgNumbers →+* ℂ) {θ : RatVector n → AlgNumbers} {c : ℂ}
    (hθ : ∀ a, realTheta Ω (toRealVector a) = c * ι (θ a)) {k : Type} [NormedField k]
      (e : AlgNumbers →+* k) :
    BoundedByLowerLevel r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := exists_pow_theta_translate_ne_zero h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have me : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : RatVector n, r ^ (j + 1) • b ∈ integralLattice n → m • b ∈ integralLattice n :=
    fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have pts : ∀ a : RatVector n, ∃ (d : ℂ) (w : LevelIndex n m → AlgNumbers), d ≠ 0 ∧
    (∀ i, ‖e (w i)‖ = 1) ∧
      holomorphicCoordinate m Ω (periodPoint Ω (toRealVector a)) = d • fun i =>
        ι (w i * θ (m • a + ratCharacteristic i)) := fun a => by
    choose w w1 w2 using fun i : LevelIndex n m =>
      exists_root_of_unity_norm_eq_one ι e (ratSymplectic (ratCharacteristic i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (expPiI_ne_zero
      (m ^ 2 * (complexOfReal (toRealVector a).1 ⬝ᵥ periodPoint Ω (toRealVector a))))) c0, w2, ?_⟩
    rw [holomorphicVector_eq_smul h, mul_smul]
    congr 1
    funext i
    simp only [thetaCoordinate, levelTranslate, Pi.smul_apply, smul_eq_mul]
    rw [← realVector_nsmul, ← realVector_characteristic, ← realVector_add_of_rat, hθ,
      symplecticForm_realVector, map_mul, w1]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := exists_integral_equations_theta_image h me m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := pts a
    exact ⟨d, _, k⟩
  have mz : ∀ x : (Σ _ : Unit, LevelIndex n m) → AlgNumbers, (∀ c : AlgNumbers, ∀ p ∈ S,
      eval₂ (algebraMap AlgIntegers AlgNumbers) (fun i => c * x i) p = 0) ↔
      VanishOnMultiples (ι.comp (algebraMap AlgIntegers AlgNumbers)) S fun u i => ι (x ⟨u, i⟩) :=
        forall_eval_smul_eq_zero_iff_map ι S
  have nz : ∀ x : (Σ _ : Unit, LevelIndex n m) → AlgNumbers, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ :=
    exists_norm_coordinate_le_of_no_common_zero e (algebraMap AlgIntegers AlgNumbers) S (fun i =>
    r ^ j • ratCharacteristic i.2 ∈ integralLattice n)
    fun x hx hJ => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((mz x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, b1, b2⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ :=
        exists_eq_characteristic_add_ratLift m0 (up b (by
          rw [pow_succ', mul_smul]; exact nsmul_mem b1 _))
      rw [realVector_add_of_rat, realVector_ratLift, realVector_characteristic, ← add_assoc,
        theta_add_latticePoint h] at b2
      rw [smul_add] at b1
      have k1 := congrFun hd i
      rw [hJ ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (mem_integralLattice_iff_exists_ratLift.2 ⟨l,
        rfl⟩) _)).1 b1), map_zero, hP,
        holomorphicVector_eq_smul h] at k1
      simp only [Pi.smul_apply, smul_eq_mul, thetaCoordinate, levelTranslate, zero_eq_mul,
        mul_eq_zero, inv_eq_zero,
        expPiI_ne_zero, right_ne_zero_of_mul b2, or_false] at k1
      exact nz x x0 () (by rw [hd, k1, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := exists_eq_characteristic_add_ratLift m0 (up b hb)
  obtain ⟨d, w, d0, w1, k⟩ := pts ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, LevelIndex n m => w i.2 * θ (a + ratCharacteristic i.2)) ≠ 0 :=
    fun z => by
    have k1 := h.thetaVector_ne_zero me m0 (toRealVector ((m : ℚ)⁻¹ • a))
    rw [h.thetaCoordinate_eq_smul_holomorphicCoordinate, k] at k1
    refine k1 (funext fun i => ?_)
    have : w i * θ (a + ratCharacteristic i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨periodPoint Ω (toRealVector ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ :=
    hC (fun i : Σ _ : Unit, LevelIndex n m => w i.2 * θ (a + ratCharacteristic i.2))
    ((mz _).2 x1) x0 ⟨(), i⟩
  refine ⟨ratCharacteristic i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, w1, one_mul] at h3
  obtain ⟨v, v1, v2⟩ :=
    exists_root_of_unity_norm_eq_one ι e ((l.1 ⬝ᵥ l.2 : ℤ) - ratSymplectic (intCastVector l)
    (a + ratCharacteristic i))
  have : θ (a + (ratCharacteristic i + intCastVector l)) = v * θ (a + ratCharacteristic i) :=
    ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, realVector_add_of_rat, realVector_ratLift, theta_add_latticePoint h, hθ,
      map_mul, v1, ← realVector_ratLift, symplecticForm_realVector]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end Abc.ThetaFunction
