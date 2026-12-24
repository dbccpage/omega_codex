# Exact TFQM source at the document-cited revision


## 5938a7b5790900f4282162386898efcaea62b5b3:fm/lean/CHSHNormAdmission.lean
SHA256 d6cad9923f21d57a20dd0ef7216df1c4199e255e52ae50997e8a4953974b1700

import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic

/-!
CHSH through a declared real norm and its dual unit ball.
AuthorityEffect: None. Real scalars, linear carrier, norm, full dual ball and
the unbiased binary probability rule are supplied. No composition theory is selected.
The sum/difference argument credits Bell/Quantum.lean in the external Bell package.
The reconstruction is Mathlib's Jordan-von Neumann theorem, not a new theorem.

The later sections collect classical characterizations of inner-product norms
(Apollonius, Frechet, Ficken, Birkhoff-James, Schoenberg, Ptolemy) with l1/linfty
countermodels, finite identities used in reconstruction arguments (spin factor,
Hermitian Jordan dimension count, Euler four-square, Hopf map, Cayley-Menger, Schur
product, Landau), and a Galois-conjugate Q(√2) readout that keeps Hadamard weight
conservation but changes sector weights. Each premise that
brings in quadratic structure is named in the statement that uses it; none is
derived from the supplied norm.
-/
noncomputable section
open scoped ENNReal
namespace CHSHNormAdmission

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exactly the contractivity condition for a linear functional in the dual unit ball. -/
def UnitEffect (f : X →ₗ[ℝ] ℝ) : Prop := ∀ x, |f x| ≤ ‖x‖

theorem unitEffect_iff_dual_bound (f : X →L[ℝ] ℝ) :
    UnitEffect f.toLinearMap ↔ ‖f‖ ≤ 1 := by
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa [Real.norm_eq_abs] using h x
  · intro h x
    have hb := f.le_opNorm x
    have hm := mul_le_mul_of_nonneg_right h (norm_nonneg x)
    simpa [Real.norm_eq_abs] using hb.trans hm

def continuousEffect (f : X →ₗ[ℝ] ℝ) (hf : UnitEffect f) : X →L[ℝ] ℝ :=
  f.mkContinuous 1 (fun x => by simpa [Real.norm_eq_abs] using hf x)

def chsh (f g : X →ₗ[ℝ] ℝ) (u v : X) : ℝ :=
  f u + f v + g u - g v

theorem correlator_bound (f : X →ₗ[ℝ] ℝ) (hf : UnitEffect f)
    (u : X) (hu : ‖u‖ ≤ 1) : |f u| ≤ 1 := (hf u).trans hu

theorem dual_sum_difference_bound (f g : X →ₗ[ℝ] ℝ)
    (hf : UnitEffect f) (hg : UnitEffect g) (u v : X) :
    |chsh f g u v| ≤ ‖u + v‖ + ‖u - v‖ := by
  have h : chsh f g u v = f (u + v) + g (u - v) := by
    simp only [chsh, map_add, map_sub]; ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (hf _) (hg _))

theorem algebraic_bound (f g : X →ₗ[ℝ] ℝ)
    (hf : UnitEffect f) (hg : UnitEffect g) (u v : X)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : |chsh f g u v| ≤ 4 := by
  have h := dual_sum_difference_bound f g hf hg u v
  have h1 := norm_add_le u v
  have h2 := norm_sub_le u v
  linarith

/-- This law is an explicit additional premise, not a property of arbitrary norms. -/
def Parallelogram (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ u v : X, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)

theorem chsh_sq_le_eight (hP : Parallelogram X)
    (f g : X →ₗ[ℝ] ℝ) (hf : UnitEffect f) (hg : UnitEffect g)
    (u v : X) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |chsh f g u v| ^ 2 ≤ 8 := by
  have hb := dual_sum_difference_bound f g hf hg u v
  have hs := sq_le_sq₀ (abs_nonneg (chsh f g u v))
    (add_nonneg (norm_nonneg (u+v)) (norm_nonneg (u-v)))
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hp := hP u v
  have ht := hs.mpr hb
  nlinarith [sq_nonneg (‖u+v‖ - ‖u-v‖)]

theorem chsh_le_two_sqrt_two (hP : Parallelogram X)
    (f g : X →ₗ[ℝ] ℝ) (hf : UnitEffect f) (hg : UnitEffect g)
    (u v : X) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |chsh f g u v| ≤ 2 * Real.sqrt 2 := by
  have h := chsh_sq_le_eight hP f g hf hg u v hu hv
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]

@[instance_reducible]
def reconstructedInnerProduct (hP : Parallelogram X) : InnerProductSpace ℝ X :=
  InnerProductSpace.ofNorm (𝕜 := ℝ) (fun u v => by simpa [pow_two] using hP u v)

theorem reconstructed_polarization (hP : Parallelogram X) (u v : X) :
    letI := reconstructedInnerProduct hP
    inner ℝ u v = (‖u+v‖^2 - ‖u-v‖^2) / 4 := by
  let := reconstructedInnerProduct hP
  have ha := norm_add_sq_real u v
  have hs := norm_sub_sq_real u v
  nlinarith

omit [NormedSpace ℝ X] in
theorem inner_product_implies_parallelogram [InnerProductSpace ℝ X] :
    Parallelogram X := by
  intro u v
  exact parallelogram_law_with_norm ℝ u v

/-- The binary probability prescription is an admission. -/
def probability (e a b : ℝ) : ℝ := (1 + a*b*e)/4
def Sign (a : ℝ) : Prop := a = 1 ∨ a = -1

theorem probability_nonnegative (e a b : ℝ) (he : |e| ≤ 1)
    (ha : Sign a) (hb : Sign b) : 0 ≤ probability e a b := by
  have he' := abs_le.mp he
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    dsimp [probability] <;> linarith

theorem probability_normalized (e : ℝ) :
    probability e 1 1 + probability e 1 (-1) +
    probability e (-1) 1 + probability e (-1) (-1) = 1 := by
  unfold probability; ring

theorem marginal_alice (e a : ℝ) :
    probability e a 1 + probability e a (-1) = 1/2 := by
  unfold probability; ring

theorem marginal_bob (e b : ℝ) :
    probability e 1 b + probability e (-1) b = 1/2 := by
  unfold probability; ring

theorem probability_recovers_correlator (e : ℝ) :
    probability e 1 1 - probability e 1 (-1) -
    probability e (-1) 1 + probability e (-1) (-1) = e := by
  unfold probability; ring

theorem deterministic_local_bound (a b c d : ℝ)
    (ha : Sign a) (hb : Sign b) (hc : Sign c) (hd : Sign d) :
    |a*c+a*d+b*c-b*d| ≤ 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

theorem positive_mixture_bound {I : Type*} [Fintype I] (w s : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hs : ∀ i, |s i| ≤ 2) :
    |∑ i, w i * s i| ≤ 2 := by
  calc
    _ ≤ ∑ i, |w i * s i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |s i| := by simp_rw [abs_mul, abs_of_nonneg (hw _)]
    _ ≤ ∑ i, w i * 2 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, ht]; ring

abbrev Plane (p : ENNReal) := WithLp p (ℝ × ℝ)
def effect (p : ENNReal) (a b : ℝ) : Plane p →ₗ[ℝ] ℝ where
  toFun x := a*x.fst+b*x.snd
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

theorem l1_effect_plus : UnitEffect (effect 1 1 1) := by
  intro x
  simpa [effect, WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs] using abs_add_le x.fst x.snd

theorem l1_effect_minus : UnitEffect (effect 1 1 (-1)) := by
  intro x
  simpa [effect, WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs, sub_eq_add_neg] using abs_sub x.fst x.snd

theorem l1_pr_witness :
    ‖(WithLp.toLp 1 (1,0) : Plane 1)‖ = 1 ∧
    ‖(WithLp.toLp 1 (0,1) : Plane 1)‖ = 1 ∧
    chsh (effect 1 1 1) (effect 1 1 (-1))
      (WithLp.toLp 1 (1,0)) (WithLp.toLp 1 (0,1)) = 4 := by
  norm_num [WithLp.prod_norm_eq_of_L1, effect, chsh]

theorem l1_fails_parallelogram : ¬ Parallelogram (Plane 1) := by
  intro hp
  have h := hp (WithLp.toLp 1 (1,0)) (WithLp.toLp 1 (0,1))
  norm_num [WithLp.prod_norm_eq_of_L1] at h

theorem linfty_effect_first : UnitEffect (effect ∞ 1 0) := by
  intro x
  simp [effect, WithLp.prod_norm_eq_sup, Real.norm_eq_abs]

theorem linfty_effect_second : UnitEffect (effect ∞ 0 1) := by
  intro x
  simp [effect, WithLp.prod_norm_eq_sup, Real.norm_eq_abs]

theorem linfty_pr_witness :
    ‖(WithLp.toLp ∞ (1,1) : Plane ∞)‖ = 1 ∧
    ‖(WithLp.toLp ∞ (1,-1) : Plane ∞)‖ = 1 ∧
    chsh (effect ∞ 1 0) (effect ∞ 0 1)
      (WithLp.toLp ∞ (1,1)) (WithLp.toLp ∞ (1,-1)) = 4 := by
  norm_num [WithLp.prod_norm_eq_sup, effect, chsh]

theorem l2_effect (a b : ℝ) (hab : a^2+b^2 ≤ 1) : UnitEffect (effect 2 a b) := by
  intro x
  have hcs : (a*x.fst+b*x.snd)^2 ≤ (a^2+b^2)*(x.fst^2+x.snd^2) := by
    nlinarith [sq_nonneg (a*x.snd-b*x.fst)]
  have hn : ‖x‖^2 = x.fst^2+x.snd^2 := by
    rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt]
    · simp [Real.norm_eq_abs, sq_abs]
    · positivity
  have hm := mul_le_mul_of_nonneg_right hab (add_nonneg (sq_nonneg x.fst) (sq_nonneg x.snd))
  change |a*x.fst+b*x.snd| ≤ ‖x‖
  nlinarith [sq_abs (a*x.fst+b*x.snd), norm_nonneg x]

theorem l2_norm_sq (x : Plane 2) : ‖x‖^2 = x.fst^2+x.snd^2 := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · positivity

theorem l2_parallelogram : Parallelogram (Plane 2) := by
  intro u v
  simp only [l2_norm_sq, WithLp.add_fst, WithLp.add_snd, WithLp.sub_fst, WithLp.sub_snd]
  ring

theorem l2_upper_bound (f g : Plane 2 →ₗ[ℝ] ℝ)
    (hf : UnitEffect f) (hg : UnitEffect g) (u v : Plane 2)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : |chsh f g u v| ≤ 2 * Real.sqrt 2 :=
  chsh_le_two_sqrt_two l2_parallelogram f g hf hg u v hu hv

theorem l2_witness_effects :
    UnitEffect (effect 2 (Real.sqrt 2/2) (Real.sqrt 2/2)) ∧
    UnitEffect (effect 2 (Real.sqrt 2/2) (-Real.sqrt 2/2)) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor <;> apply l2_effect <;> nlinarith

theorem l2_attainment :
    ‖(WithLp.toLp 2 (1,0) : Plane 2)‖ = 1 ∧
    ‖(WithLp.toLp 2 (0,1) : Plane 2)‖ = 1 ∧
    chsh (effect 2 (Real.sqrt 2/2) (Real.sqrt 2/2))
      (effect 2 (Real.sqrt 2/2) (-Real.sqrt 2/2))
      (WithLp.toLp 2 (1,0)) (WithLp.toLp 2 (0,1)) = 2 * Real.sqrt 2 := by
  norm_num [WithLp.prod_norm_eq_of_L2, effect, chsh]
  ring

/-- The upper half of the parallelogram law (2-uniform smoothness with constant one).
    No continuity or reversibility notion enters; the premise is this inequality only. -/
def UpperParallelogram (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ u v : X, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)

/-- The sum-difference map (u, v) ↦ (u + v, u - v) doubles each vector. This holds in every
    real normed space (`bitSymmetry_of_normedSpace`), so it adds no premise. -/
def BitSymmetry (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ u v : X, ‖(u + v) + (u - v)‖ ^ 2 + ‖(u + v) - (u - v)‖ ^ 2 = 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2)

/-- Ptolemy's inequality on four vectors; among normed spaces it holds exactly in the
    inner-product spaces (Schoenberg 1952). Only the l1 and linfty failures are proved here. -/
def PtolemyInequality (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ x y z w : X, ‖x - z‖ * ‖y - w‖ ≤ ‖x - y‖ * ‖z - w‖ + ‖x - w‖ * ‖y - z‖

theorem bitSymmetry_of_normedSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    BitSymmetry X := by
  intro u v
  have h1 : (u + v) + (u - v) = (2 : ℝ) • u := by
    rw [two_smul]
    abel
  have h2 : (u + v) - (u - v) = (2 : ℝ) • v := by
    rw [two_smul]
    abel
  rw [h1, h2, norm_smul, norm_smul]
  have hnorm2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  rw [hnorm2]
  ring

/-- The upper half alone gives the full law: apply it to (u + v, u - v) and rescale. -/
theorem parallelogram_of_upperParallelogram (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hU : UpperParallelogram X) :
    Parallelogram X := by
  intro u v
  have h_upper := hU u v
  have h_dual := hU (u + v) (u - v)
  have h_sym := bitSymmetry_of_normedSpace X u v
  linarith

@[instance_reducible]
def reconstructedInnerProduct_of_upperParallelogram
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hU : UpperParallelogram X) : InnerProductSpace ℝ X :=
  reconstructedInnerProduct (parallelogram_of_upperParallelogram X hU)

theorem reconstructed_polarization_of_upperParallelogram
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hU : UpperParallelogram X) (u v : X) :
    letI := reconstructedInnerProduct_of_upperParallelogram X hU
    inner ℝ u v = (‖u+v‖^2 - ‖u-v‖^2) / 4 :=
  reconstructed_polarization (parallelogram_of_upperParallelogram X hU) u v

theorem chsh_le_two_sqrt_two_of_upperParallelogram
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hU : UpperParallelogram X)
    (f g : X →ₗ[ℝ] ℝ) (hf : UnitEffect f) (hg : UnitEffect g)
    (u v : X) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |chsh f g u v| ≤ 2 * Real.sqrt 2 :=
  chsh_le_two_sqrt_two (parallelogram_of_upperParallelogram X hU) f g hf hg u v hu hv

theorem l2_upper_parallelogram : UpperParallelogram (Plane 2) := by
  intro u v
  exact le_of_eq (l2_parallelogram u v)

theorem l2_bit_symmetry : BitSymmetry (Plane 2) :=
  bitSymmetry_of_normedSpace (Plane 2)

theorem l1_fails_upper_parallelogram : ¬ UpperParallelogram (Plane 1) := by
  intro hU
  have h := hU (WithLp.toLp 1 (1,0)) (WithLp.toLp 1 (0,1))
  norm_num [WithLp.prod_norm_eq_of_L1] at h

theorem l1_fails_ptolemy : ¬ PtolemyInequality (Plane 1) := by
  intro hPt
  have h := hPt (WithLp.toLp 1 (1,0)) (WithLp.toLp 1 (1,1))
    (WithLp.toLp 1 (0,1)) (WithLp.toLp 1 (0,0))
  norm_num [WithLp.prod_norm_eq_of_L1] at h

theorem linfty_fails_ptolemy : ¬ PtolemyInequality (Plane ∞) := by
  intro hPt
  have h := hPt (WithLp.toLp ∞ (1,1)) (WithLp.toLp ∞ (2,0))
    (WithLp.toLp ∞ (1,-1)) (WithLp.toLp ∞ (0,0))
  norm_num [WithLp.prod_norm_eq_sup] at h

/-- A rotation with c² + s² = 1 carries (x, y) to (sqrt(x² + y²), 0). -/
theorem polar_so2_alignment (x y : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      c * x + s * y = Real.sqrt (x ^ 2 + y ^ 2) ∧
      -s * x + c * y = 0 := by
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    refine ⟨1, 0, by norm_num, ?_, ?_⟩
    · simp [hx, hy]
    · simp [hy]
  · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    set r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    refine ⟨x / r, y / r, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_ne)]
    · have h1 : x / r * x + y / r * y = (x ^ 2 + y ^ 2) / r := by ring
      rw [h1, ← hr_sq, sq, mul_div_cancel_right₀ r hr_ne]
    · ring

/-- Invariance of a 2-plane functional under all SO(2) rotations (c^2 + s^2 = 1). -/
def SO2PlaneInvariant (N : ℝ × ℝ → ℝ) : Prop :=
  ∀ c s x y : ℝ, c ^ 2 + s ^ 2 = 1 → N (c * x + s * y, -s * x + c * y) = N (x, y)

/-- Positive radial homogeneity along the fiducial axis (r, 0). -/
def RadialAxisHomogeneous (N : ℝ × ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → N (r, 0) = r * N (1, 0)

/-- A functional on ℝ² that is invariant under every rotation with c² + s² = 1 and positively
    homogeneous on the axis has square (x² + y²) N(1, 0)². The rotation group is the Euclidean
    one, so the quadratic form is part of the premise, not a consequence of norm data alone. -/
theorem so2_invariant_norm_sq_eq_euclidean (N : ℝ × ℝ → ℝ)
    (hSO2 : SO2PlaneInvariant N) (hRad : RadialAxisHomogeneous N) (x y : ℝ) :
    N (x, y) ^ 2 = (x ^ 2 + y ^ 2) * N (1, 0) ^ 2 := by
  rcases polar_so2_alignment x y with ⟨c, s, hcs, h1, h2⟩
  have hrot := hSO2 c s x y hcs
  rw [h1, h2] at hrot
  have hrad := hRad (Real.sqrt (x ^ 2 + y ^ 2)) (Real.sqrt_nonneg _)
  rw [← hrot, hrad, mul_pow, Real.sq_sqrt (by positivity)]

/-- Every rotation of a pair (u, v) by c² + s² = 1 is non-expanding for ‖u‖² + ‖v‖².
    The pair is measured by a Euclidean sum over the two modes, so this premise is itself
    quadratic on the mode index; the theorems below show how much it then forces on X. -/
def SO2TwoModeReversibility (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → ∀ u v : X,
    ‖c • u + s • v‖ ^ 2 + ‖(-s) • u + c • v‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2

/-- The 45-degree rotation (c = s = sqrt(2)/2) alone gives the upper parallelogram law. -/
theorem upperParallelogram_of_so2TwoModeReversibility
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hSO2 : SO2TwoModeReversibility X) :
    UpperParallelogram X := by
  intro u v
  set c : ℝ := Real.sqrt 2 / 2
  have hc_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcs : c ^ 2 + c ^ 2 = 1 := by
    dsimp [c]
    nlinarith [hc_sq]
  have hstep := hSO2 c c hcs u v
  have h1 : c • u + c • v = c • (u + v) := (smul_add c u v).symm
  have h2 : (-c) • u + c • v = (-c) • (u - v) := by
    rw [neg_smul, neg_smul, smul_sub]
    abel
  rw [h1, h2, norm_smul, norm_smul, mul_pow, mul_pow] at hstep
  have hnorm_c : ‖c‖ ^ 2 = 1 / 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    dsimp [c]
    nlinarith [hc_sq]
  have hnorm_neg_c : ‖-c‖ ^ 2 = 1 / 2 := by
    rw [norm_neg, hnorm_c]
  rw [hnorm_c, hnorm_neg_c] at hstep
  linarith

theorem parallelogram_of_so2TwoModeReversibility
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hSO2 : SO2TwoModeReversibility X) :
    Parallelogram X :=
  parallelogram_of_upperParallelogram X (upperParallelogram_of_so2TwoModeReversibility X hSO2)

@[instance_reducible]
def reconstructedInnerProduct_of_so2TwoModeReversibility
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hSO2 : SO2TwoModeReversibility X) : InnerProductSpace ℝ X :=
  reconstructedInnerProduct (parallelogram_of_so2TwoModeReversibility X hSO2)

theorem chsh_le_two_sqrt_two_of_so2TwoModeReversibility
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hSO2 : SO2TwoModeReversibility X)
    (f g : X →ₗ[ℝ] ℝ) (hf : UnitEffect f) (hg : UnitEffect g)
    (u v : X) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |chsh f g u v| ≤ 2 * Real.sqrt 2 :=
  chsh_le_two_sqrt_two (parallelogram_of_so2TwoModeReversibility X hSO2) f g hf hg u v hu hv

theorem l2_so2_norm_sq_invariant (c s x y : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    ‖(WithLp.toLp 2 (c * x + s * y, -s * x + c * y) : Plane 2)‖ ^ 2 =
    ‖(WithLp.toLp 2 (x, y) : Plane 2)‖ ^ 2 := by
  simp only [l2_norm_sq]
  calc
    (c * x + s * y) ^ 2 + (-s * x + c * y) ^ 2
        = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [hcs, one_mul]

theorem l2_so2TwoModeReversibility : SO2TwoModeReversibility (Plane 2) := by
  intro c s hcs u v
  simp only [l2_norm_sq, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
    smul_eq_mul]
  have hid : (c * u.fst + s * v.fst) ^ 2 + (c * u.snd + s * v.snd) ^ 2 +
      ((-s * u.fst + c * v.fst) ^ 2 + (-s * u.snd + c * v.snd) ^ 2) =
      (c ^ 2 + s ^ 2) * (u.fst ^ 2 + u.snd ^ 2 + (v.fst ^ 2 + v.snd ^ 2)) := by ring
  rw [hid, hcs, one_mul]

theorem l1_fails_so2TwoModeReversibility : ¬ SO2TwoModeReversibility (Plane 1) := by
  intro hSO2
  exact l1_fails_upper_parallelogram
    (upperParallelogram_of_so2TwoModeReversibility (Plane 1) hSO2)

/-- Birkhoff-James orthogonality: no multiple of v shortens u. -/
def BirkhoffJamesOrthogonal (u v : X) : Prop :=
  ∀ t : ℝ, ‖u‖ ≤ ‖u + t • v‖

/-- Symmetry of Birkhoff-James orthogonality. In dimension at least 3 it holds exactly in the
    inner-product spaces (James 1947); in the plane it also holds in non-Euclidean Radon planes. -/
def BirkhoffJamesSymmetry (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ u v : X, BirkhoffJamesOrthogonal u v → BirkhoffJamesOrthogonal v u

theorem l1_fails_birkhoff_james_symmetry : ¬ BirkhoffJamesSymmetry (Plane 1) := by
  intro hSym
  let u : Plane 1 := WithLp.toLp 1 (1, 0)
  let v : Plane 1 := WithLp.toLp 1 (1, -1)
  have huv : BirkhoffJamesOrthogonal u v := by
    intro t
    have htri := abs_add_le (1 + t) (-t)
    have h1 : (1 + t) + (-t) = 1 := by ring
    rw [h1, abs_one] at htri
    simpa [u, v, WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs] using htri
  have hvu := hSym u v huv (-1)
  norm_num [u, v, WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs] at hvu

/-- Exponent arithmetic only: the Hölder conjugate of p equals p exactly when p = 2. That the
    dual of lᵖ is l^q is not formalized here. -/
theorem holder_self_dual_iff_p_eq_two (p : ℝ) (hp : 0 < p) :
    1 / p + 1 / p = 1 ↔ p = 2 := by
  have hp_ne : p ≠ 0 := ne_of_gt hp
  constructor
  · intro h
    have h1 : 2 / p = 1 / p + 1 / p := by ring
    rw [h] at h1
    have h2 : 2 = 1 * p := (div_eq_iff hp_ne).mp h1
    linarith
  · rintro rfl
    norm_num

/-- The three-dimensional spin factor ℝ × ℝ² with product
    (α, x₁, x₂) ∘ (β, y₁, y₂) = (αβ + x₁y₁ + x₂y₂, (αy₁ + βx₁, αy₂ + βx₂)).
    Its product already uses the Euclidean pairing on ℝ². -/
def spinFactorProd (a b : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2,
   (a.1 * b.2.1 + b.1 * a.2.1, a.1 * b.2.2 + b.1 * a.2.2))

/-- Canonical Jordan trace quadratic form τ(a ∘ a) = 2(α² + x₁² + x₂²) on the spin factor. -/
def spinFactorTraceNormSq (a : ℝ × (ℝ × ℝ)) : ℝ :=
  2 * (spinFactorProd a a).1

theorem spinFactor_comm (a b : ℝ × (ℝ × ℝ)) :
    spinFactorProd a b = spinFactorProd b a := by
  ext <;> dsimp [spinFactorProd] <;> ring

theorem spinFactor_jordan_identity (a b : ℝ × (ℝ × ℝ)) :
    spinFactorProd (spinFactorProd a a) (spinFactorProd b a) =
    spinFactorProd (spinFactorProd (spinFactorProd a a) b) a := by
  ext <;> dsimp [spinFactorProd] <;> ring

theorem spinFactor_trace_parallelogram (a b : ℝ × (ℝ × ℝ)) :
    spinFactorTraceNormSq (a + b) + spinFactorTraceNormSq (a - b) =
    2 * (spinFactorTraceNormSq a + spinFactorTraceNormSq b) := by
  dsimp [spinFactorTraceNormSq, spinFactorProd]
  ring

/-- Real dimension of the Hermitian N × N matrices over a division algebra of real
    dimension d: N + d N (N - 1) / 2. -/
def jordanHermitianDim (N d : ℝ) : ℝ :=
  N + d * N * (N - 1) / 2

theorem jordanHermitianDim_bipartite_defect (NA NB d : ℝ) :
    jordanHermitianDim (NA * NB) d - jordanHermitianDim NA d * jordanHermitianDim NB d =
    (1 / 4 : ℝ) * NA * NB * (NA - 1) * (NB - 1) * d * (2 - d) := by
  dsimp [jordanHermitianDim]
  ring

/-- Dimension count only. With the composite of the N_A and N_B systems taken to be the
    N_A N_B system over the same algebra (a supplied rule), dimensions multiply exactly at d = 2. -/
theorem localTomography_iff_d_eq_two (NA NB d : ℝ)
    (hNA : 1 < NA) (hNB : 1 < NB) (hd : 0 < d) :
    jordanHermitianDim (NA * NB) d = jordanHermitianDim NA d * jordanHermitianDim NB d ↔ d = 2 := by
  have hdef := jordanHermitianDim_bipartite_defect NA NB d
  constructor
  · intro h
    have hzero : (1 / 4 : ℝ) * NA * NB * (NA - 1) * (NB - 1) * d * (2 - d) = 0 := by linarith
    have hpos : 0 < (1 / 4 : ℝ) * NA * NB * (NA - 1) * (NB - 1) * d := by
      have : 0 < NA := by linarith
      have : 0 < NB := by linarith
      have : 0 < NA - 1 := by linarith
      have : 0 < NB - 1 := by linarith
      positivity
    have h2d : 2 - d = 0 := by
      rcases mul_eq_zero.mp hzero with hleft | hright
      · exfalso; exact (ne_of_gt hpos) hleft
      · exact hright
    linarith
  · rintro rfl
    linarith

/-- Cauchy-Schwarz on the CHSH sign vector: S² ≤ 4 ∑ E², with an explicit six-square
    remainder. No hypothesis on the correlators. -/
theorem chsh_sq_le_four_mul_sum_sq (e00 e01 e10 e11 : ℝ) :
    (e00 + e01 + e10 - e11) ^ 2 ≤ 4 * (e00 ^ 2 + e01 ^ 2 + e10 ^ 2 + e11 ^ 2) := by
  have hsos : 4 * (e00 ^ 2 + e01 ^ 2 + e10 ^ 2 + e11 ^ 2) - (e00 + e01 + e10 - e11) ^ 2 =
      (e00 - e01) ^ 2 + (e00 - e10) ^ 2 + (e00 + e11) ^ 2 +
      (e01 - e10) ^ 2 + (e01 + e11) ^ 2 + (e10 + e11) ^ 2 := by ring
  nlinarith [sq_nonneg (e00 - e01), sq_nonneg (e00 - e10), sq_nonneg (e00 + e11),
    sq_nonneg (e01 - e10), sq_nonneg (e01 + e11), sq_nonneg (e10 + e11)]

/-- The quadratic condition E_I² + E_II² ≤ 1 on the two guessing biases of the van Dam
    random-access protocol, E_I = (E₀₀ + E₁₀)/2 and E_II = (E₀₁ - E₁₁)/2. Pawłowski et al.
    (2009) show that Information Causality fails whenever this condition fails. Information
    Causality itself, a statement about mutual information, is not formalized here.
    The bound ∑ E² ≤ 2 is not a substitute: the local box with every correlator 1 has
    ∑ E² = 4 and satisfies Information Causality. -/
def InformationCausalityQuadratic (e00 e01 e10 e11 : ℝ) : Prop :=
  ((e00 + e10) / 2) ^ 2 + ((e01 - e11) / 2) ^ 2 ≤ 1

theorem chsh_sq_le_eight_of_informationCausality (e00 e01 e10 e11 : ℝ)
    (hIC : InformationCausalityQuadratic e00 e01 e10 e11) :
    (e00 + e01 + e10 - e11) ^ 2 ≤ 8 := by
  dsimp [InformationCausalityQuadratic] at hIC
  nlinarith [sq_nonneg ((e00 + e10) / 2 - (e01 - e11) / 2)]

/-- The local box with every correlator 1 meets the quadratic condition with equality. -/
theorem local_box_informationCausality : InformationCausalityQuadratic 1 1 1 1 := by
  norm_num [InformationCausalityQuadratic]

/-- The PR box has E_I = E_II = 1 and violates the quadratic condition. -/
theorem pr_box_violates_informationCausality : ¬ InformationCausalityQuadratic 1 1 1 (-1) := by
  norm_num [InformationCausalityQuadratic]

theorem chsh_le_two_sqrt_two_of_informationCausality (e00 e01 e10 e11 : ℝ)
    (hIC : InformationCausalityQuadratic e00 e01 e10 e11) :
    |e00 + e01 + e10 - e11| ≤ 2 * Real.sqrt 2 := by
  have hsq := chsh_sq_le_eight_of_informationCausality e00 e01 e10 e11 hIC
  have habs : |e00 + e01 + e10 - e11| ^ 2 = (e00 + e01 + e10 - e11) ^ 2 := sq_abs _
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ),
    abs_nonneg (e00 + e01 + e10 - e11)]

theorem rac_quadratic_bound_of_parallelogram (hP : Parallelogram X)
    (f g : X →ₗ[ℝ] ℝ) (hf : UnitEffect f) (hg : UnitEffect g)
    (u v : X) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ((f u + f v) / 2) ^ 2 + ((g u - g v) / 2) ^ 2 ≤ 1 := by
  have hfu : |f (u + v)| ≤ ‖u + v‖ := hf (u + v)
  have hgu : |g (u - v)| ≤ ‖u - v‖ := hg (u - v)
  have hf_sq : (f u + f v) ^ 2 ≤ ‖u + v‖ ^ 2 := by
    have hmap : f (u + v) = f u + f v := map_add f u v
    rw [hmap] at hfu
    have hsq := (sq_le_sq₀ (abs_nonneg (f u + f v)) (norm_nonneg (u + v))).mpr hfu
    rwa [sq_abs] at hsq
  have hg_sq : (g u - g v) ^ 2 ≤ ‖u - v‖ ^ 2 := by
    have hmap : g (u - v) = g u - g v := map_sub g u v
    rw [hmap] at hgu
    have hsq := (sq_le_sq₀ (abs_nonneg (g u - g v)) (norm_nonneg (u - v))).mpr hgu
    rwa [sq_abs] at hsq
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hp := hP u v
  linarith

/-- With the parallelogram law, the norm/dual correlators E₀₀ = f u, E₀₁ = g u, E₁₀ = f v and
    E₁₁ = g v meet the Information Causality quadratic condition. -/
theorem informationCausality_of_parallelogram (hP : Parallelogram X)
    (f g : X →ₗ[ℝ] ℝ) (hf : UnitEffect f) (hg : UnitEffect g)
    (u v : X) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    InformationCausalityQuadratic (f u) (g u) (f v) (g v) := by
  unfold InformationCausalityQuadratic
  exact rac_quadratic_bound_of_parallelogram hP f g hf hg u v hu hv

/-- In any real normed space X satisfying the Parallelogram Law,
    Birkhoff-James orthogonality u ⊥_BJ v is equivalent to vanishing of the reconstructed
    Jordan-von Neumann inner product. -/
theorem birkhoff_james_iff_inner_eq_zero_of_parallelogram (hP : Parallelogram X) (u v : X) :
    letI := reconstructedInnerProduct hP
    BirkhoffJamesOrthogonal u v ↔ inner ℝ u v = 0 := by
  let := reconstructedInnerProduct hP
  have hexp : ∀ t : ℝ, ‖u + t • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * inner ℝ u v + t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    have h1 := norm_add_sq_real u (t • v)
    have h2 : inner ℝ u (t • v) = t * inner ℝ u v := real_inner_smul_right u v t
    have h3 : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith
  constructor
  · intro hBJ
    by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.mp hv
      rw [hv0, inner_zero_right]
    · have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero hv
      set t : ℝ := -inner ℝ u v / ‖v‖ ^ 2
      have hle := hBJ t
      have hsq : ‖u‖ ^ 2 ≤ ‖u + t • v‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg u) (norm_nonneg (u + t • v))).mpr hle
      rw [hexp t] at hsq
      have hcancel : ‖u‖ ^ 2 + 2 * t * inner ℝ u v + t ^ 2 * ‖v‖ ^ 2 =
          ‖u‖ ^ 2 - (inner ℝ u v) ^ 2 / ‖v‖ ^ 2 := by
        dsimp [t]
        field_simp [ne_of_gt hv_pos]
        ring
      rw [hcancel] at hsq
      have hnonpos : (inner ℝ u v) ^ 2 / ‖v‖ ^ 2 ≤ 0 := by linarith
      have hnonneg : 0 ≤ (inner ℝ u v) ^ 2 / ‖v‖ ^ 2 :=
        div_nonneg (sq_nonneg _) (le_of_lt hv_pos)
      have hzero : (inner ℝ u v) ^ 2 / ‖v‖ ^ 2 = 0 := le_antisymm hnonpos hnonneg
      have hsq_zero : (inner ℝ u v) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hv_pos)
      nlinarith
  · intro horth t
    have hsq : ‖u‖ ^ 2 ≤ ‖u + t • v‖ ^ 2 := by
      rw [hexp t, horth]
      nlinarith [sq_nonneg t, sq_nonneg ‖v‖]
    exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg (u + t • v))).mp hsq

/-- The Parallelogram Law implies symmetry of Birkhoff-James
    orthogonality on any real normed space X. -/
theorem birkhoff_james_symm_of_parallelogram (hP : Parallelogram X) :
    BirkhoffJamesSymmetry X := by
  let := reconstructedInnerProduct hP
  intro u v huv
  rw [birkhoff_james_iff_inner_eq_zero_of_parallelogram hP] at huv ⊢
  rw [real_inner_comm]
  exact huv

/-- On Plane 2, Birkhoff-James orthogonality u ⊥_BJ v is
    equivalent to vanishing of the standard Euclidean inner product u.1*v.1 + u.2*v.2 = 0. -/
theorem l2_birkhoff_james_iff_inner_eq_zero (u v : Plane 2) :
    BirkhoffJamesOrthogonal u v ↔ u.fst * v.fst + u.snd * v.snd = 0 := by
  constructor
  · intro hBJ
    by_cases hv : v.fst ^ 2 + v.snd ^ 2 = 0
    · have hv1 : v.fst = 0 := by nlinarith [sq_nonneg v.fst, sq_nonneg v.snd]
      have hv2 : v.snd = 0 := by nlinarith [sq_nonneg v.fst, sq_nonneg v.snd]
      simp [hv1, hv2]
    · have hv_pos : 0 < v.fst ^ 2 + v.snd ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hv)
      set t : ℝ := -(u.fst * v.fst + u.snd * v.snd) / (v.fst ^ 2 + v.snd ^ 2)
      have hle := hBJ t
      have hsq : ‖u‖ ^ 2 ≤ ‖u + t • v‖ ^ 2 :=
        sq_le_sq₀ (norm_nonneg u) (norm_nonneg (u + t • v)) |>.mpr hle
      simp only [l2_norm_sq, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
        smul_eq_mul] at hsq
      have hcancel : (u.fst + t * v.fst) ^ 2 + (u.snd + t * v.snd) ^ 2 =
          (u.fst ^ 2 + u.snd ^ 2) -
          (u.fst * v.fst + u.snd * v.snd) ^ 2 / (v.fst ^ 2 + v.snd ^ 2) := by
        dsimp [t]
        field_simp [ne_of_gt hv_pos]
        ring
      rw [hcancel] at hsq
      have hnonpos : (u.fst * v.fst + u.snd * v.snd) ^ 2 / (v.fst ^ 2 + v.snd ^ 2) ≤ 0 := by
        linarith
      have hdiv_nonneg : 0 ≤ (u.fst * v.fst + u.snd * v.snd) ^ 2 / (v.fst ^ 2 + v.snd ^ 2) :=
        div_nonneg (sq_nonneg _) (le_of_lt hv_pos)
      have hdiv_zero : (u.fst * v.fst + u.snd * v.snd) ^ 2 / (v.fst ^ 2 + v.snd ^ 2) = 0 :=
        le_antisymm hnonpos hdiv_nonneg
      have hsq_zero : (u.fst * v.fst + u.snd * v.snd) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hdiv_zero).resolve_right (ne_of_gt hv_pos)
      nlinarith
  · intro horth t
    have hsq : ‖u‖ ^ 2 ≤ ‖u + t • v‖ ^ 2 := by
      simp only [l2_norm_sq, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
        smul_eq_mul]
      have hexp : (u.fst + t * v.fst) ^ 2 + (u.snd + t * v.snd) ^ 2 =
          (u.fst ^ 2 + u.snd ^ 2) + 2 * t * (u.fst * v.fst + u.snd * v.snd) +
          t ^ 2 * (v.fst ^ 2 + v.snd ^ 2) := by ring
      rw [hexp, horth]
      nlinarith [sq_nonneg t, sq_nonneg v.fst, sq_nonneg v.snd]
    exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg (u + t • v))).mp hsq

theorem l2_birkhoff_james_symmetry : BirkhoffJamesSymmetry (Plane 2) :=
  birkhoff_james_symm_of_parallelogram l2_parallelogram

/-- The Apollonius median identity on a normed space X. -/
def ApolloniusIdentity (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ x y z : X, 2 * (‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) = ‖x - y‖ ^ 2 + ‖(x - z) + (y - z)‖ ^ 2

omit [NormedSpace ℝ X] in
theorem apollonius_iff_parallelogram : ApolloniusIdentity X ↔ Parallelogram X := by
  constructor
  · intro hA u v
    have h := hA u v 0
    simp only [sub_zero] at h
    linarith
  · intro hP x y z
    have h := hP (x - z) (y - z)
    have hsub : (x - z) - (y - z) = x - y := sub_sub_sub_cancel_right x y z
    rw [hsub] at h
    linarith

theorem l1_fails_apollonius : ¬ ApolloniusIdentity (Plane 1) := by
  rw [apollonius_iff_parallelogram]
  exact l1_fails_parallelogram

/-- Schoenberg's (1938) four-point form ∑_{i,j} c_i c_j ‖x_i - x_j‖² for zero-sum weights.
    It is ≤ 0 whenever the squared distance is of negative type, as in Euclidean space. -/
def schoenbergFourPointForm (x0 x1 x2 x3 : X) (c0 c1 c2 c3 : ℝ) : ℝ :=
  2 * (c0 * c1 * ‖x0 - x1‖ ^ 2 + c0 * c2 * ‖x0 - x2‖ ^ 2 + c0 * c3 * ‖x0 - x3‖ ^ 2 +
       c1 * c2 * ‖x1 - x2‖ ^ 2 + c1 * c3 * ‖x1 - x3‖ ^ 2 + c2 * c3 * ‖x2 - x3‖ ^ 2)

theorem l2_schoenberg_four_point_negative_type (x0 x1 x2 x3 : Plane 2)
    (c0 c1 c2 c3 : ℝ) (hsum : c0 + c1 + c2 + c3 = 0) :
    schoenbergFourPointForm x0 x1 x2 x3 c0 c1 c2 c3 ≤ 0 := by
  dsimp [schoenbergFourPointForm]
  simp only [l2_norm_sq, WithLp.sub_fst, WithLp.sub_snd]
  have hc3 : c3 = -(c0 + c1 + c2) := by linarith
  rw [hc3]
  have hid : 2 * (c0 * c1 * ((x0.fst - x1.fst) ^ 2 + (x0.snd - x1.snd) ^ 2) +
      c0 * c2 * ((x0.fst - x2.fst) ^ 2 + (x0.snd - x2.snd) ^ 2) +
      c0 * -(c0 + c1 + c2) * ((x0.fst - x3.fst) ^ 2 + (x0.snd - x3.snd) ^ 2) +
      c1 * c2 * ((x1.fst - x2.fst) ^ 2 + (x1.snd - x2.snd) ^ 2) +
      c1 * -(c0 + c1 + c2) * ((x1.fst - x3.fst) ^ 2 + (x1.snd - x3.snd) ^ 2) +
      c2 * -(c0 + c1 + c2) * ((x2.fst - x3.fst) ^ 2 + (x2.snd - x3.snd) ^ 2)) =
      -2 * ((c0 * (x0.fst - x3.fst) + c1 * (x1.fst - x3.fst) + c2 * (x2.fst - x3.fst)) ^ 2 +
            (c0 * (x0.snd - x3.snd) + c1 * (x1.snd - x3.snd) + c2 * (x2.snd - x3.snd)) ^ 2) := by
    ring
  rw [hid]
  nlinarith [sq_nonneg (c0 * (x0.fst - x3.fst) + c1 * (x1.fst - x3.fst) + c2 * (x2.fst - x3.fst)),
             sq_nonneg (c0 * (x0.snd - x3.snd) + c1 * (x1.snd - x3.snd) + c2 * (x2.snd - x3.snd))]

theorem l1_fails_schoenberg_four_point_negative_type :
    schoenbergFourPointForm
      (WithLp.toLp 1 (0, 0) : Plane 1)
      (WithLp.toLp 1 (1, 0) : Plane 1)
      (WithLp.toLp 1 (1, 1) : Plane 1)
      (WithLp.toLp 1 (0, 1) : Plane 1)
      1 (-1) 1 (-1) = 8 := by
  norm_num [schoenbergFourPointForm, WithLp.prod_norm_eq_of_L1]

/-- Fréchet's (1935) three-vector identity, which holds exactly in inner-product spaces. -/
def FrechetIdentity (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ u v w : X,
    ‖u + v + w‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 =
    ‖u + v‖ ^ 2 + ‖v + w‖ ^ 2 + ‖w + u‖ ^ 2

theorem frechet_iff_parallelogram : FrechetIdentity X ↔ Parallelogram X := by
  constructor
  · intro hF u v
    have h := hF u v (-v)
    have h1 : u + v + -v = u := by abel
    have h2 : v + -v = (0 : X) := by abel
    have h3 : -v + u = u - v := by abel
    rw [h1, h2, h3, norm_neg, norm_zero] at h
    linarith
  · intro hP u v w
    let := reconstructedInnerProduct hP
    have h1 := norm_add_sq_real (u + v) w
    have h2 := norm_add_sq_real u v
    have h3 := norm_add_sq_real v w
    have h4 := norm_add_sq_real w u
    have h5 : inner ℝ (u + v) w = inner ℝ u w + inner ℝ v w := inner_add_left u v w
    have h6 : inner ℝ w u = inner ℝ u w := real_inner_comm u w
    linarith

theorem l1_fails_frechet : ¬ FrechetIdentity (Plane 1) := by
  rw [frechet_iff_parallelogram]
  exact l1_fails_parallelogram

/-- Ficken's (1944) rhombus symmetry, one direction: under the Parallelogram Law,
    equal-norm vectors (‖u‖ = ‖v‖) satisfy ‖s•u + t•v‖² = ‖t•u + s•v‖² for all s, t ∈ ℝ. -/
theorem ficken_symm_of_parallelogram (hP : Parallelogram X) (u v : X) (huv : ‖u‖ = ‖v‖) (s t : ℝ) :
    ‖s • u + t • v‖ ^ 2 = ‖t • u + s • v‖ ^ 2 := by
  let := reconstructedInnerProduct hP
  have h1 := norm_add_sq_real (s • u) (t • v)
  have h2 := norm_add_sq_real (t • u) (s • v)
  have hi1 : inner ℝ (s • u) (t • v) = s * (t * inner ℝ u v) := by
    rw [real_inner_smul_left, real_inner_smul_right]
  have hi2 : inner ℝ (t • u) (s • v) = t * (s * inner ℝ u v) := by
    rw [real_inner_smul_left, real_inner_smul_right]
  have hn_su : ‖s • u‖ ^ 2 = s ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hn_tv : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hn_tu : ‖t • u‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hn_sv : ‖s • v‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [huv] at hn_su hn_tu
  linarith

theorem l1_fails_ficken_symm :
    let u : Plane 1 := WithLp.toLp 1 (1, 0)
    let v : Plane 1 := WithLp.toLp 1 (1 / 2, 1 / 2)
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖(2 : ℝ) • u + (-1 : ℝ) • v‖ ^ 2 ≠ ‖(-1 : ℝ) • u + (2 : ℝ) • v‖ ^ 2 := by
  norm_num [WithLp.prod_norm_eq_of_L1]

omit [NormedSpace ℝ X] in
/-- Under the Parallelogram Law, James isosceles orthogonality (‖u+v‖² = ‖u-v‖²)
    is equivalent to Pythagorean orthogonality (‖u+v‖² = ‖u‖² + ‖v‖²). -/
theorem isosceles_iff_pythagorean_of_parallelogram (hP : Parallelogram X) (u v : X) :
    ‖u + v‖ ^ 2 = ‖u - v‖ ^ 2 ↔ ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hp := hP u v
  constructor <;> intro h <;> linarith

theorem l1_isosceles_without_pythagorean :
    let u : Plane 1 := WithLp.toLp 1 (1, 0)
    let v : Plane 1 := WithLp.toLp 1 (0, 1)
    ‖u + v‖ ^ 2 = ‖u - v‖ ^ 2 ∧ ‖u + v‖ ^ 2 ≠ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  norm_num [WithLp.prod_norm_eq_of_L1]

/-- Euler's four-square identity (multiplicativity of the quaternion norm). -/
theorem euler_four_square_identity (x0 x1 x2 x3 y0 y1 y2 y3 : ℝ) :
    (x0 * y0 - x1 * y1 - x2 * y2 - x3 * y3) ^ 2 +
    (x0 * y1 + x1 * y0 + x2 * y3 - x3 * y2) ^ 2 +
    (x0 * y2 - x1 * y3 + x2 * y0 + x3 * y1) ^ 2 +
    (x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0) ^ 2 =
    (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
  ring

/-- The Hopf map S³ → S²: for z₀ = a₀ + i b₀ and z₁ = a₁ + i b₁ the point
    (2 Re z̄₀z₁, 2 Im z̄₀z₁, |z₀|² - |z₁|²) has length |z₀|² + |z₁|². -/
theorem hopf_fibration_bloch_norm_identity (a0 b0 a1 b1 : ℝ) :
    (2 * (a0 * a1 + b0 * b1)) ^ 2 +
    (2 * (a0 * b1 - b0 * a1)) ^ 2 +
    ((a0 ^ 2 + b0 ^ 2) - (a1 ^ 2 + b1 ^ 2)) ^ 2 =
    ((a0 ^ 2 + b0 ^ 2) + (a1 ^ 2 + b1 ^ 2)) ^ 2 := by
  ring

/-- Scalar step only: 1 - 2c² ≥ 0 exactly when |4c| ≤ 2√2. For the correlators
    E₀₀ = E₀₁ = E₁₀ = -E₁₁ = c with ⟨A₀, A₁⟩ = ⟨B₀, B₁⟩ = 0, the Schur complement of the 4 × 4
    Gram matrix is (1 - 2c²) I; that matrix reduction is not formalized here. -/
theorem schur_complement_gram_psd_iff_tsirelson (c : ℝ) :
    0 ≤ 1 - 2 * c ^ 2 ↔ |4 * c| ≤ 2 * Real.sqrt 2 := by
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ 2 * Real.sqrt 2 := by positivity
  rw [← sq_le_sq₀ (abs_nonneg (4 * c)) hpos, sq_abs]
  constructor <;> intro h <;> nlinarith [hsqrt]

/-- Simplicial positive orthant cone R_≥0² (whose normalized base is the classical l1
    probability simplex). -/
def PositiveOrthant2D (x : ℝ × ℝ) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2

/-- The positive orthant ℝ_≥0² is self-dual under the standard pairing, although its
    normalized base is the classical l1 simplex. So cone self-duality alone does not select
    p = 2; the Hölder exponent statement above is about the symmetric lᵖ family only.
    Each y in the orthant also splits as (y.1, 0) + (0, y.2), two orthogonal rays of the
    cone (the cone is a direct sum). -/
theorem positive_orthant_self_dual (y : ℝ × ℝ) :
    ((∀ x : ℝ × ℝ, PositiveOrthant2D x → 0 ≤ x.1 * y.1 + x.2 * y.2) ↔
      PositiveOrthant2D y) ∧
    (PositiveOrthant2D y →
      PositiveOrthant2D (y.1, 0) ∧ PositiveOrthant2D (0, y.2) ∧
      y = (y.1, 0) + (0, y.2) ∧ y.1 * 0 + 0 * y.2 = 0) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      have h1 := h (1, 0) ⟨by norm_num, by norm_num⟩
      have h2 := h (0, 1) ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy1, hy2⟩ x ⟨hx1, hx2⟩
      nlinarith
  · rintro ⟨hy1, hy2⟩
    refine ⟨⟨hy1, le_refl 0⟩, ⟨le_refl 0, hy2⟩, ?_, by ring⟩
    ext <;> simp

/-- Standard positive real embedding ι(a, b) = a + b√2 of Q(√2) coefficient pairs. -/
def qsqrt2Eval (c : ℝ × ℝ) : ℝ := c.1 + c.2 * Real.sqrt 2

/-- Galois-conjugate real embedding ι(σ(a, b)) = a - b√2 sending √2 ↦ -√2. -/
def qsqrt2ConjEval (c : ℝ × ℝ) : ℝ := c.1 - c.2 * Real.sqrt 2

/-- Standard Born quadratic readout g_Born(c) = ι(c)². -/
def qsqrt2BornReadout (c : ℝ × ℝ) : ℝ := (qsqrt2Eval c) ^ 2

/-- Galois-conjugate quadratic readout g_σ(c) = ι(σ(c))². -/
def qsqrt2ConjReadout (c : ℝ × ℝ) : ℝ := (qsqrt2ConjEval c) ^ 2

/-- Convex-combination Q-quadratic readout g_λ(c) = λ g_Born(c) + (1 - λ) g_σ(c). -/
def qsqrt2ConvexReadout (lam : ℝ) (c : ℝ × ℝ) : ℝ :=
  lam * qsqrt2BornReadout c + (1 - lam) * qsqrt2ConjReadout c

/-- Exact 2-sector Hadamard sum output (a + b) / √2 in Q(√2) coefficient coordinates. -/
def qsqrt2HadamardPlus (a b : ℝ × ℝ) : ℝ × ℝ := (a.2 + b.2, (a.1 + b.1) / 2)

/-- Exact 2-sector Hadamard difference output (a - b) / √2 in Q(√2) coefficient coordinates. -/
def qsqrt2HadamardMinus (a b : ℝ × ℝ) : ℝ × ℝ := (a.2 - b.2, (a.1 - b.1) / 2)

/-- The Galois-conjugate rule g_σ(c) = σ(c)² and every convex combination
    g_λ(c) = λ g_Born(c) + (1 - λ) g_σ(c) satisfy the exact same 2-sector Hadamard
    weight-conservation law g((a+b)/√2) + g((a-b)/√2) = g(a) + g(b) as the standard Born rule. -/
theorem qsqrt2_galois_conjugate_hadamard_conservation (a b : ℝ × ℝ) :
    0 ≤ qsqrt2ConjReadout a ∧
    qsqrt2BornReadout (qsqrt2HadamardPlus a b) +
      qsqrt2BornReadout (qsqrt2HadamardMinus a b) =
      qsqrt2BornReadout a + qsqrt2BornReadout b ∧
    qsqrt2ConjReadout (qsqrt2HadamardPlus a b) +
      qsqrt2ConjReadout (qsqrt2HadamardMinus a b) =
      qsqrt2ConjReadout a + qsqrt2ConjReadout b ∧
    (∀ lam : ℝ,
      qsqrt2ConvexReadout lam (qsqrt2HadamardPlus a b) +
        qsqrt2ConvexReadout lam (qsqrt2HadamardMinus a b) =
        qsqrt2ConvexReadout lam a + qsqrt2ConvexReadout lam b) := by
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hborn :
      qsqrt2BornReadout (qsqrt2HadamardPlus a b) +
        qsqrt2BornReadout (qsqrt2HadamardMinus a b) =
        qsqrt2BornReadout a + qsqrt2BornReadout b := by
    dsimp [qsqrt2BornReadout, qsqrt2Eval, qsqrt2HadamardPlus, qsqrt2HadamardMinus]
    linear_combination ((a.1 ^ 2 + b.1 ^ 2) / 2 - (a.2 ^ 2 + b.2 ^ 2)) * hsqrt
  have hconj :
      qsqrt2ConjReadout (qsqrt2HadamardPlus a b) +
        qsqrt2ConjReadout (qsqrt2HadamardMinus a b) =
        qsqrt2ConjReadout a + qsqrt2ConjReadout b := by
    dsimp [qsqrt2ConjReadout, qsqrt2ConjEval, qsqrt2HadamardPlus, qsqrt2HadamardMinus]
    linear_combination ((a.1 ^ 2 + b.1 ^ 2) / 2 - (a.2 ^ 2 + b.2 ^ 2)) * hsqrt
  refine ⟨sq_nonneg _, hborn, hconj, fun lam => ?_⟩
  dsimp [qsqrt2ConvexReadout]
  linear_combination lam * hborn + (1 - lam) * hconj

/-- On the normalized Q(√2) state c = (-(3+8√2)/17, (12-2√2)/17), the Born rule,
    the Galois-conjugate rule, and the midpoint convex combination g_{1/2} all sum to 1 yet
    assign distinct sector weights, while g_{1/2} fails multiplicativity on 1 + √2
    (since (1 + √2)² = 3 + 2√2 has readout 17 ≠ 3² = 9), showing that both a fixed real
    embedding and a multiplicative power-law form are required in addition to Hadamard conservation. -/
theorem qsqrt2_galois_conjugate_state_divergence :
    let c1 : ℝ × ℝ := (-3 / 17, -8 / 17)
    let c2 : ℝ × ℝ := (12 / 17, -2 / 17)
    qsqrt2BornReadout c1 = (137 + 48 * Real.sqrt 2) / 289 ∧
    qsqrt2BornReadout c2 = (152 - 48 * Real.sqrt 2) / 289 ∧
    qsqrt2ConjReadout c1 = (137 - 48 * Real.sqrt 2) / 289 ∧
    qsqrt2ConjReadout c2 = (152 + 48 * Real.sqrt 2) / 289 ∧
    qsqrt2BornReadout c1 + qsqrt2BornReadout c2 = 1 ∧
    qsqrt2ConjReadout c1 + qsqrt2ConjReadout c2 = 1 ∧
    qsqrt2ConjReadout c1 ≠ qsqrt2BornReadout c1 ∧
    qsqrt2ConvexReadout (1 / 2) c1 = 137 / 289 ∧
    qsqrt2ConvexReadout (1 / 2) c2 = 152 / 289 ∧
    qsqrt2ConvexReadout (1 / 2) c1 + qsqrt2ConvexReadout (1 / 2) c2 = 1 ∧
    qsqrt2ConvexReadout (1 / 2) (3, 2) ≠ (qsqrt2ConvexReadout (1 / 2) (1, 1)) ^ 2 := by
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hb1 : qsqrt2BornReadout (-3 / 17, -8 / 17) = (137 + 48 * Real.sqrt 2) / 289 := by
    dsimp [qsqrt2BornReadout, qsqrt2Eval]
    linear_combination (64 / 289 : ℝ) * hsqrt
  have hb2 : qsqrt2BornReadout (12 / 17, -2 / 17) = (152 - 48 * Real.sqrt 2) / 289 := by
    dsimp [qsqrt2BornReadout, qsqrt2Eval]
    linear_combination (4 / 289 : ℝ) * hsqrt
  have hc1 : qsqrt2ConjReadout (-3 / 17, -8 / 17) = (137 - 48 * Real.sqrt 2) / 289 := by
    dsimp [qsqrt2ConjReadout, qsqrt2ConjEval]
    linear_combination (64 / 289 : ℝ) * hsqrt
  have hc2 : qsqrt2ConjReadout (12 / 17, -2 / 17) = (152 + 48 * Real.sqrt 2) / 289 := by
    dsimp [qsqrt2ConjReadout, qsqrt2ConjEval]
    linear_combination (4 / 289 : ℝ) * hsqrt
  have hconv1 : qsqrt2ConvexReadout (1 / 2) (-3 / 17, -8 / 17) = 137 / 289 := by
    dsimp [qsqrt2ConvexReadout]
    rw [hb1, hc1]
    ring
  have hconv2 : qsqrt2ConvexReadout (1 / 2) (12 / 17, -2 / 17) = 152 / 289 := by
    dsimp [qsqrt2ConvexReadout]
    rw [hb2, hc2]
    ring
  have hu1 : qsqrt2ConvexReadout (1 / 2) (1, 1) = 3 := by
    dsimp [qsqrt2ConvexReadout, qsqrt2BornReadout, qsqrt2ConjReadout, qsqrt2Eval, qsqrt2ConjEval]
    linear_combination (1 : ℝ) * hsqrt
  have hu2 : qsqrt2ConvexReadout (1 / 2) (3, 2) = 17 := by
    dsimp [qsqrt2ConvexReadout, qsqrt2BornReadout, qsqrt2ConjReadout, qsqrt2Eval, qsqrt2ConjEval]
    linear_combination (4 : ℝ) * hsqrt
  refine ⟨hb1, hb2, hc1, hc2, ?_, ?_, ?_, hconv1, hconv2, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hc1, hb1]
    intro heq
    linarith
  · linarith
  · rw [hu1, hu2]
    norm_num

/-- In a fixed real embedding on (3/5, 4/5), the quadratic Born sum is conserved under
    the 2-sector Hadamard rotation (1 = 1), whereas the quartic power-law rival |c_i|⁴ changes
    total weight from 337/625 to 2402/2500. -/
theorem quartic_rival_breaks_hadamard_conservation :
    let c1 : ℝ := 3 / 5
    let c2 : ℝ := 4 / 5
    let h1 : ℝ := (c1 + c2) / Real.sqrt 2
    let h2 : ℝ := (c1 - c2) / Real.sqrt 2
    c1 ^ 2 + c2 ^ 2 = 1 ∧
    h1 ^ 2 + h2 ^ 2 = 1 ∧
    c1 ^ 4 + c2 ^ 4 = 337 / 625 ∧
    h1 ^ 4 + h2 ^ 4 = 2402 / 2500 ∧
    c1 ^ 4 + c2 ^ 4 ≠ h1 ^ 4 + h2 ^ 4 := by
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hh1_sq : ((3 / 5 + 4 / 5 : ℝ) / Real.sqrt 2) ^ 2 = 49 / 50 := by
    rw [div_pow, hsqrt]
    norm_num
  have hh2_sq : ((3 / 5 - 4 / 5 : ℝ) / Real.sqrt 2) ^ 2 = 1 / 50 := by
    rw [div_pow, hsqrt]
    norm_num
  have hh1_pow4 : ((3 / 5 + 4 / 5 : ℝ) / Real.sqrt 2) ^ 4 = 2401 / 2500 := by
    calc ((3 / 5 + 4 / 5 : ℝ) / Real.sqrt 2) ^ 4
        = (((3 / 5 + 4 / 5 : ℝ) / Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = (49 / 50 : ℝ) ^ 2 := by rw [hh1_sq]
      _ = 2401 / 2500 := by norm_num
  have hh2_pow4 : ((3 / 5 - 4 / 5 : ℝ) / Real.sqrt 2) ^ 4 = 1 / 2500 := by
    calc ((3 / 5 - 4 / 5 : ℝ) / Real.sqrt 2) ^ 4
        = (((3 / 5 - 4 / 5 : ℝ) / Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = (1 / 50 : ℝ) ^ 2 := by rw [hh2_sq]
      _ = 1 / 2500 := by norm_num
  refine ⟨by norm_num, ?_, by norm_num, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-- The 5×5 Cayley-Menger determinant for four points x0, x1, x2, x3 in a normed
    space X, expressed via the polarized distance Gram entries
    g_{ij} = (‖x_i - x_0‖² + ‖x_j - x_0‖² - ‖x_i - x_j‖²) / 2 as 8 * det(G). -/
def cayleyMengerFourPointDet (x0 x1 x2 x3 : X) : ℝ :=
  let d01 := ‖x0 - x1‖ ^ 2
  let d02 := ‖x0 - x2‖ ^ 2
  let d03 := ‖x0 - x3‖ ^ 2
  let d12 := ‖x1 - x2‖ ^ 2
  let d13 := ‖x1 - x3‖ ^ 2
  let d23 := ‖x2 - x3‖ ^ 2
  let g11 := d01
  let g22 := d02
  let g33 := d03
  let g12 := (d01 + d02 - d12) / 2
  let g13 := (d01 + d03 - d13) / 2
  let g23 := (d02 + d03 - d23) / 2
  8 * (g11 * (g22 * g33 - g23 * g23) -
       g12 * (g12 * g33 - g23 * g13) +
       g13 * (g12 * g23 - g22 * g13))

/-- For any four points in the Euclidean plane Plane 2, the 4-point
    Cayley-Menger determinant vanishes identically (3-simplex volume² = 0 in R²). -/
theorem l2_cayley_menger_four_point_zero (x0 x1 x2 x3 : Plane 2) :
    cayleyMengerFourPointDet x0 x1 x2 x3 = 0 := by
  dsimp [cayleyMengerFourPointDet]
  simp only [l2_norm_sq, WithLp.sub_fst, WithLp.sub_snd]
  ring

/-- On the unit square {(0,0), (1,0), (1,1), (0,1)} in Plane 1, the 4-point
    Cayley-Menger determinant evaluates to -128 ≠ 0, obstructing isometric Euclidean embedding. -/
theorem l1_fails_cayley_menger_four_point :
    cayleyMengerFourPointDet
      (WithLp.toLp 1 (0, 0) : Plane 1)
      (WithLp.toLp 1 (1, 0) : Plane 1)
      (WithLp.toLp 1 (1, 1) : Plane 1)
      (WithLp.toLp 1 (0, 1) : Plane 1) = -128 := by
  norm_num [cayleyMengerFourPointDet, WithLp.prod_norm_eq_of_L1]

/-- For any three vectors u0, u1, u2 in Plane 2, the 3×3 entrywise-squared
    Schur-Hadamard Gram matrix H_{ij} = ⟨u_i, u_j⟩² has non-negative quadratic form and
    non-negative determinant. -/
theorem schur_hadamard_product_psd (u0 u1 u2 : Plane 2) (c0 c1 c2 : ℝ) :
    let g00 := u0.fst * u0.fst + u0.snd * u0.snd
    let g01 := u0.fst * u1.fst + u0.snd * u1.snd
    let g02 := u0.fst * u2.fst + u0.snd * u2.snd
    let g11 := u1.fst * u1.fst + u1.snd * u1.snd
    let g12 := u1.fst * u2.fst + u1.snd * u2.snd
    let g22 := u2.fst * u2.fst + u2.snd * u2.snd
    0 ≤ c0 ^ 2 * g00 ^ 2 + c1 ^ 2 * g11 ^ 2 + c2 ^ 2 * g22 ^ 2 +
        2 * c0 * c1 * g01 ^ 2 + 2 * c0 * c2 * g02 ^ 2 + 2 * c1 * c2 * g12 ^ 2 ∧
    0 ≤ g00 ^ 2 * (g11 ^ 2 * g22 ^ 2 - g12 ^ 4) -
        g01 ^ 2 * (g01 ^ 2 * g22 ^ 2 - g12 ^ 2 * g02 ^ 2) +
        g02 ^ 2 * (g01 ^ 2 * g12 ^ 2 - g11 ^ 2 * g02 ^ 2) := by
  dsimp only
  have hquad :
      c0 ^ 2 * (u0.fst * u0.fst + u0.snd * u0.snd) ^ 2 +
      c1 ^ 2 * (u1.fst * u1.fst + u1.snd * u1.snd) ^ 2 +
      c2 ^ 2 * (u2.fst * u2.fst + u2.snd * u2.snd) ^ 2 +
      2 * c0 * c1 * (u0.fst * u1.fst + u0.snd * u1.snd) ^ 2 +
      2 * c0 * c2 * (u0.fst * u2.fst + u0.snd * u2.snd) ^ 2 +
      2 * c1 * c2 * (u1.fst * u2.fst + u1.snd * u2.snd) ^ 2 =
      (c0 * u0.fst ^ 2 + c1 * u1.fst ^ 2 + c2 * u2.fst ^ 2) ^ 2 +
      2 * (c0 * u0.fst * u0.snd + c1 * u1.fst * u1.snd + c2 * u2.fst * u2.snd) ^ 2 +
      (c0 * u0.snd ^ 2 + c1 * u1.snd ^ 2 + c2 * u2.snd ^ 2) ^ 2 := by ring
  have hdet :
      (u0.fst * u0.fst + u0.snd * u0.snd) ^ 2 *
        ((u1.fst * u1.fst + u1.snd * u1.snd) ^ 2 * (u2.fst * u2.fst + u2.snd * u2.snd) ^ 2 -
         (u1.fst * u2.fst + u1.snd * u2.snd) ^ 4) -
      (u0.fst * u1.fst + u0.snd * u1.snd) ^ 2 *
        ((u0.fst * u1.fst + u0.snd * u1.snd) ^ 2 * (u2.fst * u2.fst + u2.snd * u2.snd) ^ 2 -
         (u1.fst * u2.fst + u1.snd * u2.snd) ^ 2 * (u0.fst * u2.fst + u0.snd * u2.snd) ^ 2) +
      (u0.fst * u2.fst + u0.snd * u2.snd) ^ 2 *
        ((u0.fst * u1.fst + u0.snd * u1.snd) ^ 2 * (u1.fst * u2.fst + u1.snd * u2.snd) ^ 2 -
         (u1.fst * u1.fst + u1.snd * u1.snd) ^ 2 * (u0.fst * u2.fst + u0.snd * u2.snd) ^ 2) =
      2 * ((u0.fst * u1.snd - u0.snd * u1.fst) *
           (u1.fst * u2.snd - u1.snd * u2.fst) *
           (u2.fst * u0.snd - u2.snd * u0.fst)) ^ 2 := by ring
  rw [hquad, hdet]
  exact ⟨by positivity, by positivity⟩

/-- Polarized norm overlap B(u, v) = (‖u + v‖² - ‖u - v‖²) / 4 on any normed space X. -/
def polarizedOverlap (u v : X) : ℝ :=
  (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4

/-- On Plane 1, the 3×3 polarized cosine overlap matrix for the three unit
    vectors u0 = (1, 0), u1 = (0, 1), u2 = (1/2, 1/2) has determinant -1/8 < 0, violating
    Gram positive semidefiniteness. -/
theorem l1_cosine_gram_fails_psd :
    let u0 : Plane 1 := WithLp.toLp 1 (1, 0)
    let u1 : Plane 1 := WithLp.toLp 1 (0, 1)
    let u2 : Plane 1 := WithLp.toLp 1 (1 / 2, 1 / 2)
    let b00 := polarizedOverlap u0 u0
    let b01 := polarizedOverlap u0 u1
    let b02 := polarizedOverlap u0 u2
    let b11 := polarizedOverlap u1 u1
    let b12 := polarizedOverlap u1 u2
    let b22 := polarizedOverlap u2 u2
    ‖u0‖ = 1 ∧ ‖u1‖ = 1 ∧ ‖u2‖ = 1 ∧
    b00 * (b11 * b22 - b12 * b12) -
      b01 * (b01 * b22 - b12 * b02) +
      b02 * (b01 * b12 - b11 * b02) = -1 / 8 := by
  norm_num [polarizedOverlap, WithLp.prod_norm_eq_of_L1]

/-- Landau's commutator identity in any associative
    ring R: for reflections a0² = a1² = b0² = b1² = 1 with [a_i, b_j] = 0,
    (a0 b0 + a0 b1 + a1 b0 - a1 b1)² = 4 - [a0, a1][b0, b1]. -/
theorem landau_chsh_sq_commutator_identity {R : Type*} [Ring R]
    (a0 a1 b0 b1 : R)
    (ha0 : a0 * a0 = 1) (ha1 : a1 * a1 = 1)
    (hb0 : b0 * b0 = 1) (hb1 : b1 * b1 = 1)
    (hab00 : a0 * b0 = b0 * a0) (hab01 : a0 * b1 = b1 * a0)
    (hab10 : a1 * b0 = b0 * a1) (hab11 : a1 * b1 = b1 * a1) :
    (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1) ^ 2 =
    (1 + 1 + 1 + 1) - (a0 * a1 - a1 * a0) * (b0 * b1 - b1 * b0) := by
  have hba00 : ∀ x, x * b0 * a0 = x * a0 * b0 := fun x => by rw [mul_assoc, ← hab00, ← mul_assoc]
  have hba01 : ∀ x, x * b1 * a0 = x * a0 * b1 := fun x => by rw [mul_assoc, ← hab01, ← mul_assoc]
  have hba10 : ∀ x, x * b0 * a1 = x * a1 * b0 := fun x => by rw [mul_assoc, ← hab10, ← mul_assoc]
  have hba11 : ∀ x, x * b1 * a1 = x * a1 * b1 := fun x => by rw [mul_assoc, ← hab11, ← mul_assoc]
  have hb0s : ∀ x, x * b0 * b0 = x := fun x => by rw [mul_assoc, hb0, mul_one]
  have hb1s : ∀ x, x * b1 * b1 = x := fun x => by rw [mul_assoc, hb1, mul_one]
  simp only [sq, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc,
    hba00, hba01, hba10, hba11, ha0, ha1, hb0, hb1, hb0s, hb1s, one_mul]
  abel

/-- A linear operator T : H →ₗ[ℝ] H on a real inner product space is a self-adjoint reflection
    if ⟨T φ, ψ⟩ = ⟨φ, T ψ⟩ and T(T φ) = φ for all φ, ψ ∈ H. -/
def IsSelfAdjointReflection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) : Prop :=
  (∀ φ ψ : H, inner ℝ (T φ) ψ = inner ℝ φ (T ψ)) ∧ (∀ φ : H, T (T φ) = φ)

/-- Every self-adjoint reflection on a real inner product space preserves norms; this states
    the half used below, ‖T φ‖ ≤ ‖φ‖. -/
theorem selfAdjointReflection_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) (hT : IsSelfAdjointReflection T) (φ : H) :
    ‖T φ‖ ≤ ‖φ‖ := by
  rcases hT with ⟨hsa, hinv⟩
  have h1 := norm_sub_sq_real (T φ) (T φ)
  rw [sub_self, norm_zero] at h1
  have h2 := norm_sub_sq_real φ φ
  rw [sub_self, norm_zero] at h2
  have h3 : inner ℝ (T φ) (T φ) = inner ℝ φ φ := by rw [hsa φ (T φ), hinv φ]
  have hsq : ‖T φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg (T φ)) (norm_nonneg φ)).mp hsq

/-- On any real inner product space H, contractive linear observables
    A0, A1, B0, B1 : H →ₗ[ℝ] H (and in particular any self-adjoint reflections satisfying
    A_i² = I, B_j² = I) obey the squared CHSH operator norm bound
    ‖(A0(B0 + B1) + A1(B0 - B1)) ψ‖² ≤ 8 ‖ψ‖². -/
theorem landau_chsh_operator_norm_sq_le_eight {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A0 A1 B0 B1 : H →ₗ[ℝ] H)
    (ψ : H) :
    ((∀ φ, ‖A0 φ‖ ≤ ‖φ‖) → (∀ φ, ‖A1 φ‖ ≤ ‖φ‖) →
     (∀ φ, ‖B0 φ‖ ≤ ‖φ‖) → (∀ φ, ‖B1 φ‖ ≤ ‖φ‖) →
      ‖A0 (B0 ψ + B1 ψ) + A1 (B0 ψ - B1 ψ)‖ ^ 2 ≤ 8 * ‖ψ‖ ^ 2) ∧
    (IsSelfAdjointReflection A0 → IsSelfAdjointReflection A1 →
     IsSelfAdjointReflection B0 → IsSelfAdjointReflection B1 →
      ‖A0 (B0 ψ + B1 ψ) + A1 (B0 ψ - B1 ψ)‖ ^ 2 ≤ 8 * ‖ψ‖ ^ 2) := by
  have hmain :
      (∀ φ, ‖A0 φ‖ ≤ ‖φ‖) → (∀ φ, ‖A1 φ‖ ≤ ‖φ‖) →
      (∀ φ, ‖B0 φ‖ ≤ ‖φ‖) → (∀ φ, ‖B1 φ‖ ≤ ‖φ‖) →
      ‖A0 (B0 ψ + B1 ψ) + A1 (B0 ψ - B1 ψ)‖ ^ 2 ≤ 8 * ‖ψ‖ ^ 2 := by
    intro hA0 hA1 hB0 hB1
    set u := B0 ψ + B1 ψ
    set v := B0 ψ - B1 ψ
    have htri : ‖A0 u + A1 v‖ ≤ ‖u‖ + ‖v‖ :=
      (norm_add_le (A0 u) (A1 v)).trans (add_le_add (hA0 u) (hA1 v))
    have hsq : ‖A0 u + A1 v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg u) (norm_nonneg v))).mpr htri
    have hpar : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 2 * (‖B0 ψ‖ ^ 2 + ‖B1 ψ‖ ^ 2) := by
      simpa [u, v, pow_two] using parallelogram_law_with_norm ℝ (B0 ψ) (B1 ψ)
    have hB0_sq : ‖B0 ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hB0 ψ)
    have hB1_sq : ‖B1 ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hB1 ψ)
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  refine ⟨hmain, fun hA0 hA1 hB0 hB1 => hmain
    (selfAdjointReflection_norm_le A0 hA0)
    (selfAdjointReflection_norm_le A1 hA1)
    (selfAdjointReflection_norm_le B0 hB0)
    (selfAdjointReflection_norm_le B1 hB1)⟩

/-- Ficken's (1944) equal-norm exchange symmetry on a normed space X:
    for any two equal-norm vectors ‖u‖ = ‖v‖ and scalars s, t ∈ ℝ,
    ‖s • u + t • v‖ = ‖t • u + s • v‖. -/
def FickenSymmetry (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ u v : X, ‖u‖ = ‖v‖ → ∀ s t : ℝ, ‖s • u + t • v‖ = ‖t • u + s • v‖

/-- Ficken's equal-norm exchange symmetry implies symmetry of Birkhoff-James
    orthogonality in any real normed space X, regardless of dimension. -/
theorem ficken_symm_implies_birkhoff_james_symm (hF : FickenSymmetry X) :
    BirkhoffJamesSymmetry X := by
  intro u v huv t
  by_cases hu : ‖u‖ = 0
  · have hu0 : u = 0 := norm_eq_zero.mp hu
    simp [hu0]
  · by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.mp hv
      simp [hv0]
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      set r : ℝ := ‖u‖ / ‖v‖
      have hr_pos : 0 < r := div_pos hu_pos hv_pos
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      set v' : X := r • v
      have huv' : ‖u‖ = ‖v'‖ := by
        dsimp [v', r]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, div_mul_cancel₀ ‖u‖ hv]
      have hex := hF u v' huv' 1 (r * t)
      have h1 : (1 : ℝ) • u + (r * t) • v' = u + (r ^ 2 * t) • v := by
        dsimp [v']
        rw [one_smul, smul_smul]
        congr 2
        ring
      have h2 : (r * t) • u + (1 : ℝ) • v' = r • (v + t • u) := by
        dsimp [v']
        rw [one_smul, smul_add, smul_smul, mul_comm r t]
        abel
      rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos] at hex
      have hbj := huv (r ^ 2 * t)
      have hle : ‖u‖ ≤ r * ‖v + t • u‖ := by linarith
      have hu_eq : ‖u‖ = r * ‖v‖ := by
        dsimp [r]
        exact (div_mul_cancel₀ ‖u‖ hv).symm
      rw [hu_eq] at hle
      exact le_of_mul_le_mul_left hle hr_pos

/-- Ficken's equal-norm exchange symmetry implies James's (1945) homogeneity of isosceles
    orthogonality: if ‖u + v‖ = ‖u - v‖, then ‖u + t • v‖ = ‖u - t • v‖ for every t ∈ ℝ. -/
theorem ficken_symm_implies_homogeneous_isosceles (hF : FickenSymmetry X)
    (u v : X) (hiso : ‖u + v‖ = ‖u - v‖) (t : ℝ) :
    ‖u + t • v‖ = ‖u - t • v‖ := by
  have hex := hF (u + v) (u - v) hiso ((1 + t) / 2) ((1 - t) / 2)
  have h1 : ((1 + t) / 2 : ℝ) • (u + v) + ((1 - t) / 2 : ℝ) • (u - v) = u + t • v := by
    module
  have h2 : ((1 - t) / 2 : ℝ) • (u + v) + ((1 + t) / 2 : ℝ) • (u - v) = u - t • v := by
    module
  rw [h1, h2] at hex
  exact hex

/-- The affine regular-hexagon Radon gauge ‖(x, y)‖_H = max(|x|, |y|, |x - y|) on ℝ². -/
def hexagonNorm (x : ℝ × ℝ) : ℝ :=
  max (max |x.1| |x.2|) |x.1 - x.2|

/-- Two-sector Radon hexagon countermodel: on ℝ² with ‖(x, y)‖_H = max(|x|, |y|, |x - y|),
    the unit vectors u = (1, 0) and v = (1/2, 1) satisfy mutual Birkhoff-James orthogonality
    (‖u + t • v‖_H ≥ 1 and ‖v + t • u‖_H ≥ 1 for all t ∈ ℝ), yet fail Ficken's equal-norm
    exchange symmetry at (2, 1) (5/2 ≠ 2), fail homogeneous isosceles orthogonality on
    (1, 1) and (3, -1) (4 = 4 but 5/2 ≠ 2), and support contractive linear probes f(x, y) = x
    and g(x, y) = x - y reaching CHSH = 3 (3² = 9 > 8) and violating the quadratic
    Information Causality condition (E_I² + E_II² = 9/8 > 1). -/
theorem hexagon_radon_reciprocity_without_ficken_reaches_three :
    let u : ℝ × ℝ := (1, 0)
    let v : ℝ × ℝ := (1 / 2, 1)
    let u2 : ℝ × ℝ := (1, 1)
    let v2 : ℝ × ℝ := (3, -1)
    hexagonNorm u = 1 ∧
    hexagonNorm v = 1 ∧
    (∀ t : ℝ, 1 ≤ hexagonNorm (u.1 + t * v.1, u.2 + t * v.2)) ∧
    (∀ t : ℝ, 1 ≤ hexagonNorm (v.1 + t * u.1, v.2 + t * u.2)) ∧
    hexagonNorm (2 * u.1 + v.1, 2 * u.2 + v.2) = 5 / 2 ∧
    hexagonNorm (u.1 + 2 * v.1, u.2 + 2 * v.2) = 2 ∧
    hexagonNorm (2 * u.1 + v.1, 2 * u.2 + v.2) ≠ hexagonNorm (u.1 + 2 * v.1, u.2 + 2 * v.2) ∧
    hexagonNorm (u2.1 + v2.1, u2.2 + v2.2) = 4 ∧
    hexagonNorm (u2.1 - v2.1, u2.2 - v2.2) = 4 ∧
    hexagonNorm (u2.1 + (1 / 2) * v2.1, u2.2 + (1 / 2) * v2.2) = 5 / 2 ∧
    hexagonNorm (u2.1 - (1 / 2) * v2.1, u2.2 - (1 / 2) * v2.2) = 2 ∧
    (∀ x : ℝ × ℝ, |x.1| ≤ hexagonNorm x ∧ |x.1 - x.2| ≤ hexagonNorm x) ∧
    u.1 + (u.1 - u.2) + v.1 - (v.1 - v.2) = 3 ∧
    ¬ InformationCausalityQuadratic u.1 (u.1 - u.2) v.1 (v.1 - v.2) := by
  refine ⟨by norm_num [hexagonNorm], by norm_num [hexagonNorm], ?_, ?_,
    by norm_num [hexagonNorm], by norm_num [hexagonNorm], by norm_num [hexagonNorm],
    by norm_num [hexagonNorm], by norm_num [hexagonNorm],
    by norm_num [hexagonNorm], by norm_num [hexagonNorm],
    ?_, by norm_num, by norm_num [InformationCausalityQuadratic]⟩
  · intro t
    dsimp [hexagonNorm]
    have h1 : |1 + t * (1 / 2)| ≤ max (max |1 + t * (1 / 2)| |0 + t * 1|) |1 + t * (1 / 2) - (0 + t * 1)| :=
      (le_max_left _ _).trans (le_max_left _ _)
    have h2 : |1 + t * (1 / 2) - (0 + t * 1)| ≤ max (max |1 + t * (1 / 2)| |0 + t * 1|) |1 + t * (1 / 2) - (0 + t * 1)| :=
      le_max_right _ _
    have h3 : (1 : ℝ) = (1 + t * (1 / 2)) / 2 + (1 + t * (1 / 2) - (0 + t * 1)) / 2 := by ring
    have h4 := abs_add_le ((1 + t * (1 / 2)) / 2) ((1 + t * (1 / 2) - (0 + t * 1)) / 2)
    rw [← h3, abs_one] at h4
    have h5 : |(1 + t * (1 / 2)) / 2| = |1 + t * (1 / 2)| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h6 : |(1 + t * (1 / 2) - (0 + t * 1)) / 2| = |1 + t * (1 / 2) - (0 + t * 1)| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · intro t
    dsimp [hexagonNorm]
    have h1 : |1 + t * 0| ≤ max (max |1 / 2 + t * 1| |1 + t * 0|) |1 / 2 + t * 1 - (1 + t * 0)| :=
      (le_max_right _ _).trans (le_max_left _ _)
    have h0 : |(1 : ℝ) + t * 0| = 1 := by
      rw [mul_zero, add_zero, abs_one]
    linarith
  · intro x
    dsimp [hexagonNorm]
    exact ⟨(le_max_left _ _).trans (le_max_left _ _), le_max_right _ _⟩

lemma hexagonNorm_nonneg (x : ℝ × ℝ) : 0 ≤ hexagonNorm x := by
  dsimp [hexagonNorm]
  exact le_trans (abs_nonneg x.1) ((le_max_left _ _).trans (le_max_left _ _))

lemma hexagonNorm_zero : hexagonNorm (0, 0) = 0 := by
  norm_num [hexagonNorm]

lemma hexagonNorm_eq_zero_iff (x : ℝ × ℝ) : hexagonNorm x = 0 ↔ x = (0, 0) := by
  constructor
  · intro h
    have h1 : |x.1| ≤ hexagonNorm x := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : |x.2| ≤ hexagonNorm x := (le_max_right _ _).trans (le_max_left _ _)
    rw [h] at h1 h2
    have hx1 : x.1 = 0 := abs_nonpos_iff.mp h1
    have hx2 : x.2 = 0 := abs_nonpos_iff.mp h2
    ext <;> assumption
  · rintro rfl
    exact hexagonNorm_zero

lemma hexagonNorm_neg (x : ℝ × ℝ) : hexagonNorm (-x.1, -x.2) = hexagonNorm x := by
  dsimp [hexagonNorm]
  have hsub : -x.1 - -x.2 = -(x.1 - x.2) := by ring
  rw [abs_neg, abs_neg, hsub, abs_neg]

lemma hexagonNorm_add_le (x y : ℝ × ℝ) :
    hexagonNorm (x.1 + y.1, x.2 + y.2) ≤ hexagonNorm x + hexagonNorm y := by
  dsimp [hexagonNorm]
  have hx1 : |x.1| ≤ max (max |x.1| |x.2|) |x.1 - x.2| := (le_max_left _ _).trans (le_max_left _ _)
  have hx2 : |x.2| ≤ max (max |x.1| |x.2|) |x.1 - x.2| := (le_max_right _ _).trans (le_max_left _ _)
  have hx3 : |x.1 - x.2| ≤ max (max |x.1| |x.2|) |x.1 - x.2| := le_max_right _ _
  have hy1 : |y.1| ≤ max (max |y.1| |y.2|) |y.1 - y.2| := (le_max_left _ _).trans (le_max_left _ _)
  have hy2 : |y.2| ≤ max (max |y.1| |y.2|) |y.1 - y.2| := (le_max_right _ _).trans (le_max_left _ _)
  have hy3 : |y.1 - y.2| ≤ max (max |y.1| |y.2|) |y.1 - y.2| := le_max_right _ _
  have h1 : |x.1 + y.1| ≤ |x.1| + |y.1| := abs_add_le x.1 y.1
  have h2 : |x.2 + y.2| ≤ |x.2| + |y.2| := abs_add_le x.2 y.2
  have h3 : |x.1 + y.1 - (x.2 + y.2)| ≤ |x.1 - x.2| + |y.1 - y.2| := by
    have heq : x.1 + y.1 - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2) := by ring
    rw [heq]
    exact abs_add_le (x.1 - x.2) (y.1 - y.2)
  refine max_le (max_le (by linarith) (by linarith)) (by linarith)

lemma hexagonNorm_smul (c : ℝ) (x : ℝ × ℝ) :
    hexagonNorm (c * x.1, c * x.2) = |c| * hexagonNorm x := by
  dsimp [hexagonNorm]
  have hsub : c * x.1 - c * x.2 = c * (x.1 - x.2) := by ring
  rw [abs_mul, abs_mul, hsub, abs_mul]
  have hc : 0 ≤ |c| := abs_nonneg c
  rw [← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]

/-- Six-fold linear isometry R(x, y) = (x - y, x) of the regular hexagon norm. -/
def hexagonRot (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 - x.2, x.1)

lemma hexagonNorm_rot (x : ℝ × ℝ) : hexagonNorm (hexagonRot x) = hexagonNorm x := by
  dsimp [hexagonNorm, hexagonRot]
  have hsub : x.1 - x.2 - x.1 = -x.2 := by ring
  rw [hsub, abs_neg]
  have a1 : |x.1| ≤ max (max |x.1| |x.2|) |x.1 - x.2| := (le_max_left _ _).trans (le_max_left _ _)
  have a2 : |x.2| ≤ max (max |x.1| |x.2|) |x.1 - x.2| := (le_max_right _ _).trans (le_max_left _ _)
  have a3 : |x.1 - x.2| ≤ max (max |x.1| |x.2|) |x.1 - x.2| := le_max_right _ _
  have b1 : |x.1 - x.2| ≤ max (max |x.1 - x.2| |x.1|) |x.2| := (le_max_left _ _).trans (le_max_left _ _)
  have b2 : |x.1| ≤ max (max |x.1 - x.2| |x.1|) |x.2| := (le_max_right _ _).trans (le_max_left _ _)
  have b3 : |x.2| ≤ max (max |x.1 - x.2| |x.1|) |x.2| := le_max_right _ _
  exact le_antisymm
    (max_le (max_le a3 a1) a2)
    (max_le (max_le b2 b3) b1)

/-- Norm properties and six-fold rotational isometry of the regular-hexagon gauge
    ‖(x, y)‖_H = max(|x|, |y|, |x - y|) on ℝ². -/
theorem hexagon_norm_laws :
    (∀ x : ℝ × ℝ, 0 ≤ hexagonNorm x) ∧
    (∀ x : ℝ × ℝ, hexagonNorm x = 0 ↔ x = (0, 0)) ∧
    (∀ c : ℝ, ∀ x : ℝ × ℝ, hexagonNorm (c * x.1, c * x.2) = |c| * hexagonNorm x) ∧
    (∀ x y : ℝ × ℝ, hexagonNorm (x.1 + y.1, x.2 + y.2) ≤ hexagonNorm x + hexagonNorm y) ∧
    (∀ x : ℝ × ℝ, hexagonNorm (hexagonRot x) = hexagonNorm x) :=
  ⟨hexagonNorm_nonneg, hexagonNorm_eq_zero_iff, hexagonNorm_smul, hexagonNorm_add_le, hexagonNorm_rot⟩

/-- Birkhoff-James orthogonality on ℝ² with respect to hexagonNorm. -/
def hexagonBJ (u v : ℝ × ℝ) : Prop :=
  ∀ t : ℝ, hexagonNorm u ≤ hexagonNorm (u.1 + t * v.1, u.2 + t * v.2)

lemma hexagonBJ_rot_iff (u v : ℝ × ℝ) :
    hexagonBJ (hexagonRot u) (hexagonRot v) ↔ hexagonBJ u v := by
  dsimp [hexagonBJ]
  constructor <;> intro h t
  · have ht := h t
    have hlin : ((hexagonRot u).1 + t * (hexagonRot v).1, (hexagonRot u).2 + t * (hexagonRot v).2) =
        hexagonRot (u.1 + t * v.1, u.2 + t * v.2) := by
      dsimp [hexagonRot]
      ext <;> ring
    rw [hlin, hexagonNorm_rot, hexagonNorm_rot] at ht
    exact ht
  · have ht := h t
    have hlin : ((hexagonRot u).1 + t * (hexagonRot v).1, (hexagonRot u).2 + t * (hexagonRot v).2) =
        hexagonRot (u.1 + t * v.1, u.2 + t * v.2) := by
      dsimp [hexagonRot]
      ext <;> ring
    rw [hlin, hexagonNorm_rot, hexagonNorm_rot]
    exact ht

lemma hexagonBJ_vertex {a : ℝ} (ha : 0 < a) (v : ℝ × ℝ) (huv : hexagonBJ (a, 0) v) :
    hexagonBJ v (a, 0) := by
  have hnorm_u : hexagonNorm (a, 0) = a := by
    dsimp [hexagonNorm]
    rw [sub_zero, abs_zero, abs_of_pos ha]
    exact le_antisymm
      (max_le (max_le (le_refl a) (le_of_lt ha)) (le_refl a))
      (le_trans (le_max_left a 0) (le_max_left _ _))
  set p : ℝ := v.1
  set q : ℝ := v.1 - v.2
  have hpq : p * q ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hsum_ne : p + q ≠ 0 := by
      rcases mul_pos_iff.mp hpos with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> linarith
    set t : ℝ := -a / (p + q)
    have hbj := huv t
    rw [hnorm_u, zero_add] at hbj
    have h1 : a + t * v.1 = a * q / (p + q) := by
      change a + (-a / (p + q)) * p = a * q / (p + q)
      rw [div_mul_eq_mul_div, add_div' _ _ _ hsum_ne]
      congr 1
      ring
    have h2 : t * v.2 = -a * (p - q) / (p + q) := by
      have hv2_eq : v.2 = p - q := by dsimp [p, q]; ring
      rw [hv2_eq]
      change (-a / (p + q)) * (p - q) = -a * (p - q) / (p + q)
      exact div_mul_eq_mul_div (-a) (p + q) (p - q)
    have h3 : a * q / (p + q) - -a * (p - q) / (p + q) = a * p / (p + q) := by
      rw [← sub_div]
      congr 1
      ring
    dsimp [hexagonNorm] at hbj
    rw [h1, h2, h3] at hbj
    rcases mul_pos_iff.mp hpos with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hsum_pos : 0 < p + q := by linarith
      have ha1 : |a * q / (p + q)| < a := by
        rw [abs_of_pos (div_pos (mul_pos ha hq) hsum_pos), div_lt_iff₀ hsum_pos]
        nlinarith
      have ha2 : |-a * (p - q) / (p + q)| < a := by
        rw [abs_div, abs_of_pos hsum_pos, div_lt_iff₀ hsum_pos]
        rcases le_total p q with hpq_le | hqp_le
        · have hneg : -a * (p - q) ≥ 0 := by nlinarith
          rw [abs_of_nonneg hneg]
          nlinarith
        · have hneg : -a * (p - q) ≤ 0 := by nlinarith
          rw [abs_of_nonpos hneg]
          nlinarith
      have ha3 : |a * p / (p + q)| < a := by
        rw [abs_of_pos (div_pos (mul_pos ha hp) hsum_pos), div_lt_iff₀ hsum_pos]
        nlinarith
      have hlt : max (max |a * q / (p + q)| |-a * (p - q) / (p + q)|) |a * p / (p + q)| < a :=
        max_lt (max_lt ha1 ha2) ha3
      linarith
    · have hsum_neg : p + q < 0 := by linarith
      have hsum_abs : |p + q| = -(p + q) := abs_of_neg hsum_neg
      have hsum_abs_pos : 0 < -(p + q) := by linarith
      have ha1 : |a * q / (p + q)| < a := by
        rw [abs_div, hsum_abs, div_lt_iff₀ hsum_abs_pos, abs_of_neg (mul_neg_of_pos_of_neg ha hq)]
        nlinarith
      have ha2 : |-a * (p - q) / (p + q)| < a := by
        rw [abs_div, hsum_abs, div_lt_iff₀ hsum_abs_pos]
        rcases le_total p q with hpq_le | hqp_le
        · have hneg : -a * (p - q) ≥ 0 := by nlinarith
          rw [abs_of_nonneg hneg]
          nlinarith
        · have hneg : -a * (p - q) ≤ 0 := by nlinarith
          rw [abs_of_nonpos hneg]
          nlinarith
      have ha3 : |a * p / (p + q)| < a := by
        rw [abs_div, hsum_abs, div_lt_iff₀ hsum_abs_pos, abs_of_neg (mul_neg_of_pos_of_neg ha hp)]
        nlinarith
      have hlt : max (max |a * q / (p + q)| |-a * (p - q) / (p + q)|) |a * p / (p + q)| < a :=
        max_lt (max_lt ha1 ha2) ha3
      linarith
  have hv_norm : hexagonNorm v ≤ |v.2| := by
    dsimp [hexagonNorm]
    have hv2_eq : v.2 = p - q := by dsimp [p, q]; ring
    rcases mul_nonpos_iff.mp hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hp_abs : |v.1| = p := abs_of_nonneg hp
      have hq_abs : |v.1 - v.2| = -q := abs_of_nonpos hq
      have hv2_abs : |v.2| = p - q := by rw [hv2_eq]; exact abs_of_nonneg (by linarith)
      refine max_le (max_le (by linarith) (le_refl _)) (by linarith)
    · have hp_abs : |v.1| = -p := abs_of_nonpos hp
      have hq_abs : |v.1 - v.2| = q := abs_of_nonneg hq
      have hv2_abs : |v.2| = q - p := by
        rw [hv2_eq, ← abs_neg]
        have hneg : -(p - q) = q - p := by ring
        rw [hneg]
        exact abs_of_nonneg (by linarith)
      refine max_le (max_le (by linarith) (le_refl _)) (by linarith)
  intro s
  have hle : |v.2| ≤ hexagonNorm (v.1 + s * a, v.2 + s * 0) := by
    dsimp [hexagonNorm]
    rw [mul_zero, add_zero]
    exact (le_max_right _ _).trans (le_max_left _ _)
  exact le_trans hv_norm hle

lemma hexagonBJ_edge {a b : ℝ} (hb : 0 < b) (hba : b < a) (v : ℝ × ℝ) (huv : hexagonBJ (a, b) v) :
    hexagonBJ v (a, b) := by
  have ha : 0 < a := lt_trans hb hba
  have hab : 0 < a - b := sub_pos.mpr hba
  have hnorm_u : hexagonNorm (a, b) = a := by
    dsimp [hexagonNorm]
    rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos hab]
    exact le_antisymm
      (max_le (max_le (le_refl a) (le_of_lt hba)) (by linarith))
      (le_trans (le_max_left a b) (le_max_left _ _))
  have hv1 : v.1 = 0 := by
    by_contra hv1_ne
    set δ : ℝ := min b (a - b)
    have hδ_pos : 0 < δ := lt_min hb hab
    have hδ_le_b : δ ≤ b := min_le_left _ _
    have hδ_le_ab : δ ≤ a - b := min_le_right _ _
    set M : ℝ := |v.1| + |v.2| + 1
    have hM_pos : 0 < M := by
      dsimp [M]
      linarith [abs_nonneg v.1, abs_nonneg v.2]
    rcases lt_or_gt_of_ne hv1_ne with hv1_neg | hv1_pos
    · set t : ℝ := δ / (2 * M)
      have ht_pos : 0 < t := div_pos hδ_pos (by linarith)
      have hbj := huv t
      rw [hnorm_u] at hbj
      dsimp [hexagonNorm] at hbj
      have hv1_abs : |v.1| = -v.1 := abs_of_neg hv1_neg
      have htv1_bound : t * (-v.1) < δ / 2 := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
        have hv1_lt_M : -v.1 < M := by dsimp [M]; linarith [abs_nonneg v.2]
        nlinarith
      have htv2_bound : |t * v.2| < δ / 2 := by
        rw [abs_mul, abs_of_pos ht_pos]
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
        have hv2_lt_M : |v.2| < M := by dsimp [M]; linarith [abs_nonneg v.1]
        nlinarith
      have htv12_bound : |t * (v.1 - v.2)| < δ / 2 := by
        rw [abs_mul, abs_of_pos ht_pos]
        have htri := abs_sub v.1 v.2
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
        have hv12_lt_M : |v.1 - v.2| < M := by dsimp [M]; linarith
        nlinarith
      have ha1 : |a + t * v.1| < a := by
        rw [abs_of_pos (by linarith)]
        nlinarith
      have ha2 : |b + t * v.2| < a := by
        have htri := abs_add_le b (t * v.2)
        rw [abs_of_pos hb] at htri
        linarith
      have ha3 : |a + t * v.1 - (b + t * v.2)| < a := by
        have heq : a + t * v.1 - (b + t * v.2) = (a - b) + t * (v.1 - v.2) := by ring
        rw [heq]
        have htri := abs_add_le (a - b) (t * (v.1 - v.2))
        rw [abs_of_pos hab] at htri
        linarith
      have hlt : max (max |a + t * v.1| |b + t * v.2|) |a + t * v.1 - (b + t * v.2)| < a :=
        max_lt (max_lt ha1 ha2) ha3
      linarith
    · set t : ℝ := -δ / (2 * M)
      have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      have hbj := huv t
      rw [hnorm_u] at hbj
      dsimp [hexagonNorm] at hbj
      have hv1_abs : |v.1| = v.1 := abs_of_pos hv1_pos
      have htv1_bound : (-t) * v.1 < δ / 2 := by
        have hnegt : -t = δ / (2 * M) := by dsimp [t]; ring
        rw [hnegt, div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
        have hv1_lt_M : v.1 < M := by dsimp [M]; linarith [abs_nonneg v.2]
        nlinarith
      have htv2_bound : |t * v.2| < δ / 2 := by
        have hnegt : |t| = δ / (2 * M) := by
          rw [abs_of_neg ht_neg]; dsimp [t]; ring
        rw [abs_mul, hnegt, div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
        have hv2_lt_M : |v.2| < M := by dsimp [M]; linarith [abs_nonneg v.1]
        nlinarith
      have htv12_bound : |t * (v.1 - v.2)| < δ / 2 := by
        have hnegt : |t| = δ / (2 * M) := by
          rw [abs_of_neg ht_neg]; dsimp [t]; ring
        rw [abs_mul, hnegt, div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
        have htri := abs_sub v.1 v.2
        have hv12_lt_M : |v.1 - v.2| < M := by dsimp [M]; linarith
        nlinarith
      have ha1 : |a + t * v.1| < a := by
        rw [abs_of_pos (by linarith)]
        nlinarith
      have ha2 : |b + t * v.2| < a := by
        have htri := abs_add_le b (t * v.2)
        rw [abs_of_pos hb] at htri
        linarith
      have ha3 : |a + t * v.1 - (b + t * v.2)| < a := by
        have heq : a + t * v.1 - (b + t * v.2) = (a - b) + t * (v.1 - v.2) := by ring
        rw [heq]
        have htri := abs_add_le (a - b) (t * (v.1 - v.2))
        rw [abs_of_pos hab] at htri
        linarith
      have hlt : max (max |a + t * v.1| |b + t * v.2|) |a + t * v.1 - (b + t * v.2)| < a :=
        max_lt (max_lt ha1 ha2) ha3
      linarith
  have hv_norm : hexagonNorm v = |v.2| := by
    dsimp [hexagonNorm]
    rw [hv1, abs_zero, zero_sub, abs_neg, max_eq_right (abs_nonneg v.2), max_self]
  intro s
  rw [hv_norm, hv1, zero_add]
  dsimp [hexagonNorm]
  have hm1 : |v.2 + s * b| ≤ max (max |s * a| |v.2 + s * b|) |s * a - (v.2 + s * b)| :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hm2 : |s * a - (v.2 + s * b)| ≤ max (max |s * a| |v.2 + s * b|) |s * a - (v.2 + s * b)| :=
    le_max_right _ _
  have hid : a * v.2 = (a - b) * (v.2 + s * b) + b * -(s * a - (v.2 + s * b)) := by ring
  have htri := abs_add_le ((a - b) * (v.2 + s * b)) (b * -(s * a - (v.2 + s * b)))
  rw [← hid, abs_mul, abs_of_pos ha, abs_mul, abs_of_pos hab, abs_mul, abs_of_pos hb, abs_neg] at htri
  have hcomb : (a - b) * |v.2 + s * b| + b * |s * a - (v.2 + s * b)| ≤
      a * max (max |s * a| |v.2 + s * b|) |s * a - (v.2 + s * b)| := by
    nlinarith
  exact le_of_mul_le_mul_left (le_trans htri hcomb) ha

lemma hexagonBJ_cone {u : ℝ × ℝ} (hb : 0 ≤ u.2) (hba : u.2 < u.1) (v : ℝ × ℝ) (huv : hexagonBJ u v) :
    hexagonBJ v u := by
  rcases eq_or_lt_of_le hb with hb0 | hb_pos
  · have hu_eq : u = (u.1, 0) := by ext <;> simp [hb0.symm]
    rw [hu_eq] at huv ⊢
    exact hexagonBJ_vertex (by linarith) v huv
  · exact hexagonBJ_edge hb_pos hba v huv

theorem hexagonBJ_symm (u v : ℝ × ℝ) (huv : hexagonBJ u v) : hexagonBJ v u := by
  by_cases hu : u = (0, 0)
  · intro t
    rw [hu]
    simp only [mul_zero, add_zero, le_refl]
  · have h6 : (0 ≤ u.2 ∧ u.2 < u.1) ∨
        (0 ≤ (hexagonRot u).2 ∧ (hexagonRot u).2 < (hexagonRot u).1) ∨
        (0 ≤ (hexagonRot (hexagonRot u)).2 ∧ (hexagonRot (hexagonRot u)).2 < (hexagonRot (hexagonRot u)).1) ∨
        (0 ≤ (hexagonRot (hexagonRot (hexagonRot u))).2 ∧
          (hexagonRot (hexagonRot (hexagonRot u))).2 < (hexagonRot (hexagonRot (hexagonRot u))).1) ∨
        (0 ≤ (hexagonRot (hexagonRot (hexagonRot (hexagonRot u)))).2 ∧
          (hexagonRot (hexagonRot (hexagonRot (hexagonRot u)))).2 <
            (hexagonRot (hexagonRot (hexagonRot (hexagonRot u)))).1) ∨
        (0 ≤ (hexagonRot (hexagonRot (hexagonRot (hexagonRot (hexagonRot u))))).2 ∧
          (hexagonRot (hexagonRot (hexagonRot (hexagonRot (hexagonRot u))))).2 <
            (hexagonRot (hexagonRot (hexagonRot (hexagonRot (hexagonRot u))))).1) := by
      dsimp [hexagonRot]
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨h1, h2, h3, h4, h5, h6⟩
      have hx0 : u.1 = 0 := by
        by_contra hx
        rcases lt_or_gt_of_ne hx with hxn | hxp
        · by_cases hy : u.2 ≤ 0
          · by_cases hxy : u.2 ≤ u.1
            · exact not_lt_of_ge (h3 (by linarith)) (by linarith)
            · exact not_lt_of_ge (h4 (by linarith)) (by linarith)
          · exact not_lt_of_ge (h5 (by linarith)) (by linarith)
        · by_cases hy : 0 ≤ u.2
          · by_cases hxy : u.2 < u.1
            · exact not_lt_of_ge (h1 hy) hxy
            · exact not_lt_of_ge (h6 (by linarith)) (by linarith)
          · exact not_lt_of_ge (h2 (by linarith)) (by linarith)
      have hy0 : u.2 = 0 := by
        by_contra hy
        rcases lt_or_gt_of_ne hy with hyn | hyp
        · exact not_lt_of_ge (h2 (by linarith)) (by linarith)
        · exact not_lt_of_ge (h5 (by linarith)) (by linarith)
      apply hu
      ext <;> assumption
    rcases h6 with ⟨hb, hba⟩ | ⟨hb, hba⟩ | ⟨hb, hba⟩ | ⟨hb, hba⟩ | ⟨hb, hba⟩ | ⟨hb, hba⟩
    · exact hexagonBJ_cone hb hba v huv
    · rw [← hexagonBJ_rot_iff] at huv ⊢
      exact hexagonBJ_cone hb hba _ huv
    · rw [← hexagonBJ_rot_iff, ← hexagonBJ_rot_iff] at huv ⊢
      exact hexagonBJ_cone hb hba _ huv
    · rw [← hexagonBJ_rot_iff, ← hexagonBJ_rot_iff, ← hexagonBJ_rot_iff] at huv ⊢
      exact hexagonBJ_cone hb hba _ huv
    · rw [← hexagonBJ_rot_iff, ← hexagonBJ_rot_iff, ← hexagonBJ_rot_iff, ← hexagonBJ_rot_iff] at huv ⊢
      exact hexagonBJ_cone hb hba _ huv
    · rw [← hexagonBJ_rot_iff, ← hexagonBJ_rot_iff, ← hexagonBJ_rot_iff, ← hexagonBJ_rot_iff,
        ← hexagonBJ_rot_iff] at huv ⊢
      exact hexagonBJ_cone hb hba _ huv

/-- Carrier for ℝ² equipped with the affine regular-hexagon Radon norm ‖(x, y)‖_H. -/
@[ext]
structure HexagonPlane where
  val : ℝ × ℝ

namespace HexagonPlane

def equivProd : HexagonPlane ≃ ℝ × ℝ where
  toFun := HexagonPlane.val
  invFun := HexagonPlane.mk
  left_inv _ := rfl
  right_inv _ := rfl

lemma val_injective : Function.Injective HexagonPlane.val :=
  equivProd.injective

instance : Zero HexagonPlane := ⟨⟨0⟩⟩
instance : Add HexagonPlane := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg HexagonPlane := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub HexagonPlane := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℕ HexagonPlane := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℤ HexagonPlane := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℝ HexagonPlane := ⟨fun c x => ⟨c • x.val⟩⟩

instance : AddCommGroup HexagonPlane :=
  val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ HexagonPlane :=
  val_injective.module ℝ
    { toFun := HexagonPlane.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl)

def addGroupNorm : AddGroupNorm HexagonPlane where
  toFun x := hexagonNorm x.val
  map_zero' := hexagonNorm_zero
  add_le' x y := hexagonNorm_add_le x.val y.val
  neg' x := hexagonNorm_neg x.val
  eq_zero_of_map_eq_zero' x hx := by
    ext1
    exact (hexagonNorm_eq_zero_iff x.val).mp hx

instance : NormedAddCommGroup HexagonPlane :=
  addGroupNorm.toNormedAddCommGroup

@[simp]
lemma norm_def (x : HexagonPlane) : ‖x‖ = hexagonNorm x.val := rfl

instance : NormedSpace ℝ HexagonPlane where
  norm_smul_le c x := by
    change hexagonNorm (c * x.val.1, c * x.val.2) ≤ ‖c‖ * hexagonNorm x.val
    rw [hexagonNorm_smul, Real.norm_eq_abs]

end HexagonPlane

/-- Global Birkhoff-James orthogonality symmetry on the regular-hexagon normed plane
    HexagonPlane alongside failure of Ficken's equal-norm exchange symmetry. -/
theorem hexagon_birkhoff_james_symmetry :
    BirkhoffJamesSymmetry HexagonPlane ∧ ¬ FickenSymmetry HexagonPlane := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    exact hexagonBJ_symm u.val v.val huv
  · intro hF
    let u : HexagonPlane := ⟨(1, 0)⟩
    let v : HexagonPlane := ⟨(1 / 2, 1)⟩
    have huv : ‖u‖ = ‖v‖ := by
      change hexagonNorm (1, 0) = hexagonNorm (1 / 2, 1)
      norm_num [hexagonNorm]
    have hex := hF u v huv 2 1
    change hexagonNorm (2 * 1 + 1 * (1 / 2), 2 * 0 + 1 * 1) =
        hexagonNorm (1 * 1 + 2 * (1 / 2), 1 * 0 + 2 * 1) at hex
    norm_num [hexagonNorm] at hex

/-- General 2-parameter family g_{α, β'}(a + b√2) = α(a² + 2b²) + 2β'ab of two-sector
    Hadamard-conserving readouts on Q(√2) coefficient pairs. -/
def qsqrt2GeneralReadout (α β' : ℝ) (c : ℝ × ℝ) : ℝ :=
  α * (c.1 ^ 2 + 2 * c.2 ^ 2) + 2 * β' * c.1 * c.2

/-- Every member of the 2-parameter family g_{α, β'}(a + b√2) = α(a² + 2b²) + 2β'ab
    satisfies the two-sector Hadamard conservation law, multiplicativity on 1 + √2 holds
    for α = 1 iff β'² = 2, monotonicity at the Pell pair (99, -70) (representing
    (√2 - 1)⁶ < 1) and at 29/12 > 1 + √2 squeezes β' into [140/99, 409/288], and the
    Galois-conjugate readout reverses the sector order on (√2 - 1, 1). -/
theorem qsqrt2_hadamard_quadratic_family_and_monotonicity_squeeze :
    (∀ α β' : ℝ, ∀ a b : ℝ × ℝ,
      qsqrt2GeneralReadout α β' (qsqrt2HadamardPlus a b) +
        qsqrt2GeneralReadout α β' (qsqrt2HadamardMinus a b) =
        qsqrt2GeneralReadout α β' a + qsqrt2GeneralReadout α β' b) ∧
    (∀ β' : ℝ,
      qsqrt2GeneralReadout 1 β' (3, 2) = (qsqrt2GeneralReadout 1 β' (1, 1)) ^ 2 ↔
        β' ^ 2 = 2) ∧
    (∀ β' : ℝ,
      (qsqrt2GeneralReadout 1 β' (99, -70) ≤ qsqrt2GeneralReadout 1 β' (1, 0) ∧
       qsqrt2GeneralReadout 1 β' (1, 1) ≤ qsqrt2GeneralReadout 1 β' (29 / 12, 0)) ↔
        140 / 99 ≤ β' ∧ β' ≤ 409 / 288) ∧
    (0 < qsqrt2Eval (-1, 1) ∧
     qsqrt2Eval (-1, 1) < qsqrt2Eval (1, 0) ∧
     qsqrt2ConjReadout (1, 0) < qsqrt2ConjReadout (-1, 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β' a b
    dsimp [qsqrt2GeneralReadout, qsqrt2HadamardPlus, qsqrt2HadamardMinus]
    ring
  · intro β'
    dsimp [qsqrt2GeneralReadout]
    constructor <;> intro h <;> nlinarith
  · intro β'
    dsimp [qsqrt2GeneralReadout]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  · dsimp [qsqrt2Eval, qsqrt2ConjReadout, qsqrt2ConjEval]
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hgt1 : 1 < Real.sqrt 2 := by
      nlinarith [hsqrt2, Real.sqrt_nonneg (2 : ℝ)]
    have hlt2 : Real.sqrt 2 < 2 := by
      nlinarith [hsqrt2, Real.sqrt_nonneg (2 : ℝ)]
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith [hsqrt2, hgt1]

/-- Combining multiplicativity on 1 + √2 with the positive Pell order comparison at
    (99, -70) selects β' = √2 and reduces g_{1, β'} to the Born readout (a + b√2)². -/
theorem qsqrt2_hadamard_family_positive_squeeze_selects_sqrt2 (β' : ℝ)
    (hmult : qsqrt2GeneralReadout 1 β' (3, 2) = (qsqrt2GeneralReadout 1 β' (1, 1)) ^ 2)
    (hord1 : qsqrt2GeneralReadout 1 β' (99, -70) ≤ qsqrt2GeneralReadout 1 β' (1, 0)) :
    β' = Real.sqrt 2 ∧ ∀ c : ℝ × ℝ, qsqrt2GeneralReadout 1 β' c = qsqrt2BornReadout c := by
  have hsq : β' ^ 2 = 2 := by
    dsimp [qsqrt2GeneralReadout] at hmult
    nlinarith
  have hge : 140 / 99 ≤ β' := by
    dsimp [qsqrt2GeneralReadout] at hord1
    linarith
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hβ_eq : β' = Real.sqrt 2 := by
    nlinarith
  refine ⟨hβ_eq, fun c => ?_⟩
  rw [hβ_eq]
  dsimp [qsqrt2GeneralReadout, qsqrt2BornReadout, qsqrt2Eval]
  linear_combination -c.2 ^ 2 * hsqrt2_sq

/-- Three-sector algebraic Born readout derivation: if g : ℝ → ℝ with g(0) = 0 has
    3-sector total g(p) + g(q) + g(r) invariant whenever p² + q² + r² = p'² + q'² + r'²,
    then defining A(a) = g((a + 1) / 2) - g((a - 1) / 2) yields g(x) = A(x²) for all x ∈ ℝ
    and Cauchy additivity A(a + b) = A(a) + A(b) for all a, b ∈ ℝ. -/
theorem three_sector_norm_conservation_implies_quadratic_additivity
    (g : ℝ → ℝ) (hg0 : g 0 = 0)
    (hcons : ∀ p q r p' q' r' : ℝ,
      p ^ 2 + q ^ 2 + r ^ 2 = p' ^ 2 + q' ^ 2 + r' ^ 2 →
      g p + g q + g r = g p' + g q' + g r') :
    let A : ℝ → ℝ := fun a => g ((a + 1) / 2) - g ((a - 1) / 2)
    (∀ x : ℝ, g x = A (x ^ 2)) ∧
    (∀ a b : ℝ, A (a + b) = A a + A b) := by
  intro A
  refine ⟨?_, ?_⟩
  · intro x
    have hid : ((x ^ 2 + 1) / 2) ^ 2 + 0 ^ 2 + 0 ^ 2 =
        x ^ 2 + ((x ^ 2 - 1) / 2) ^ 2 + 0 ^ 2 := by ring
    have hc := hcons ((x ^ 2 + 1) / 2) 0 0 x ((x ^ 2 - 1) / 2) 0 hid
    dsimp [A]
    linarith [hg0]
  · intro a b
    have hid : ((a + 1) / 2) ^ 2 + ((b + 1) / 2) ^ 2 + ((a + b - 1) / 2) ^ 2 =
        ((a - 1) / 2) ^ 2 + ((b - 1) / 2) ^ 2 + ((a + b + 1) / 2) ^ 2 := by ring
    have hc := hcons ((a + 1) / 2) ((b + 1) / 2) ((a + b - 1) / 2)
      ((a - 1) / 2) ((b - 1) / 2) ((a + b + 1) / 2) hid
    dsimp [A]
    linarith

/-- Three-sector Born readout corollary: under 3-sector norm conservation, g(0) = 0,
    normalization g(1) = 1, and nonnegativity g(x) ≥ 0, Cauchy additivity and monotonicity
    on ℝ force A(a) = a and therefore g(x) = x² for every x ∈ ℝ. -/
theorem three_sector_norm_conservation_nonneg_normalized_implies_born
    (g : ℝ → ℝ) (hg0 : g 0 = 0) (hg1 : g 1 = 1) (hnonneg : ∀ x : ℝ, 0 ≤ g x)
    (hcons : ∀ p q r p' q' r' : ℝ,
      p ^ 2 + q ^ 2 + r ^ 2 = p' ^ 2 + q' ^ 2 + r' ^ 2 →
      g p + g q + g r = g p' + g q' + g r') :
    ∀ x : ℝ, g x = x ^ 2 := by
  obtain ⟨hquad, hadd⟩ := three_sector_norm_conservation_implies_quadratic_additivity g hg0 hcons
  set A : ℝ → ℝ := fun a => g ((a + 1) / 2) - g ((a - 1) / 2)
  have hA0 : A 0 = 0 := by
    have h0 := hquad 0
    rw [hg0, sq, mul_zero] at h0
    exact h0.symm
  have hA1 : A 1 = 1 := by
    have h1 := hquad 1
    rw [hg1, one_pow] at h1
    exact h1.symm
  let f : ℝ →+ ℝ :=
    { toFun := A
      map_zero' := hA0
      map_add' := hadd }
  have hf_int : ∀ n : ℤ, A (n : ℝ) = (n : ℝ) := by
    intro n
    have hz : f (n • (1 : ℝ)) = n • f 1 := map_zsmul f n 1
    change A (n • (1 : ℝ)) = n • A 1 at hz
    rw [zsmul_one, hA1, zsmul_one] at hz
    exact hz
  have hf_rat : ∀ q : ℚ, A (q : ℝ) = (q : ℝ) := by
    intro q
    have hd_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hd_ne : (q.den : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hn : f (q.den • (q : ℝ)) = q.den • f (q : ℝ) := map_nsmul f q.den (q : ℝ)
    change A (q.den • (q : ℝ)) = q.den • A (q : ℝ) at hn
    rw [nsmul_eq_mul, nsmul_eq_mul] at hn
    have hq_mul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def, mul_div_cancel₀ _ hd_ne]
    rw [hq_mul, hf_int q.num, ← hq_mul] at hn
    exact mul_left_cancel₀ hd_ne hn.symm
  have hA_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ A t := by
    intro t ht
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
    rw [← hsq, ← hquad (Real.sqrt t)]
    exact hnonneg (Real.sqrt t)
  have hA_mono : ∀ a b : ℝ, a ≤ b → A a ≤ A b := by
    intro a b hab
    have hsub : 0 ≤ A (b - a) := hA_nonneg (b - a) (sub_nonneg.mpr hab)
    have hsum : A b = A a + A (b - a) := by
      have h := hadd a (b - a)
      rw [add_sub_cancel] at h
      exact h
    linarith
  have hA_id : ∀ a : ℝ, A a = a := by
    intro a
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hle := hA_mono (q : ℝ) a (le_of_lt hq2)
      rw [hf_rat q] at hle
      linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      have hle := hA_mono a (q : ℝ) (le_of_lt hq1)
      rw [hf_rat q] at hle
      linarith
  intro x
  rw [hquad x, hA_id (x ^ 2)]

/-- Converse 2-sector Hadamard conservation: if g : ℝ → ℝ with g(0) = 0 satisfies
    g((a + b) / √2) + g((a - b) / √2) = g(a) + g(b) for all a, b ∈ ℝ, then
    g(√2 x) = 2 g(x) for all x ∈ ℝ and g satisfies the quadratic parallelogram law
    g(a + b) + g(a - b) = 2 g(a) + 2 g(b) for all a, b ∈ ℝ. -/
theorem hadamard_conservation_implies_sqrt2_scaling_and_parallelogram
    (g : ℝ → ℝ) (hg0 : g 0 = 0)
    (hhad : ∀ a b : ℝ,
      g ((a + b) / Real.sqrt 2) + g ((a - b) / Real.sqrt 2) = g a + g b) :
    (∀ x : ℝ, g (Real.sqrt 2 * x) = 2 * g x) ∧
    (∀ a b : ℝ, g (a + b) + g (a - b) = 2 * g a + 2 * g b) := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hscale : ∀ x : ℝ, g (Real.sqrt 2 * x) = 2 * g x := by
    intro x
    have hplus : (x + x) / Real.sqrt 2 = Real.sqrt 2 * x := by
      rw [div_eq_iff hsqrt2_ne]
      linear_combination x * hsqrt2_sq.symm
    have hminus : (x - x) / Real.sqrt 2 = 0 := by ring
    have hx := hhad x x
    rw [hplus, hminus, hg0] at hx
    linarith
  refine ⟨hscale, ?_⟩
  intro a b
  have hplus2 : (Real.sqrt 2 * a + Real.sqrt 2 * b) / Real.sqrt 2 = a + b := by
    rw [div_eq_iff hsqrt2_ne]
    ring
  have hminus2 : (Real.sqrt 2 * a - Real.sqrt 2 * b) / Real.sqrt 2 = a - b := by
    rw [div_eq_iff hsqrt2_ne]
    ring
  have hab := hhad (Real.sqrt 2 * a) (Real.sqrt 2 * b)
  rw [hplus2, hminus2, hscale a, hscale b] at hab
  linarith

/-- Pell conjugate amplification on ℤ[√2]: if B : ℝ → ℝ satisfies
    B(a + b√2) = a B(1) + b B(√2), then B(a + b√2) - (a + b√2) B(1) = b (B(√2) - √2 B(1)).
    In particular, at the sixth Pell unit t₆ = 99 - 70√2 ∈ (0, 1/64), the defect equals
    -70 (B(√2) - √2 B(1)), and any uniform bound M on the defect across arbitrarily large |b|
    forces exact √2-homogeneity B(√2) = √2 B(1). -/
theorem pell_conjugate_amplification_and_sqrt2_homogeneity
    (B : ℝ → ℝ)
    (hlin : ∀ a b : ℝ, B (a + b * Real.sqrt 2) = a * B 1 + b * B (Real.sqrt 2)) :
    (∀ a b : ℝ,
      B (a + b * Real.sqrt 2) - (a + b * Real.sqrt 2) * B 1 =
        b * (B (Real.sqrt 2) - Real.sqrt 2 * B 1)) ∧
    (0 < 99 - 70 * Real.sqrt 2 ∧
     99 - 70 * Real.sqrt 2 < 1 / 64 ∧
     B (99 - 70 * Real.sqrt 2) - (99 - 70 * Real.sqrt 2) * B 1 =
       -70 * (B (Real.sqrt 2) - Real.sqrt 2 * B 1)) ∧
    (∀ M : ℝ, 0 ≤ M →
      (∀ K : ℝ, 0 < K →
        ∃ a b : ℝ, K < |b| ∧ |B (a + b * Real.sqrt 2) - (a + b * Real.sqrt 2) * B 1| ≤ M) →
      B (Real.sqrt 2) = Real.sqrt 2 * B 1) := by
  have hdefect : ∀ a b : ℝ,
      B (a + b * Real.sqrt 2) - (a + b * Real.sqrt 2) * B 1 =
        b * (B (Real.sqrt 2) - Real.sqrt 2 * B 1) := by
    intro a b
    rw [hlin a b]
    ring
  refine ⟨hdefect, ?_, ?_⟩
  · have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hpos : 0 < 99 - 70 * Real.sqrt 2 := by
      nlinarith [hsqrt2_sq, hsqrt2_nonneg]
    have hsmall : 99 - 70 * Real.sqrt 2 < 1 / 64 := by
      nlinarith [hsqrt2_sq, hsqrt2_nonneg]
    have ht6 : (99 : ℝ) - 70 * Real.sqrt 2 = 99 + (-70) * Real.sqrt 2 := by ring
    refine ⟨hpos, hsmall, ?_⟩
    rw [ht6, hdefect 99 (-70)]
  · intro M hM hbounded
    set δ : ℝ := B (Real.sqrt 2) - Real.sqrt 2 * B 1
    by_contra hne
    have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne
    have hδ_pos : 0 < |δ| := abs_pos.mpr hδ_ne
    have hK_pos : 0 < (M + 1) / |δ| := div_pos (by linarith) hδ_pos
    obtain ⟨a, b, hb_gt, hb_le⟩ := hbounded ((M + 1) / |δ|) hK_pos
    rw [hdefect a b, abs_mul] at hb_le
    have hmul_gt : M + 1 < |b| * |δ| := (div_lt_iff₀ hδ_pos).mp hb_gt
    linarith

/-- Rational Householder reflection R(x, y) = ((3/5)x + (4/5)y, (4/5)x - (3/5)y):
    an exact rational involution that conserves Euclidean squared norm x² + y²,
    exchanges the single-sector state (1, 0) with the two-sector Pythagorean state (3/5, 4/5),
    and alters the ℓ₁ norm from 1 to 7/5. -/
theorem householder_three_fifths_four_fifths_exchange :
    let R : ℝ × ℝ → ℝ × ℝ :=
      fun p => ((3 / 5) * p.1 + (4 / 5) * p.2, (4 / 5) * p.1 - (3 / 5) * p.2)
    (∀ p : ℝ × ℝ, R (R p) = p) ∧
    (∀ p : ℝ × ℝ, (R p).1 ^ 2 + (R p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2) ∧
    (R (1, 0) = (3 / 5, 4 / 5) ∧ R (3 / 5, 4 / 5) = (1, 0)) ∧
    (|(1 : ℝ)| + |(0 : ℝ)| = 1 ∧ |(3 / 5 : ℝ)| + |(4 / 5 : ℝ)| = 7 / 5) := by
  intro R
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    ext <;> dsimp [R] <;> ring
  · intro p
    dsimp [R]
    ring
  · constructor <;> ext <;> dsimp [R] <;> norm_num
  · constructor <;> norm_num

/-- Two-sector circle conservation multiplier chain: if g : ℝ → ℝ with g(0) = 0
    conserves g(x) + g(y) whenever x² + y² = u² + v², then the 2-sector sum-of-squares
    relations x² + x² = (√2 x)² + 0², (3x)² + 0² = x² + (2√2 x)², (5x)² + 0² = (3x)² + (4x)²,
    and (7x)² + (√2 x)² = x² + (5√2 x)² force g(kx) = k² g(x) for k ∈ {√2, 2, 3, 4, 5, 7}. -/
theorem two_sector_circle_conservation_pythagorean_multipliers
    (g : ℝ → ℝ) (hg0 : g 0 = 0)
    (hcirc : ∀ x y u v : ℝ, x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2 → g x + g y = g u + g v) :
    ∀ x : ℝ,
      g (Real.sqrt 2 * x) = 2 * g x ∧
      g (2 * x) = 4 * g x ∧
      g (3 * x) = 9 * g x ∧
      g (4 * x) = 16 * g x ∧
      g (5 * x) = 25 * g x ∧
      g (7 * x) = 49 * g x := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2 : ∀ y : ℝ, g (Real.sqrt 2 * y) = 2 * g y := by
    intro y
    have hid : (Real.sqrt 2 * y) ^ 2 + 0 ^ 2 = y ^ 2 + y ^ 2 := by
      linear_combination y ^ 2 * hsqrt2_sq
    have hc := hcirc (Real.sqrt 2 * y) 0 y y hid
    linarith [hg0]
  have h2 : ∀ y : ℝ, g (2 * y) = 4 * g y := by
    intro y
    have h2eq : 2 * y = Real.sqrt 2 * (Real.sqrt 2 * y) := by
      linear_combination -y * hsqrt2_sq
    rw [h2eq, hsqrt2 (Real.sqrt 2 * y), hsqrt2 y]
    ring
  have h3 : ∀ y : ℝ, g (3 * y) = 9 * g y := by
    intro y
    have hid3 : (3 * y) ^ 2 + 0 ^ 2 = y ^ 2 + (Real.sqrt 2 * (2 * y)) ^ 2 := by
      linear_combination -4 * y ^ 2 * hsqrt2_sq
    have hc3 := hcirc (3 * y) 0 y (Real.sqrt 2 * (2 * y)) hid3
    linarith [hg0, hsqrt2 (2 * y), h2 y]
  have h4 : ∀ y : ℝ, g (4 * y) = 16 * g y := by
    intro y
    have h4eq : 4 * y = 2 * (2 * y) := by ring
    rw [h4eq, h2 (2 * y), h2 y]
    ring
  have h5 : ∀ y : ℝ, g (5 * y) = 25 * g y := by
    intro y
    have hid5 : (5 * y) ^ 2 + 0 ^ 2 = (3 * y) ^ 2 + (4 * y) ^ 2 := by ring
    have hc5 := hcirc (5 * y) 0 (3 * y) (4 * y) hid5
    linarith [hg0, h3 y, h4 y]
  have h7 : ∀ y : ℝ, g (7 * y) = 49 * g y := by
    intro y
    have hid7 : (7 * y) ^ 2 + (Real.sqrt 2 * y) ^ 2 = y ^ 2 + (Real.sqrt 2 * (5 * y)) ^ 2 := by
      linear_combination -24 * y ^ 2 * hsqrt2_sq
    have hc7 := hcirc (7 * y) (Real.sqrt 2 * y) y (Real.sqrt 2 * (5 * y)) hid7
    linarith [hsqrt2 y, hsqrt2 (5 * y), h5 y]
  intro x
  exact ⟨hsqrt2 x, h2 x, h3 x, h4 x, h5 x, h7 x⟩

#print axioms unitEffect_iff_dual_bound
#print axioms correlator_bound
#print axioms dual_sum_difference_bound
#print axioms algebraic_bound
#print axioms chsh_sq_le_eight
#print axioms chsh_le_two_sqrt_two
#print axioms reconstructed_polarization
#print axioms inner_product_implies_parallelogram
#print axioms probability_nonnegative
#print axioms probability_normalized
#print axioms marginal_alice
#print axioms marginal_bob
#print axioms probability_recovers_correlator
#print axioms deterministic_local_bound
#print axioms positive_mixture_bound
#print axioms l1_effect_plus
#print axioms l1_effect_minus
#print axioms l1_pr_witness
#print axioms l1_fails_parallelogram
#print axioms linfty_effect_first
#print axioms linfty_effect_second
#print axioms linfty_pr_witness
#print axioms l2_effect
#print axioms l2_norm_sq
#print axioms l2_parallelogram
#print axioms l2_upper_bound
#print axioms l2_witness_effects
#print axioms l2_attainment
#print axioms bitSymmetry_of_normedSpace
#print axioms parallelogram_of_upperParallelogram
#print axioms reconstructed_polarization_of_upperParallelogram
#print axioms chsh_le_two_sqrt_two_of_upperParallelogram
#print axioms l2_upper_parallelogram
#print axioms l2_bit_symmetry
#print axioms l1_fails_upper_parallelogram
#print axioms l1_fails_ptolemy
#print axioms linfty_fails_ptolemy
#print axioms polar_so2_alignment
#print axioms so2_invariant_norm_sq_eq_euclidean
#print axioms upperParallelogram_of_so2TwoModeReversibility
#print axioms parallelogram_of_so2TwoModeReversibility
#print axioms chsh_le_two_sqrt_two_of_so2TwoModeReversibility
#print axioms l2_so2_norm_sq_invariant
#print axioms l2_so2TwoModeReversibility
#print axioms l1_fails_so2TwoModeReversibility
#print axioms l1_fails_birkhoff_james_symmetry
#print axioms holder_self_dual_iff_p_eq_two
#print axioms spinFactor_comm
#print axioms spinFactor_jordan_identity
#print axioms spinFactor_trace_parallelogram
#print axioms jordanHermitianDim_bipartite_defect
#print axioms localTomography_iff_d_eq_two
#print axioms chsh_sq_le_four_mul_sum_sq
#print axioms chsh_sq_le_eight_of_informationCausality
#print axioms local_box_informationCausality
#print axioms pr_box_violates_informationCausality
#print axioms chsh_le_two_sqrt_two_of_informationCausality
#print axioms rac_quadratic_bound_of_parallelogram
#print axioms informationCausality_of_parallelogram
#print axioms birkhoff_james_iff_inner_eq_zero_of_parallelogram
#print axioms birkhoff_james_symm_of_parallelogram
#print axioms l2_birkhoff_james_iff_inner_eq_zero
#print axioms l2_birkhoff_james_symmetry
#print axioms apollonius_iff_parallelogram
#print axioms l1_fails_apollonius
#print axioms l2_schoenberg_four_point_negative_type
#print axioms l1_fails_schoenberg_four_point_negative_type
#print axioms frechet_iff_parallelogram
#print axioms l1_fails_frechet
#print axioms ficken_symm_of_parallelogram
#print axioms l1_fails_ficken_symm
#print axioms isosceles_iff_pythagorean_of_parallelogram
#print axioms l1_isosceles_without_pythagorean
#print axioms euler_four_square_identity
#print axioms hopf_fibration_bloch_norm_identity
#print axioms schur_complement_gram_psd_iff_tsirelson
#print axioms positive_orthant_self_dual
#print axioms qsqrt2_galois_conjugate_hadamard_conservation
#print axioms qsqrt2_galois_conjugate_state_divergence
#print axioms quartic_rival_breaks_hadamard_conservation
#print axioms l2_cayley_menger_four_point_zero
#print axioms l1_fails_cayley_menger_four_point
#print axioms schur_hadamard_product_psd
#print axioms l1_cosine_gram_fails_psd
#print axioms landau_chsh_sq_commutator_identity
#print axioms selfAdjointReflection_norm_le
#print axioms landau_chsh_operator_norm_sq_le_eight
#print axioms ficken_symm_implies_birkhoff_james_symm
#print axioms ficken_symm_implies_homogeneous_isosceles
#print axioms hexagon_radon_reciprocity_without_ficken_reaches_three
#print axioms hexagon_norm_laws
#print axioms hexagon_birkhoff_james_symmetry
#print axioms qsqrt2_hadamard_quadratic_family_and_monotonicity_squeeze
#print axioms qsqrt2_hadamard_family_positive_squeeze_selects_sqrt2
#print axioms three_sector_norm_conservation_implies_quadratic_additivity
#print axioms three_sector_norm_conservation_nonneg_normalized_implies_born
#print axioms hadamard_conservation_implies_sqrt2_scaling_and_parallelogram
#print axioms pell_conjugate_amplification_and_sqrt2_homogeneity
#print axioms householder_three_fifths_four_fifths_exchange
#print axioms two_sector_circle_conservation_pythagorean_multipliers

end CHSHNormAdmission


## 5938a7b5790900f4282162386898efcaea62b5b3:dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md
SHA256 a4ea053839d7c323e34b5a97fe333ff437541ccdd1bcc013481679eb5c4176af

# [TFQ-2621] CHSH as a test of the admitted norm geometry

> **Stage**: `FINITE_QM_CORE` | **Status**: `PROVED_LEAN`  
> **DAG node**: `FQ-CHSH-NORM-ADMISSION-COMPARISON`  
> **Parent record**: `TFQ-0260` (comparison context, not a derivation prerequisite)

**AuthorityEffect:** None. This slice compares explicitly supplied mathematical models. It does not derive the geometric premises from primitive difference or close the Genesis-to-Hilbert gap.

## 1. The common task and its price

Let $V$ be a real normed vector space, let $y_0,y_1\in V$ satisfy $\|y_j\|\le1$, and let $f_0,f_1:V\to\mathbb R$ be linear effects satisfying $|f_i(v)|\le\|v\|$ for every $v$. Define

\[
 E_{ij}=f_i(y_j),\qquad
 S=E_{00}+E_{01}+E_{10}-E_{11}.
\]

This interface supplies the vector space, norm, effects, and response rule. It does not obtain them from an inscription. It also does not assume a common positive distribution of all four counterfactual outcomes. The intended examples are two-dimensional; the following upper bounds do not require finite dimension. The real scalar field and normed carrier are admissions. Even the two-dimensional real example has an infinite underlying set; finite dimension does not make this a finite-carrier reconstruction.

Linearity and the effect bounds give

\[
 |S|\le\|y_0+y_1\|+\|y_0-y_1\|\le4.
\]

This is a general upper bound. No claim that every normed space attains it is made. In the examples below the effects and vectors are explicitly exhibited.

For outcomes $a,b\in\{-1,1\}$, the shared readout is

\[
 p(a,b\mid i,j)=\frac{1+abE_{ij}}4.
\]

Since $|E_{ij}|\le1$, these tables are nonnegative and normalized, with both marginals $1/2$. They therefore provide a precise no-signalling comparison. Table validity does not construct sequential instruments or arbitrary composites.

## 2. Where the square root enters

Assume the parallelogram law for the norm. Then

\[
 \|y_0+y_1\|^2+\|y_0-y_1\|^2
 =2\|y_0\|^2+2\|y_1\|^2\le4.
\]

The scalar inequality $(r+s)^2\le2(r^2+s^2)$ therefore yields $S^2\le8$, hence $|S|\le2\sqrt2$. This exposes the quadratic geometric premise used at the bound.

The real polarization formula

\[
 \langle u,v\rangle=\frac{\|u+v\|^2-\|u-v\|^2}{4}
\]

reconstructs a compatible inner product from a norm satisfying the parallelogram law, through Mathlib's existing norm-to-inner-product construction. Conversely an inner-product norm satisfies that law. Replacing the word “inner product” by the parallelogram premise is thus an equivalent geometric formulation; it does not eliminate the admission. This equivalence concerns norms and inner products, not an assertion that a CHSH ceiling alone characterizes Hilbert spaces.

## 3. Exact controls in the same interface

| Geometry | Vectors $y_0,y_1$ | Effects $f_0,f_1$ | CHSH value |
|---|---|---|---|
| $\ell_1^2$ | $(1,0),(0,1)$ | $v_1+v_2,\ v_1-v_2$ | $4$ |
| $\ell_\infty^2$ | $(1,1),(1,-1)$ | $v_1,\ v_2$ | $4$ |
| $\ell_2^2$ | $(1,0),(0,1)$ | $(v_1+v_2)/\sqrt2,\ (v_1-v_2)/\sqrt2$ | $2\sqrt2$ |

The first two rows yield the same PR correlators $(1,1,1,-1)$. The Euclidean row yields $(1,1,1,-1)/\sqrt2$. The $\ell_1$ example violates the parallelogram identity, so the quadratic proof cannot be reused there.

A separate classical control assumes a single nonnegative mixture of deterministic four-sign assignments. Every assignment has CHSH value $\pm2$, and every such mixture obeys $|S|\le2$. This local bound is a positive-global-joint property, not a theorem that every model labelled $\ell_1$ has CHSH bound $2$.

Different positive Gram matrices on the same coordinate module do not by themselves defeat the quantum bound. They remain inner-product geometries when states and effects are transported consistently. An operational distinction requires specifying what is held fixed under that change.

## 4. Evidence and unfinished questions

The formal interface and inequalities live in `fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean`, namespace `CHSHNormAdmission`. Independent exact arithmetic controls live in the Rust crate `code/rust/src/chsh_norm_admission` (tests in `tests/replay.rs`). Fresh compilation, theorem/axiom results, hashes and negative controls are recorded in `../../../../evidence/chsh_norm_admission/verification.json`; the DAG-validation comparison is separate. The new Lean module compiled successfully without warnings. Its 100 theorem anchors report only `propext`, `Classical.choice` and `Quot.sound`; the general inequalities need no finite-dimension hypothesis. The replay driver is `evidence/chsh_norm_admission/verify.py`. `PROVED_LEAN` refers to its explicitly conditional statements and coordinate witnesses; the admitted premises remain visible.

The existing sector-form uniqueness theorem remains conditional on quadratic readout shape, sector additivity and transitive sector symmetry. The new comparison does not derive these premises, tensor composition or the Born readout from upstream assumptions. It also leaves `L1-R-INNER-PRODUCT-GAP` and `DS-QM073-BELL-THEOREM-OBSTRUCTED` open.

The incoming `RECORD_PARENT` route records the shared Bell comparison question. It is not an implication from a classical positive joint distribution to the PR or Euclidean examples. The remaining question is which additional, explicitly supplied upstream assumptions imply the geometric premises, and which alternatives remain when each assumption is removed.

## 5. Sources and credit

- The existing [Bell.Quantum.sum_difference_bound](C:/Users/a343o/source/repos/cognitive_warfare_and_institutional_and_actor_governance/papers/003_bell_positive_extensions_and_projection_residuals/lean4/Bell/Quantum.lean:37) uses the sum/difference argument and calls the parallelogram law. It is a read-only source for this slice, not a newly compiled dependency.
- Mathlib `Analysis.InnerProductSpace.OfNorm` supplies `InnerProductSpace.ofNorm`; the local reconstruction theorem applies this existing result and records the real polarization formula.
- Craig, Dowker, Henson, Major, Rideout and Sorkin, [A Bell Inequality Analog in Quantum Measure Theory](https://arxiv.org/abs/quant-ph/0605008), derive the corresponding bound through a Hilbert-space construction from a strongly positive quantal measure. Strong positivity is an alternative structural premise to audit; this slice does not formalize that paper or derive that premise.

## 5938a7b5790900f4282162386898efcaea62b5b3:dag/derivations/08_l1_to_l2/tfq_0306_born_uniqueness_stays_an_imported_boundary.md
SHA256 cb5372ff39859e84f4b44fabf257bcf7f7aa28e390c21347623a4b0e3116e220

# [TFQ-0306] Born uniqueness stays an imported boundary

> **Stage**: `L1_TO_L2` | **Status**: `GAP`  
> **UUID**: `fdc62c63-4fc3-575d-97a0-b3c5dc64ecf4`  
> **Parent Derivation**: [TFQ-0305](tfq_0305_sector_weights_do_not_force_the_quadratic_form.md)

---

## 1. Abstract & Formal Statement

Born uniqueness is an import. qm_020_born_normalization_and_conditional_hilbert_lift.md says the quadratic form is selected only after the listed representation assumptions, and that l1 additivity alone does not force it. qm_204_born_uniqueness_import_boundary.md repeats the boundary in its title and, in the status box, says the draft does not derive continuum quantum mechanics. The finite obligation is to price uniqueness separately from the redundant normalization identity.

### Governing Obligation
Import Born uniqueness and do not read it off redundant normalization.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Gleason: assumption`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> The file's own header says candidate only; the status PROVED_LEAN follows the ledger and the existence of named theorems, not a rebuild by me.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_to_l2_and_cross_fragment_route_composition`](../../code/lean4/)
- [`lean4/quantum_mechanics/FiniteQM.lean`](../../code/lean4/)
- [`lean4/quantum_mechanics/H013BornPairingBoundary.lean::born_nonuniqueness_open`](../../code/lean4/)
- [`lean4/quantum_mechanics/H013BornPairingBoundary.lean::pairing_exists`](../../code/lean4/)
- [`lean4/quantum_mechanics/H013BornPairingBoundary.lean::quartic_rival`](../../code/lean4/)
- [`lean4/quantum_mechanics/H013BornPairingBoundary.lean::uniqueness_not_discharged`](../../code/lean4/)
- [`lean4/quantum_mechanics/H017Finish.lean::two_label_host_not_gleason_dimension`](../../code/lean4/)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`external:sha256:c8f020f9abf33d6d86e8630fd8f9d3da0bb1db91835d6dfcbe56cfa4709cad7e`](../../code/rust/src/)
- [`external:sha256:d58eb2c1f4ae2ac65cc7145554cd2a5c955e096776c1f6d9daafb2065b14450e`](../../code/rust/src/)
- [`external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`](../../code/rust/src/)
- [`external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness`](../../code/rust/src/)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0307](../../../../09_finite_hilbert/tfq_0307_gleason_route_for_dimension_at_least_three.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001`, `F001.S000`, `F001.S000:001_from_primitive_difference_to_quantum_mechanics`
- **Primary Source Paths**:
  - `external:sha256:ddbf8bad986fa5587b534c0f96f2c4ff370f95cb696c6245df0526d4bad32351`
  - `external:sha256:3429888abb5e68b4f86f2bd9efe085b8dcdc981179166df315b7b6acf23de0b6`
  - `external:sha256:aa96a8bb76ae8bc4e83571f57783f369b645332421db0e1fdd8a7d9cf333aac9`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY` (`FINITE_QM_STRUCTURE` / `IMPORTED_ASSUMPTION`)
- **Mined Operad Family (`M2`)**: `OP-DS-BORN-LP-RIVAL-BOUNDARY`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [190, -380, 285]`, `chord_potential = 285`, `holonomy_gamma2 = 380`
- **Finite Shadow Exact Witness (`M4`)**: `born_l2_pairing_3_4: 3^2 + 4^2 == 25` ($\text{value} = 25$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `quartic_rival_minus_born_l2: (3^4 + 4^4) - (3^2 + 4^2) = 337 - 25 == 312 (valid L^4 measure pairing differs by 312)` ($\text{value} = 312$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `1` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.ds_and_fq_cptp_partial_transpose_born_lp_and_f64_diagnostic_firewall`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche11_admitted_primitives_definitions_and_imported_assumptions_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = 99a067b813765b36860b763b2b0dff609434c74d277c0bcdef05a2edc2ab18e8`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`GP-IMPORT-GLEASON`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `GP-IMPORT-GLEASON` (`L1_TO_L2` / `IMPORTED_ASSUMPTION`)
- **Mined Operad Family (`M2`)**: `OP-GP-GLEASON-FRAME-IMPORT`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [250, -500, 375]`, `chord_potential = 375`, `holonomy_gamma2 = 500`
- **Finite Shadow Exact Witness (`M4`)**: `sorkin_i3_quadratic_vanishing: I_3^(2)(1,1,1) = 3^2 - (2^2+2^2+2^2) + (1^2+1^2+1^2) == 0` ($\text{value} = 0$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `sorkin_i3_cubic_rival_nonzero: I_3^(3)(1,1,1) = 3^3 - 3*(2^3) + 3*(1^3) = 27 - 24 + 3 == 6` ($\text{value} = 6$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `2` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_gap_u1_inner_product_orthogonal_additivity_and_isometric_dynamics_countermodels`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = 340be3c3eed8b31920e6de8dde740d023fe82c7ea5d952f59c5c7bf02573d0d3`
