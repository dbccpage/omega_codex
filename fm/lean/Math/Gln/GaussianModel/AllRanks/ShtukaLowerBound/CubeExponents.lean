import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Defs
import Gln.GaussianModel.AllRanks.ShtukaField.LatticeEquidistribution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
namespace Grand.Lower
open MeasureTheory Filter Topology 𝔸 Matrix Far
variable {n : ℕ} [HasField n] {ι : Type} {R : ℝ} {ψ : ι → Test (Fin n) ℝ}

variable (n) in
def widen (R : ℝ) : linearGL n := ⟨(shrink n R)⁻¹, inv_mem (by unfold shrink; split; exacts [one_mem _, scalar_mem_linearGL _])⟩

theorem val_widen : (widen n R).1 = (shrink n R)⁻¹ := rfl

theorem absDet_widen (p : 0 < R) : absDet (widen n R).1 = R ^ n := by rw [← density_shrink p]; simp [widen, density]

theorem inverseTransposeOverField_widen (p : 0 < R) : inverseTransposeOverField (widen n R).1 = (widen n R⁻¹).1 := by
  suffices dualGL (widen n R).1 = (widen n R⁻¹).1 by
    rw [inverseTransposeOverField_eq, this, mul_assoc, val_widen, (Commute.inv_left (shrink_comm _ _)).eq, ← mul_assoc, twist_mul_self, one_mul]
  refine Units.ext (show (widen n R).1⁻¹.1ᵀ = _ from ?_)
  simp only [widen, inv_inv, shrink, p.ne', inv_eq_zero, dite_false, ← map_inv]
  simp [GeneralLinearGroup.scalar]

def mass : Seminorm ℝ (Test (Fin n) ℝ) := .of (fun φ => ∫ x, |φ x|)
  (fun φ ψ => (integral_mono (φ + ψ).integrable.abs (φ.integrable.abs.add ψ.integrable.abs) fun _ => abs_add_le ..).trans_eq
    (integral_add φ.integrable.abs ψ.integrable.abs)) (by simp [integral_const_mul])

omit [HasField n] in
theorem mass_act (g : GL (Fin n) 𝔸) (φ : Test (Fin n) ℝ) : mass (g • φ) = absDet g * mass φ :=
  (integral_mulVec g⁻¹ fun x => |φ x|).trans (by rw [map_inv, inv_inv]; rfl)

def stretch (R : ℝ) (φ : Exponent n) : Exponent n := (R ^ n)⁻¹ • (widen n R).1 • φ


theorem mirror_stretch (p : 0 < R) (φ : Exponent n) : (stretch R φ).exponentFieldMirror = (widen n R⁻¹).1 • φ.exponentFieldMirror := by
  rw [stretch, map_smul, Exponent.fmirror_act, absDet_widen p, inverseTransposeOverField_widen p, inv_smul_smul₀ (by positivity)]

theorem mirror_mirror_stretch (p : 0 < R) (φ : Exponent n) : (stretch R φ).exponentFieldMirror.exponentFieldMirror = stretch R φ.exponentFieldMirror.exponentFieldMirror := by
  rw [mirror_stretch p, Exponent.fmirror_act, absDet_widen (inv_pos.2 p), inverseTransposeOverField_widen (inv_pos.2 p), inv_inv, inv_pow, stretch]

theorem mass_stretch (p : 0 < R) (φ : Exponent n) : mass (stretch R φ).val = mass φ.val := by
  rw [stretch, Exponent.val_smul, map_smul_eq_mul, Exponent.val_act, mass_act, absDet_widen p, Real.norm_of_nonneg (by positivity), inv_mul_cancel_left₀ (by positivity)]

theorem mass_mirror_stretch (p : 0 < R) (φ : Exponent n) : mass (stretch R φ).exponentFieldMirror.val = mass φ.exponentFieldMirror.val / R ^ n := by
  rw [mirror_stretch p, Exponent.val_act, mass_act, absDet_widen (inv_pos.2 p), inv_pow, inv_mul_eq_div]

structure IsSimplex (ψ : ι → Test (Fin n) ℝ) : Prop where
  nonneg (j x) : 0 ≤ ψ j x
  compact (j) : HasCompactSupport (ψ j)
  integral (j) : ∫ x, ψ j x = 1
  level (j) : (ψ j).level = 1
  indep {X : ℝ} (t : ι → Fin n → ℚ) : 0 < X → (∀ j, ψ j (address (shrink n X) (t j)) ≠ 0) → LinearIndependent (Fld n) fun j => (restrictionCoordinates n).symm (t j)

theorem IsSimplex.stretch (h : IsSimplex ψ) (p : 0 < R) : IsSimplex fun j => (R ^ n)⁻¹ • (widen n R).1 • ψ j where
  nonneg j x := mul_nonneg (by positivity) (h.nonneg ..)
  compact j := .intro ((h.compact j).isCompact.image (f := ((widen n R).1.1 *ᵥ ·)) (by fun_prop)) fun x m =>
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (f := ψ j) (x := (widen n R).1⁻¹.1 *ᵥ x) fun i => m ⟨_, i, by simp⟩)
  integral j := by
    simp only [Test.smul_apply, Test.act_apply, integral_smul, integral_mulVec, h.integral]; simp [absDet_widen p, p.ne']
  level j := Nat.dvd_one.1 ((Test.level_smul_dvd ..).trans (h.level j ▸ Test.level_act_dvd (by simp [widen, finiteGL_shrink]) _))
  indep t x z := h.indep t (mul_pos p x) fun j => by
    rw [shrink_mul p.ne' x.ne', address_mul, ← inv_inv (shrink n R)]; exact right_ne_zero_of_mul (z j)

theorem mirror_cube (φ : Test (Fin n) ℝ) : φ.realPartFourierTransform.realPartFourierTransform.realPartFourierTransform = φ.realPartFourierTransform := by ext; simp [Test.fmirror_fmirror, Test.realPartFourierTransform_neg]

variable (n) in
theorem exists_near_basis : ∃ ε > 0, ∀ (t : Fin (frank n) → Fin n → ℚ) (c : Fin (frank n) → ℝˣ),
    (∀ j, dist (c j • WithLp.toLp 2 fun i => (t j i : ℝ)) (EuclideanSpace.single (restrictionIndexEquiv n (j, 0)) 1) < ε) → LinearIndependent (Fld n) fun j => (restrictionCoordinates n).symm (t j) := by
  let f (v : Fin (frank n) → EuclideanSpace ℝ (Fin n)) (p : Fin (frank n) × Fin (fdeg n)) := multIn n ℝ (fieldBasis n p.2) *ᵥ (v p.1).ofLp
  let b (j) := EuclideanSpace.single (restrictionIndexEquiv n (j, 0)) (1 : ℝ)
  have base : LinearIndependent ℝ (f b) := by
    convert (Pi.basisFun ℝ (Fin n)).linearIndependent.comp _ (restrictionIndexEquiv n).injective
    ext p i; obtain ⟨q, rfl⟩ := (restrictionIndexEquiv n).surjective i
    simp [f, b, multIn_apply, mult_restrictionIndexEquiv, Pi.single_apply, Finsupp.single_apply, Prod.ext_iff, apply_ite (Rat.cast (K := ℝ)), ite_and, eq_comm]
  obtain ⟨ε, e, near⟩ := Metric.eventually_nhds_iff.1 ((show Continuous f by fun_prop).tendsto b |>.eventually base.eventually)
  refine ⟨ε, e, fun t c h => ?_⟩
  have : LinearIndependent ℚ fun p : Fin (frank n) × Fin (fdeg n) => fieldBasis n p.2 • (restrictionCoordinates n).symm (t p.1) := by
    refine .of_comp ((Algebra.linearMap ℚ ℝ).compLeft (Fin n) ∘ₗ (restrictionCoordinates n).toLinearMap) ?_
    convert ((near ((dist_pi_lt_iff e).2 h)).units_smul fun p => (c p.1)⁻¹).restrict_scalars' ℚ
    ext p i
    simp only [Pi.smul_apply', f, WithLp.ofLp_smul, mulVec_smul, inv_smul_smul]
    simp [← mult_mulVec, mulVec, dotProduct, multIn_apply]
  refine Fintype.linearIndependent_iff.2 fun g z j => (fieldBasis n).ext_elem fun a => ?_
  simpa using Fintype.linearIndependent_iff.1 this (fun p => (fieldBasis n).repr (g p.1) p.2)
    (by simpa only [Fintype.sum_prod_type, ← smul_assoc, ← Finset.sum_smul, Module.Basis.sum_repr] using z) (j, a)

variable (n) in
theorem exists_simplex {k} (rank : frank n = k) : ∃ ψ : Fin k → Test (Fin n) ℝ, IsSimplex ψ ∧ ∀ j, ψ j 0 = 0 ∧ (ψ j).realPartFourierTransform.realPartFourierTransform = ψ j := by
  classical
  subst rank
  let b (j) := EuclideanSpace.single (restrictionIndexEquiv n (j, 0)) (1 : ℝ)
  obtain ⟨ε, e, near⟩ := exists_near_basis n
  let f (j) : ContDiffBump (b j) := ⟨ε / 2, ε, half_pos e, half_lt_self e⟩
  let φ (j) := Test.cell (((f j).hasCompactSupport_normed (μ := volume)).toSchwartzMap (f j).contDiff_normed) 0 1
  have val (j x) : φ j x = if finite x ∈ lattice _ 1 then (f j).normed volume (real x) else 0 := by simp [φ, Test.cell_apply]
  have pos (j x) : 0 ≤ φ j x := by rw [val]; exact ite_nonneg ((f j).nonneg_normed _) le_rfl
  have supp {j x} (h : φ j x ≠ 0) : finite x ∈ lattice _ 1 ∧ dist (real x) (b j) < ε := by
    rw [val, ite_ne_right_iff] at h; exact h.imp_right ((f j).support_normed_eq.le ·)
  have compact (j) : HasCompactSupport (φ j) := .of_support_subset_isCompact
    (((isCompact_closedBall (b j) ε).prod (isCompact_lattice (ι := Fin n) (q := 1))).image (f := fun p => 𝔸.vec p.1 p.2) (by fun_prop))
    fun x h => ⟨(real x, finite x), ⟨(supp h).2.le, (supp h).1⟩, by simp⟩
  have sign {j x} (h : (φ j).realPartFourierTransform.realPartFourierTransform x ≠ 0) : ∃ u : ℝˣ, dist (u • real x) (b j) < ε := by
    by_cases z : φ j x = 0
    · exact ⟨-1, by simpa using (supp (x := -x) (by simpa [Test.fmirror_fmirror, z] using h)).2⟩
    · exact ⟨1, by simpa using (supp z).2⟩
  refine ⟨fun j => (φ j).realPartFourierTransform.realPartFourierTransform, ⟨fun j x => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun {X} t x h => ?_⟩, fun j => ⟨by_contra fun h => ?_, mirror_cube _⟩⟩
  · rw [Test.fmirror_fmirror]; linarith [pos j x, pos j (-x)]
  · rw [funext (Test.fmirror_fmirror (φ j))]; exact ((compact j).add ((compact j).comp_homeomorph (.neg _))).comp_left (g := (· / 2)) (zero_div _)
  · simp [φ, Test.integral_cell, (f j).integral_normed]
  · exact Nat.dvd_one.1 ((Test.level_realPartFourierTransform_dvd _).trans ((Test.level_realPartFourierTransform_dvd _).trans (by simp [φ])))
  · choose u h using fun j => sign (h j)
    refine near t (fun j => u j * (.mk0 X x.ne')⁻¹) fun j => lt_of_eq_of_lt ?_ (h j)
    rw [mul_smul]; congr 2; ext i; simp [address_shrink x.ne', Units.smul_def, inv_mul_eq_div]
  · obtain ⟨u, h⟩ := sign h
    refine (near (Function.update (fun j => Pi.single (restrictionIndexEquiv n (j, 0)) 1) j 0) 1 fun i => ?_).ne_zero j (by simp)
    by_cases z : i = j
    · refine lt_of_eq_of_lt ?_ h; subst z; congr 1; ext; simp
    · refine lt_of_eq_of_lt (dist_eq_zero.2 ?_) e; ext; simp [z, Pi.single_apply, apply_ite (Rat.cast (K := ℝ))]

end Grand.Lower
