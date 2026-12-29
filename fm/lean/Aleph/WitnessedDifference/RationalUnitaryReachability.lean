import WitnessedDifference.CertifiedPreservers

/-!
# Root-free unitary reachability on the supplied rational Hermitian carrier

This constructs the rank-one isometry and its inverse over exact rationals.
The arithmetic two-squares criterion is a separate, explicit premise only in
the final corollary; it is not an axiom or a hypothesis of the geometric
construction. Zero Classical.choice.
-/

namespace WitnessedDifference.RationalUnitaryReachability

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.CertifiedPreservers

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

universe u

def ginverse (z : GaussianRat) : GaussianRat := ⟨z.re / gnorm z, -z.im / gnorm z⟩
def gdivide (z w : GaussianRat) : GaussianRat := gmul z (ginverse w)

theorem gdivide_self (z : GaussianRat) (hz : z ≠ gzero) : gdivide z z = gone := by
  have hn : gnorm z ≠ 0 := fun h => hz ((gnorm_eq_zero_iff z).mp h)
  have hc := Q.mul_inv_cancel (gnorm z) hn
  apply gaussian_ext <;> dsimp [gdivide, ginverse, gmul, gone, gnorm]
  · calc z.re * (z.re / (z.re * z.re + z.im * z.im)) - z.im * (-z.im / (z.re * z.re + z.im * z.im))
      _ = (z.re * z.re + z.im * z.im) * (z.re * z.re + z.im * z.im)⁻¹ := by
        simp only [Q.div_def]
        rat_ring
      _ = 1 := hc
  · simp only [Q.div_def]
    rat_ring

theorem gmul_comm (z w : GaussianRat) : gmul z w = gmul w z := by
  apply gaussian_ext <;> dsimp [gmul] <;> rat_ring

theorem ginverse_gmul (z : GaussianRat) (hz : z ≠ gzero) : gmul (ginverse z) z = gone := by
  rw [gmul_comm]
  exact gdivide_self z hz

theorem gdivide_mul_cancel (a β : GaussianRat) (hβ : β ≠ gzero) :
    gmul (gdivide a β) β = a := by
  unfold gdivide
  rw [gmul_assoc, ginverse_gmul β hβ, gmul_one]

theorem gconj_ginverse (β : GaussianRat) : gconj (ginverse β) = ginverse (gconj β) := by
  dsimp [ginverse]
  rw [gnorm_conj]
  apply gaussian_ext
  · rfl
  · dsimp [gconj]
    simp only [Q.div_def]
    rat_ring

theorem gconj_gdivide (a β : GaussianRat) :
    gconj (gdivide a β) = gdivide (gconj a) (gconj β) := by
  unfold gdivide
  rw [gconj_mul, gconj_ginverse]

theorem gconj_ne_zero {β : GaussianRat} (hβ : β ≠ gzero) : gconj β ≠ gzero := by
  intro hz
  apply hβ
  have h1 := congrArg gconj hz
  rw [gconj_involutive] at h1
  exact h1

theorem gdivide_add (a b β : GaussianRat) :
    gdivide (gadd a b) β = gadd (gdivide a β) (gdivide b β) := by
  unfold gdivide
  apply gaussian_ext <;> dsimp [gmul, gadd] <;> rat_ring

theorem gneg_add (a b : GaussianRat) :
    gneg (gadd a b) = gadd (gneg a) (gneg b) := by
  apply gaussian_ext <;> dsimp [gneg, gadd] <;> rat_ring

def rankOne {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β : GaussianRat) (x : QVec ι) : QVec ι :=
  vadd x (complexSmul C (gneg (gdivide (hermitian F w x) β)) w)

theorem rankOne_add {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β : GaussianRat) (x y : QVec ι) :
    rankOne F w β (vadd x y) = vadd (rankOne F w β x) (rankOne F w β y) := by
  unfold rankOne
  rw [hermitian_add_right, gdivide_add, gneg_add, complexSmul_add_scalar]
  funext j
  dsimp [vadd]
  rat_ring

theorem rankOne_smul {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β z : GaussianRat) (x : QVec ι) :
    rankOne F w β (complexSmul C z x) = complexSmul C z (rankOne F w β x) := by
  unfold rankOne
  rw [hermitian_smul_right, complexSmul_add_vector, ← complexSmul_mul]
  have hc : gneg (gdivide (gmul z (hermitian F w x)) β) =
      gmul z (gneg (gdivide (hermitian F w x) β)) := by
    apply gaussian_ext <;> dsimp [gneg, gdivide, gmul] <;> rat_ring
  rw [hc]

theorem rankOne_inner_cancel (zx β : GaussianRat) (hβ : β ≠ gzero) :
    gadd zx (gmul (gneg (gdivide zx β)) (gadd β (gconj β))) =
      gmul (gneg (gdivide zx β)) (gconj β) := by
  have h1 : gmul (gdivide zx β) β = zx := gdivide_mul_cancel zx β hβ
  generalize gdivide zx β = q at h1 ⊢
  calc gadd zx (gmul (gneg q) (gadd β (gconj β)))
    _ = gadd (gadd zx (gneg (gmul q β))) (gmul (gneg q) (gconj β)) := by
      apply gaussian_ext <;> dsimp [gadd, gmul, gneg] <;> rat_ring
    _ = gadd (gadd zx (gneg zx)) (gmul (gneg q) (gconj β)) := by rw [h1]
    _ = gmul (gneg q) (gconj β) := by
      apply gaussian_ext <;> dsimp [gadd, gneg] <;> rat_ring

theorem rankOne_conj_inner_cancel (zx β : GaussianRat) (hβ : β ≠ gzero) :
    gadd (gconj zx) (gmul (gconj (gneg (gdivide zx β))) (gadd β (gconj β))) =
      gmul (gconj (gneg (gdivide zx β))) β := by
  have hstep := rankOne_inner_cancel (gconj zx) (gconj β) (gconj_ne_zero hβ)
  have hcomm : gadd β (gconj β) = gadd (gconj β) (gconj (gconj β)) := by
    rw [gconj_involutive]
    apply gaussian_ext <;> dsimp [gadd] <;> rat_ring
  have hconj : gconj (gneg (gdivide zx β)) = gneg (gdivide (gconj zx) (gconj β)) := by
    rw [← gconj_gdivide]
    apply gaussian_ext <;> dsimp [gconj, gneg] <;> rat_ring
  rw [hcomm, hconj, hstep, gconj_involutive]

theorem rankOne_preserves {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β : GaussianRat)
    (hβ : β ≠ gzero) (hw : hermitian F w w = gadd β (gconj β)) (x y : QVec ι) :
    hermitian F (rankOne F w β x) (rankOne F w β y) = hermitian F x y := by
  simp only [rankOne, hermitian_add_left, hermitian_add_right,
    hermitian_smul_left, hermitian_smul_right]
  rw [hermitian_conjugate_symmetry F w x, hw]
  rw [rankOne_conj_inner_cancel (hermitian F w x) β hβ]
  have h1 : gmul (gdivide (hermitian F w y) β) β = hermitian F w y :=
    gdivide_mul_cancel (hermitian F w y) β hβ
  have hmul :
      gmul (gneg (gdivide (hermitian F w y) β))
           (gmul (gconj (gneg (gdivide (hermitian F w x) β))) β) =
        gneg (gmul (gconj (gneg (gdivide (hermitian F w x) β)))
                   (gmul (gdivide (hermitian F w y) β) β)) := by
    generalize gdivide (hermitian F w y) β = qy
    generalize gconj (gneg (gdivide (hermitian F w x) β)) = qx
    apply gaussian_ext <;> dsimp [gmul, gneg] <;> rat_ring
  rw [hmul, h1]
  generalize gmul (gconj (gneg (gdivide (hermitian F w x) β))) (hermitian F w y) = term
  apply gaussian_ext <;> dsimp [gadd, gneg] <;> rat_ring

theorem rankOne_inverse_scalar (zx β : GaussianRat) (hβ : β ≠ gzero) :
    gneg (gdivide (gadd zx (gmul (gneg (gdivide zx β)) (gadd β (gconj β)))) (gconj β)) =
      gdivide zx β := by
  rw [rankOne_inner_cancel zx β hβ]
  have hdiv :
      gdivide (gmul (gneg (gdivide zx β)) (gconj β)) (gconj β) = gneg (gdivide zx β) := by
    unfold gdivide
    rw [gmul_assoc (gneg (gmul zx (ginverse β)))]
    change gmul (gneg (gmul zx (ginverse β))) (gdivide (gconj β) (gconj β)) = _
    rw [gdivide_self (gconj β) (gconj_ne_zero hβ), gmul_one]
  rw [hdiv]
  apply gaussian_ext <;> dsimp [gneg] <;> rat_ring

theorem rankOne_inverse {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β : GaussianRat)
    (hβ : β ≠ gzero) (hw : hermitian F w w = gadd β (gconj β)) (x : QVec ι) :
    rankOne F w (gconj β) (rankOne F w β x) = x := by
  simp only [rankOne, hermitian_add_right, hermitian_smul_right, hw]
  rw [rankOne_inverse_scalar (hermitian F w x) β hβ]
  funext j
  dsimp [complexSmul, vadd, vsmul, gneg]
  rat_ring

structure Unitary {ι : Type u} (C : ComplexStructure ι) (F : CompatibleForm C) where
  toFun : QVec ι → QVec ι
  inverse : QVec ι → QVec ι
  additive : ∀ x y, toFun (vadd x y) = vadd (toFun x) (toFun y)
  homogeneous : ∀ z x, toFun (complexSmul C z x) = complexSmul C z (toFun x)
  preserves : ∀ x y, hermitian F (toFun x) (toFun y) = hermitian F x y
  left_inverse : ∀ x, inverse (toFun x) = x
  right_inverse : ∀ x, toFun (inverse x) = x

def rankOneUnitary {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β : GaussianRat)
    (hβ : β ≠ gzero) (hw : hermitian F w w = gadd β (gconj β)) : Unitary C F where
  toFun := rankOne F w β
  inverse := rankOne F w (gconj β)
  additive := rankOne_add F w β
  homogeneous := rankOne_smul F w β
  preserves := rankOne_preserves F w β hβ hw
  left_inverse := rankOne_inverse F w β hβ hw
  right_inverse := by
    have hbc : gconj β ≠ gzero := gconj_ne_zero hβ
    have hwc : hermitian F w w = gadd (gconj β) (gconj (gconj β)) := by
      rw [hw, gconj_involutive]
      apply gaussian_ext <;> dsimp [gadd, gconj] <;> rat_ring
    intro x
    have hi := rankOne_inverse F w (gconj β) hbc hwc x
    simpa only [gconj_involutive] using hi

theorem equal_norm_unitary {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (f v : QVec ι) (heq : F.form f f = F.form v v) :
    ∃ U : Unitary C F, U.toFun f = v := by
  let w := vadd f (vneg v)
  if hw0 : F.form w w = 0 then
    have hwz : w = vzero := hpos w hw0
    have hfv : f = v := by
      funext j
      have hj := congrFun hwz j
      dsimp [w, vadd, vneg, vzero] at hj
      exact Q.eq_of_sub_eq_zero (by rw [Q.sub_eq_add_neg]; exact hj)
    exact ⟨⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
            fun _ => rfl, fun _ => rfl⟩, hfv⟩
  else
    let β := hermitian F w f
    have hww : F.form w w = 2 * β.re := by
      have hsym := F.symmetric f v
      simp only [w, β, hermitian, F.add_left, form_add_right, form_neg_left, form_neg_right]
      rw [hsym, ← heq]
      rat_ring
    have hβ : β ≠ gzero := by
      intro hz
      have hre := congrArg GaussianRat.re hz
      dsimp [gzero] at hre
      rw [hre, Q.mul_zero] at hww
      exact hw0 hww
    have hw : hermitian F w w = gadd β (gconj β) := by
      rw [hermitian_self, hww]
      apply gaussian_ext <;> dsimp [gadd, gconj] <;> rat_ring
    refine ⟨rankOneUnitary F w β hβ hw, ?_⟩
    change rankOne F w β f = v
    unfold rankOne
    change vadd f (complexSmul C (gneg (gdivide β β)) w) = v
    rw [gdivide_self β hβ]
    funext j
    dsimp [complexSmul, gone, gneg, vadd, vsmul, w, vneg]
    rat_ring

def RayReachable {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (f g : QVec ι) : Prop :=
  ∃ U : Unitary C F, ∃ a : GaussianRat, a ≠ gzero ∧ U.toFun f = complexSmul C a g

theorem ray_reachable_iff_gaussian_norm {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (f g : QVec ι) (hf : f ≠ vzero) (hg : g ≠ vzero) :
    RayReachable F f g ↔ ∃ a : GaussianRat, gnorm a = F.form f f / F.form g g := by
  have hfp := form_positive F hpos f hf
  have hgp := form_positive F hpos g hg
  have hfpn : F.form f f ≠ 0 := Q.ne_of_gt hfp
  have hgn : F.form g g ≠ 0 := Q.ne_of_gt hgp
  constructor
  · rintro ⟨U, a, _, ha⟩
    have hu := congrArg GaussianRat.re (U.preserves f f)
    dsimp [hermitian] at hu
    rw [ha, form_smul_self] at hu
    refine ⟨a, ?_⟩
    exact (Q.eq_div_iff hgn).mpr hu
  · rintro ⟨a, ha⟩
    have hc := Q.div_mul_cancel (a := F.form f f) hgn
    have hn : a ≠ gzero := by
      intro hz
      rw [hz] at ha
      dsimp [gnorm, gzero] at ha
      have h0 : (0 : Rat) * 0 + 0 * 0 = 0 := by rat_ring
      rw [h0] at ha
      have hff0 : F.form f f = 0 := by
        rw [← hc, ← ha, Q.zero_mul]
      exact hfpn hff0
    have heq : F.form f f = F.form (complexSmul C a g) (complexSmul C a g) := by
      rw [form_smul_self, ha]
      exact hc.symm
    rcases equal_norm_unitary F hpos f (complexSmul C a g) heq with ⟨U, hU⟩
    exact ⟨U, a, hn, hU⟩

/-- Elementary primality, stated here without a Mathlib dependency. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- The displayed exponent is the exact, even multiplicity of `p` in `n`. -/
def EvenPrimeValuation (p n : Nat) : Prop :=
  ∃ k : Nat, p ^ (2 * k) ∣ n ∧ ¬ p ^ (2 * k + 1) ∣ n

/-- Reduced positive rationals have even numerator and denominator valuations
at every prime congruent to three modulo four. Negative valuations are retained
through the denominator, rather than silently discarded. -/
def RationalNormParity (r : Rat) : Prop :=
  ∃ rep : RawRat, Q.mk rep = r ∧
    ∀ p : Nat, IsPrime p → p % 4 = 3 →
      EvenPrimeValuation p rep.num.natAbs ∧ EvenPrimeValuation p rep.den.natAbs

theorem gaussian_norm_iff_two_rational_squares (r : Rat) :
    (∃ a : GaussianRat, gnorm a = r) ↔
      ∃ x y : Rat, x * x + y * y = r := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.re, a.im, ha⟩
  · rintro ⟨x, y, h⟩
    exact ⟨⟨x, y⟩, h⟩

/-- P03 with the imported arithmetic theorem stated at its actual prime scope. -/
theorem gaussian_norm_iff_prime_parity
    (twoSquares : ∀ r : Rat, 0 < r →
      ((∃ x y : Rat, x * x + y * y = r) ↔ RationalNormParity r))
    (r : Rat) (hr : 0 < r) :
    (∃ a : GaussianRat, gnorm a = r) ↔ RationalNormParity r := by
  rw [gaussian_norm_iff_two_rational_squares, twoSquares r hr]

/-- Only the explicitly stated number-theoretic theorem is imported as a premise. -/
theorem reachability_from_two_squares {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (twoSquares : ∀ r : Rat, 0 < r →
      ((∃ x y : Rat, x * x + y * y = r) ↔ RationalNormParity r))
    (f g : QVec ι) (hf : f ≠ vzero) (hg : g ≠ vzero) :
    RayReachable F f g ↔ RationalNormParity (F.form f f / F.form g g) := by
  rw [ray_reachable_iff_gaussian_norm F hpos f g hf hg]
  apply gaussian_norm_iff_prime_parity twoSquares
  have hfp := form_positive F hpos f hf
  have hgp := form_positive F hpos g hg
  have hp := Q.inv_pos.mpr hgp
  exact Q.mul_pos hfp hp

/-! ## Concrete Pythagorean rational unitary rotation `(5, 0) ↦ (3, 4)` -/

def vec5_0 : Plane
  | false => 5
  | true => 0

def vec3_4 : Plane
  | false => 3
  | true => 4

def pythagoreanPhase : GaussianRat := ⟨3 / 5, 4 / 5⟩

theorem pythagoreanPhase_unit_norm : gnorm pythagoreanPhase = 1 := by
  decide

theorem pythagoreanPhase_conj_mul : gmul (gconj pythagoreanPhase) pythagoreanPhase = gone := by
  apply gaussian_ext <;> decide

theorem pythagoreanPhase_mul_conj : gmul pythagoreanPhase (gconj pythagoreanPhase) = gone := by
  apply gaussian_ext <;> decide

def pythagoreanRotation : Unitary planeComplex planeCompatible where
  toFun := complexSmul planeComplex pythagoreanPhase
  inverse := complexSmul planeComplex (gconj pythagoreanPhase)
  additive := complexSmul_add_vector planeComplex pythagoreanPhase
  homogeneous := fun z x => by
    rw [← complexSmul_mul, gmul_comm, complexSmul_mul]
  preserves := fun x y => by
    rw [hermitian_smul_left, hermitian_smul_right, ← gmul_assoc, pythagoreanPhase_conj_mul, gone_mul]
  left_inverse := fun x => by
    rw [← complexSmul_mul, pythagoreanPhase_conj_mul, complexSmul_one]
  right_inverse := fun x => by
    rw [← complexSmul_mul, pythagoreanPhase_mul_conj, complexSmul_one]

/-- The Pythagorean rational rotation `U = (1/5) [[3, -4], [4, 3]]` and the
rank-one reflection unitary both map `(5, 0)` to `(3, 4)` on the rational plane. -/
theorem pythagorean_rotation_maps_5_0_to_3_4 :
    planeCompatible.form vec5_0 vec5_0 = 25 ∧
      planeCompatible.form vec3_4 vec3_4 = 25 ∧
      pythagoreanRotation.toFun vec5_0 = vec3_4 ∧
      rankOne planeCompatible (vadd vec5_0 (vneg vec3_4))
        (hermitian planeCompatible (vadd vec5_0 (vneg vec3_4)) vec5_0) vec5_0 = vec3_4 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · funext b
    cases b <;> decide
  · funext b
    cases b <;> decide

end WitnessedDifference.RationalUnitaryReachability
