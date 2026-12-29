import U1QuadraticTowerAndCayleyStone
import Mathlib.NumberTheory.Real.Irrational

/-! Equal-weight special-unitary mixing on the existing Cayley/Born carrier.
Bloch coordinates use the ordered Pauli basis `(X, Y, Z)`. -/

namespace TFQM.GaussianRationalMixer

open U1Finite.QuadraticTowerAndCayleyStone
open Mat2Qi

/-- The usual two-parameter form of a special-unitary matrix. -/
def specialUnitary (a b : GaussRat) : Mat2Qi := ⟨a, -b.conj, b, a.conj⟩

/-- The spinor action on a comparison operator. -/
def rotate (U H : Mat2Qi) : Mat2Qi := mul (mul U H) U.dagger

theorem specialUnitary_det (a b : GaussRat) :
    (specialUnitary a b).det = GaussRat.ofRat (a.normSq + b.normSq) := by
  ext <;> simp [det, specialUnitary, GaussRat.normSq] <;> ring

theorem specialUnitary_dagger_mul (a b : GaussRat) (h : a.normSq + b.normSq = 1) :
    mul (specialUnitary a b).dagger (specialUnitary a b) = idMat := by
  ext <;> simp [mul, dagger, specialUnitary, idMat] <;>
    first | simpa [GaussRat.normSq, add_assoc, add_left_comm, add_comm] using h | ring

def mixer : Mat2Qi := specialUnitary ⟨1 / 2, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩

def add (A B : Mat2Qi) : Mat2Qi :=
  ⟨A.m11 + B.m11, A.m12 + B.m12, A.m21 + B.m21, A.m22 + B.m22⟩

theorem mixer_identities :
    mul mixer.dagger mixer = idMat ∧ mixer.det = 1 ∧
      add (mul mixer mixer) idMat = mixer ∧
      mul (mul mixer mixer) mixer = negIdMat ∧
      mul (mul (mul mixer mixer) mixer) (mul (mul mixer mixer) mixer) = idMat := by decide +kernel

theorem mixer_cycle :
    rotate mixer TracelessHerm2Qi.pauliZ.toMat = TracelessHerm2Qi.pauliX.toMat ∧
      rotate mixer TracelessHerm2Qi.pauliX.toMat = (⟨0, 0, -1⟩ : TracelessHerm2Qi).toMat ∧
      rotate mixer (⟨0, 0, -1⟩ : TracelessHerm2Qi).toMat = TracelessHerm2Qi.pauliZ.toMat := by
  decide +kernel

theorem mixer_pauli_relations :
    let Z := TracelessHerm2Qi.pauliZ.toMat
    let X := TracelessHerm2Qi.pauliX.toMat
    let Y' := (⟨0, 0, -1⟩ : TracelessHerm2Qi).toMat
    mul Z Z = idMat ∧ mul X X = idMat ∧ mul Y' Y' = idMat ∧
      add (mul Z X) (mul X Z) = smulRat 0 idMat ∧
      add (mul X Y') (mul Y' X) = smulRat 0 idMat ∧
      add (mul Y' Z) (mul Z Y') = smulRat 0 idMat := by decide +kernel

/-- First orbit vector in the equator, with upper entry `x - i y`. -/
def equator (a b : GaussRat) : TracelessHerm2Qi :=
  ⟨0, 2 * (a.re * b.re + a.im * b.im), 2 * (a.re * b.im - a.im * b.re)⟩

theorem rotate_Z (a b : GaussRat) (h : a.normSq = b.normSq) :
    rotate (specialUnitary a b) TracelessHerm2Qi.pauliZ.toMat = (equator a b).toMat := by
  simp only [GaussRat.normSq] at h
  ext <;> simp [rotate, mul, dagger, specialUnitary, equator, TracelessHerm2Qi.pauliZ,
    TracelessHerm2Qi.toMat, TracelessHerm2Qi.toHermitian, ofHermitian]
  case m11.re => linear_combination h
  case m22.re => linear_combination -h
  all_goals ring

/-- Coordinates of the second iterate. The coefficient of `Z × equator`
is negative with the usual orientation of `(X,Y,Z)`. -/
def secondOrbit (a b : GaussRat) : TracelessHerm2Qi :=
  let v := equator a b
  let k := -4 * a.re * a.im
  ⟨1 - 4 * a.re ^ 2, -k * v.y, k * v.x⟩

theorem rotate_equator (a b : GaussRat) (ha : a.normSq = 1 / 2) (hb : b.normSq = 1 / 2) :
    rotate (specialUnitary a b) (equator a b).toMat = (secondOrbit a b).toMat := by
  simp only [GaussRat.normSq] at ha hb
  ext <;> simp [rotate, mul, dagger, specialUnitary, equator, secondOrbit,
    TracelessHerm2Qi.toMat, TracelessHerm2Qi.toHermitian, ofHermitian]
  case m11.re => linear_combination 4 * (a.im ^ 2 - a.re ^ 2) * hb + 2 * ha
  case m12.re => linear_combination 2 * (a.re * b.re - a.im * b.im) * (ha - hb)
  case m12.im => linear_combination 2 * (a.im * b.re + a.re * b.im) * (hb - ha)
  case m21.re => linear_combination 2 * (a.re * b.re - a.im * b.im) * (ha - hb)
  case m21.im => linear_combination 2 * (a.im * b.re + a.re * b.im) * (ha - hb)
  case m22.re => linear_combination 4 * (a.re ^ 2 - a.im ^ 2) * hb - 2 * ha
  all_goals ring

/-- The signed determinant of the orbit in the ordered Pauli basis. -/
theorem orbit_volume (a b : GaussRat) (ha : a.normSq = 1 / 2) (hb : b.normSq = 1 / 2) :
    (equator a b).x * (secondOrbit a b).y - (equator a b).y * (secondOrbit a b).x =
      -4 * a.re * a.im := by
  simp only [GaussRat.normSq] at ha hb
  simp [secondOrbit, equator]
  linear_combination -16 * a.re * a.im * (a.re ^ 2 + a.im ^ 2) * hb -
    8 * a.re * a.im * ha

theorem orbit_volume_ne_zero (a b : GaussRat) (ha : a.normSq = 1 / 2) (hb : b.normSq = 1 / 2) :
    (equator a b).x * (secondOrbit a b).y - (equator a b).y * (secondOrbit a b).x ≠ 0 := by
  have h₂ : ¬ IsSquare (2 : ℚ) :=
    (irrational_sqrt_ratCast_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)).mp
      (by simpa using irrational_sqrt_two)
  have h (q : ℚ) (hq : q * q = 1 / 2) : False :=
    h₂ ⟨2 * q, by nlinarith⟩
  simp only [GaussRat.normSq] at ha
  have hre : a.re ≠ 0 := fun hz => h a.im (by simpa [hz] using ha)
  have him : a.im ≠ 0 := fun hz => h a.re (by simpa [hz] using ha)
  rw [orbit_volume a b ha hb]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hre) him

/-- The oriented third Pauli vector, obtained by crossing the first axis
with the equatorial comparison. -/
def orientedThird (a b : GaussRat) : TracelessHerm2Qi :=
  let v := equator a b
  ⟨0, -v.y, v.x⟩

theorem equator_norm (a b : GaussRat) (ha : a.normSq = 1 / 2) (hb : b.normSq = 1 / 2) :
    (equator a b).normSq = 1 := by
  simp only [GaussRat.normSq] at ha hb
  simp [equator, TracelessHerm2Qi.normSq]
  linear_combination 4 * (a.re ^ 2 + a.im ^ 2) * hb + 2 * ha

private def dot (v w : TracelessHerm2Qi) : ℚ := v.x * w.x + v.y * w.y + v.z * w.z

theorem pauli_anticommutator (v w : TracelessHerm2Qi) :
    add (mul v.toMat w.toMat) (mul w.toMat v.toMat) = smulRat (2 * dot v w) idMat := by
  ext <;> simp [add, mul, smulRat, dot, idMat, TracelessHerm2Qi.toMat,
    TracelessHerm2Qi.toHermitian, ofHermitian] <;> ring

theorem pauli_square (v : TracelessHerm2Qi) :
    mul v.toMat v.toMat = smulRat v.normSq idMat := by
  ext <;> simp [mul, smulRat, idMat, TracelessHerm2Qi.normSq, TracelessHerm2Qi.toMat,
    TracelessHerm2Qi.toHermitian, ofHermitian] <;> ring

theorem reconstructed_involutions (a b : GaussRat)
    (ha : a.normSq = 1 / 2) (hb : b.normSq = 1 / 2) :
    let X := (equator a b).toMat
    let Y := (orientedThird a b).toMat
    let Z := TracelessHerm2Qi.pauliZ.toMat
    mul X X = idMat ∧ mul Y Y = idMat ∧
      add (mul Z X) (mul X Z) = smulRat 0 idMat ∧
      add (mul X Y) (mul Y X) = smulRat 0 idMat ∧
      add (mul Y Z) (mul Z Y) = smulRat 0 idMat := by
  dsimp only
  have h₁ := equator_norm a b ha hb
  have h₂ : (orientedThird a b).normSq = 1 := by
    rw [← h₁]
    simp [orientedThird, equator, TracelessHerm2Qi.normSq]
    ring
  rw [pauli_square, pauli_square, h₁, h₂, pauli_anticommutator, pauli_anticommutator,
    pauli_anticommutator]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext <;> simp [smulRat, idMat, dot, orientedThird, equator, TracelessHerm2Qi.pauliZ] <;> ring

end TFQM.GaussianRationalMixer
