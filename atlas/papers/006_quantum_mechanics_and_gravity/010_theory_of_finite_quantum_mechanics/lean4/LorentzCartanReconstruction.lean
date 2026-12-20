import GaussianRationalMixer

/-! The rational determinant form and the oriented spin–Hodge comparison.
Bivector coordinates are ordered as `(01,02,03,23,31,12)` in signature
`(+---)`. The Hodge action is defined by the induced metric and volume pairing. -/

namespace TFQM.LorentzCartanReconstruction

open U1Finite.ChebyshevCauchyBridge
open U1Finite.QuadraticTowerAndCayleyStone
open Mat2Qi
open TFQM.GaussianRationalMixer (rotate add)

/-- Time and spatial Pauli coordinates on Hermitian matrices. -/
def hermitian (t x y z : ℚ) : Mat2Qi := ofHermitian ⟨t + z, t - z, x, y⟩

theorem hermitian_determinant (t x y z : ℚ) :
    (hermitian t x y z).det = GaussRat.ofRat (t^2 - x^2 - y^2 - z^2) := by
  ext <;> simp [hermitian, ofHermitian, det] <;> ring

theorem det_mul (A B : Mat2Qi) : (mul A B).det = A.det * B.det := by
  ext <;> simp [mul, det] <;> ring

theorem det_dagger (A : Mat2Qi) : A.dagger.det = A.det.conj := by
  ext <;> simp [dagger, det] <;> ring

theorem determinant_congruence (A H : Mat2Qi) :
    (rotate A H).det = GaussRat.ofRat A.det.normSq * H.det := by
  rw [rotate, det_mul, det_mul, det_dagger]
  ext <;> simp [GaussRat.normSq] <;> ring

theorem determinant_preserved_iff (A : Mat2Qi) :
    (∀ H : Mat2Qi, (rotate A H).det = H.det) ↔ A.det.normSq = 1 := by
  constructor
  · intro h
    have h₁ := h idMat
    rw [determinant_congruence] at h₁
    simpa [idMat, det] using congrArg GaussRat.re h₁
  · intro h H
    rw [determinant_congruence, h]
    ext <;> simp

/-- A positive real rational in the Gaussian square class of one is already
a square over the rationals. -/
theorem positive_scalar_square_iff (d : ℚ) (hd : 0 < d) :
    (∃ z : GaussRat, z * z = GaussRat.ofRat d) ↔ ∃ q : ℚ, q * q = d := by
  constructor
  · rintro ⟨z, hz⟩
    have hre := congrArg GaussRat.re hz
    have him := congrArg GaussRat.im hz
    simp only [GaussRat.mul_re, GaussRat.ofRat_re] at hre
    simp only [GaussRat.mul_im, GaussRat.ofRat_im] at him
    have hprod : z.re * z.im = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with hr | hi
    · exfalso
      rw [hr, zero_mul, zero_sub] at hre
      nlinarith [sq_nonneg z.im]
    · exact ⟨z.re, by simpa [hi] using hre⟩
  · rintro ⟨q, hq⟩
    refine ⟨GaussRat.ofRat q, ?_⟩
    ext <;> simp [hq]

/-- Scalar rescaling changes an unnormalized Hermitian action by a Gaussian
norm, and changes the determinant of the spin matrix by a Gaussian square. -/
theorem rescale_spin_matrix (z : GaussRat) (A H : Mat2Qi) :
    let zA : Mat2Qi := ⟨z*A.m11, z*A.m12, z*A.m21, z*A.m22⟩
    rotate zA H = smulRat z.normSq (rotate A H) ∧ zA.det = z*z*A.det := by
  constructor
  · ext <;> simp [rotate, smulRat, GaussRat.normSq, mul, dagger] <;> ring
  · ext <;> simp [det] <;> ring

theorem dagger_mul (A B : Mat2Qi) : (mul A B).dagger = mul B.dagger A.dagger := by
  ext <;> simp [mul, dagger] <;> ring

/-- Pairing-preserving changes of presentation compose. -/
theorem compatible_comp (A B P Q R : Mat2Qi)
    (hA : mul (mul A.dagger Q) A = P)
    (hB : mul (mul B.dagger R) B = Q) :
    mul (mul (mul B A).dagger R) (mul B A) = P := by
  rw [dagger_mul, mul_assoc A.dagger, mul_assoc A.dagger,
    ← mul_assoc (mul B.dagger R), hB, ← mul_assoc, hA]

theorem central_sign_forgotten (H : Mat2Qi) :
    rotate negIdMat H = H := by
  ext <;> simp [rotate, negIdMat, dagger, mul]

/-- The two triples of coefficients in the stated oriented bivector basis. -/
structure Bivector where
  electric : TracelessHerm2Qi
  magnetic : TracelessHerm2Qi
  deriving DecidableEq

private def negate (u : TracelessHerm2Qi) : TracelessHerm2Qi := ⟨-u.z, -u.x, -u.y⟩
def hodge (u : Bivector) : Bivector := ⟨u.magnetic, negate u.electric⟩

private def dot (u v : TracelessHerm2Qi) : ℚ := u.x * v.x + u.y * v.y + u.z * v.z

/-- Coefficient of the orientation form in the wedge product. -/
def wedgePair (u v : Bivector) : ℚ := dot u.electric v.magnetic + dot u.magnetic v.electric

/-- Pairing induced by the diagonal metric of signature `(+---)`. -/
def metricPair (u v : Bivector) : ℚ := -dot u.electric v.electric + dot u.magnetic v.magnetic

theorem hodge_defining_identity (u v : Bivector) :
    wedgePair u (hodge v) = metricPair u v := by
  simp [wedgePair, hodge, metricPair, dot, negate]
  ring

theorem hodge_square (u : Bivector) :
    hodge (hodge u) = ⟨negate u.electric, negate u.magnetic⟩ := rfl

theorem middle_degree_iff {n k : ℕ} (hk : k ≤ n) : n - k = k ↔ n = 2 * k := by omega

def imaginarySmul (A : Mat2Qi) : Mat2Qi :=
  ⟨GaussRat.iUnit * A.m11, GaussRat.iUnit * A.m12,
    GaussRat.iUnit * A.m21, GaussRat.iUnit * A.m22⟩

/-- The chiral Pauli map sends each electric basis vector to a Pauli matrix
and its complementary magnetic vector to `i` times that matrix. -/
def spinBivector (u : Bivector) : Mat2Qi :=
  add u.electric.toMat (imaginarySmul u.magnetic.toMat)

theorem spinBivector_trace (u : Bivector) : (spinBivector u).tr = 0 := by
  ext <;> simp [spinBivector, tr, add, imaginarySmul, TracelessHerm2Qi.toMat,
    TracelessHerm2Qi.toHermitian, ofHermitian]

theorem spinBivector_hodge (u : Bivector) :
    spinBivector (hodge u) = smulRat (-1) (imaginarySmul (spinBivector u)) := by
  ext <;> simp [hodge, spinBivector, add, imaginarySmul, smulRat, negate,
    TracelessHerm2Qi.toMat, TracelessHerm2Qi.toHermitian, ofHermitian] <;> ring

/-- Invert the chiral Pauli map using the three independent entries of a
traceless operator. -/
def bivectorCoordinates (X : Mat2Qi) : Bivector :=
  ⟨⟨X.m11.re, (X.m12.re + X.m21.re) / 2, (X.m21.im - X.m12.im) / 2⟩,
   ⟨X.m11.im, (X.m12.im + X.m21.im) / 2, (X.m12.re - X.m21.re) / 2⟩⟩

theorem bivectorCoordinates_spinBivector (u : Bivector) :
    bivectorCoordinates (spinBivector u) = u := by
  rcases u with ⟨⟨ez, ex, ey⟩, ⟨mz, mx, my⟩⟩
  unfold bivectorCoordinates spinBivector
  congr 1 <;> ext <;> simp [add, imaginarySmul, TracelessHerm2Qi.toMat,
    TracelessHerm2Qi.toHermitian, ofHermitian] <;> ring

theorem spinBivector_bivectorCoordinates (X : Mat2Qi) (h : X.tr = 0) :
    spinBivector (bivectorCoordinates X) = X := by
  have hr := congrArg GaussRat.re h
  have hi := congrArg GaussRat.im h
  simp only [tr, GaussRat.add_re, GaussRat.add_im, GaussRat.zero_re, GaussRat.zero_im] at hr hi
  ext <;> simp [spinBivector, bivectorCoordinates, add, imaginarySmul,
    TracelessHerm2Qi.toMat, TracelessHerm2Qi.toHermitian, ofHermitian]
  all_goals linarith

def adjugate (A : Mat2Qi) : Mat2Qi := ⟨A.m22, -A.m12, -A.m21, A.m11⟩

theorem adjugate_mul (A B : Mat2Qi) : adjugate (mul A B) = mul (adjugate B) (adjugate A) := by
  ext <;> simp [adjugate, mul] <;> ring

private theorem mul_adjugate_of_det_one (A : Mat2Qi) (h : A.det = 1) :
    mul A (adjugate A) = idMat := by
  have h' : mul A (adjugate A) = ⟨A.det, 0, 0, A.det⟩ := by
    ext <;> simp [adjugate, mul, det] <;> ring
  simpa [h, idMat] using h'

private def halfDifference (A B : Mat2Qi) : Mat2Qi :=
  ⟨GaussRat.ofRat (1 / 2) * (A.m11 - B.m11), GaussRat.ofRat (1 / 2) * (A.m12 - B.m12),
   GaussRat.ofRat (1 / 2) * (A.m21 - B.m21), GaussRat.ofRat (1 / 2) * (A.m22 - B.m22)⟩

/-- Chiral spin image of a simple bivector. -/
def spinAlternating (X Y : Mat2Qi) : Mat2Qi :=
  halfDifference (mul Y (adjugate X)) (mul X (adjugate Y))

private theorem spin_product_equivariant (A X Y : Mat2Qi) (h : A.det = 1) :
    mul (rotate A X) (adjugate (rotate A Y)) = mul (mul A (mul X (adjugate Y))) (adjugate A) := by
  have hd : A.dagger.det = 1 := by rw [det_dagger, h]; rfl
  have cancel (Z : Mat2Qi) : mul A.dagger (mul (adjugate A.dagger) Z) = Z := by
    rw [← mul_assoc, mul_adjugate_of_det_one _ hd, mul_id_left]
  simp only [rotate, adjugate_mul, mul_assoc, cancel]

/-- The chiral map intertwines spinor congruence of tangent vectors with
adjoint transport of simple bivectors. -/
theorem spinAlternating_equivariant (A X Y : Mat2Qi) (h : A.det = 1) :
    spinAlternating (rotate A X) (rotate A Y) = mul (mul A (spinAlternating X Y)) (adjugate A) := by
  have distribute (P Q B C : Mat2Qi) :
      halfDifference (mul (mul P B) Q) (mul (mul P C) Q) =
        mul (mul P (halfDifference B C)) Q := by
    ext <;> simp [halfDifference, mul] <;> ring
  simp only [spinAlternating, spin_product_equivariant A _ _ h, distribute]

theorem spinAlternating_hermitian (t x y z u a b c : ℚ) :
    spinAlternating (hermitian t x y z) (hermitian u a b c) =
      spinBivector ⟨⟨t*c-u*z, t*a-u*x, t*b-u*y⟩, ⟨x*b-y*a, y*c-z*b, z*a-x*c⟩⟩ := by
  ext <;> simp [spinAlternating, hermitian, halfDifference, ofHermitian,
    adjugate, mul, spinBivector, add, imaginarySmul, TracelessHerm2Qi.toMat,
    TracelessHerm2Qi.toHermitian] <;> ring

end TFQM.LorentzCartanReconstruction
