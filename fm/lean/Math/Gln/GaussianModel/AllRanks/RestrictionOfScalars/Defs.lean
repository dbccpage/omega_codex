import Gln.GaussianModel.AllRanks.RestrictionOfScalars.SelfDualBasis
import Gln.GaussianModel.AllRanks.TestFunctions.Defs

noncomputable section
namespace Grand
open Module 𝔸 Matrix

variable (n : ℕ) [HasField n]

instance fdeg.instNeZero : NeZero (fdeg n) := ⟨(fieldDegree_pos n).ne'⟩

def fieldBasis : Basis (Fin (fdeg n)) ℚ (Fld n) := (Restrict.frame _).basis
def fieldLinearForm : Fld n →ₗ[ℚ] ℚ := (Restrict.frame _).form
def fieldBasisSign (a : Fin (fdeg n)) : ℤ := (Restrict.frame (Fld n)).sign a
@[irreducible] def restrictionIndexEquiv : Fin (frank n) × Fin (fdeg n) ≃ Fin n := finProdFinEquiv.trans (finCongr (fieldRank_mul_finrank n))
def restrictionCoordinateSign (i : Fin n) : ℤ := fieldBasisSign n ((restrictionIndexEquiv n).symm i).2
def restrictionBasis : Basis (Fin n) ℚ (Fin (frank n) → Fld n) := (Pi.basis fun _ => fieldBasis n).reindex ((Equiv.sigmaEquivProd _ _).trans (restrictionIndexEquiv n))
def restrictionCoordinates : (Fin (frank n) → Fld n) ≃ₗ[ℚ] Fin n → ℚ := (restrictionBasis n).equivFun

@[simp] theorem fieldBasis_zero : fieldBasis n 0 = 1 := (Restrict.frame _).basis_zero
@[simp] theorem fieldLinearForm_one : fieldLinearForm n 1 = 1 := (Restrict.frame _).form_one
theorem fieldLinearForm_basis (a b) : fieldLinearForm n (fieldBasis n a * fieldBasis n b) = if a = b then (fieldBasisSign n a : ℚ) else 0 := (Restrict.frame _).form_mul a b
theorem fieldBasisSign_eq (a) : fieldBasisSign n a = 1 ∨ fieldBasisSign n a = -1 := Int.isUnit_iff.1 (Units.isUnit _)
@[simp] theorem fieldBasisSign_zero : fieldBasisSign n 0 = 1 := by have := fieldLinearForm_basis n 0 0; simp at this; exact_mod_cast this.symm
theorem restrictionCoordinateSign_eq (i) : restrictionCoordinateSign n i = 1 ∨ restrictionCoordinateSign n i = -1 := fieldBasisSign_eq ..
@[simp] theorem restrictionCoordinateSign_restrictionIndexEquiv (p) : restrictionCoordinateSign n (restrictionIndexEquiv n p) = fieldBasisSign n p.2 := by simp [restrictionCoordinateSign]
@[simp] theorem fieldBasisSign_mul_self {R : Type*} [Ring R] (a) : (fieldBasisSign n a : R) * fieldBasisSign n a = 1 := by rcases fieldBasisSign_eq n a with h | h <;> simp [h]
@[simp] theorem restrictionCoordinateSign_mul_self {R : Type*} [Ring R] (i) : (restrictionCoordinateSign n i : R) * restrictionCoordinateSign n i = 1 := fieldBasisSign_mul_self ..
@[simp] theorem abs_restrictionCoordinateSign (i) : |(restrictionCoordinateSign n i : ℝ)| = 1 := by rcases restrictionCoordinateSign_eq n i with h | h <;> simp [h]

theorem fieldLinearForm_mul_basis (x a) : fieldLinearForm n (x * fieldBasis n a) = fieldBasisSign n a * (fieldBasis n).repr x a := by
  conv_lhs => rw [← (fieldBasis n).sum_repr x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, fieldLinearForm_basis]
  simp [mul_comm]
theorem fieldLinearForm_eq (x) : fieldLinearForm n x = (fieldBasis n).repr x 0 := by simpa using fieldLinearForm_mul_basis n x 0
theorem fieldLinearForm_mul (x y) : fieldLinearForm n (x * y) = ∑ a, (fieldBasis n).repr x a * (fieldBasisSign n a * (fieldBasis n).repr y a) := by
  conv_lhs => rw [mul_comm, ← (fieldBasis n).sum_repr x]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, fieldLinearForm_mul_basis, smul_eq_mul]

theorem restrictionCoordinates_apply (x i) : restrictionCoordinates n x i = (fieldBasis n).repr (x ((restrictionIndexEquiv n).symm i).1) ((restrictionIndexEquiv n).symm i).2 := by simp [restrictionCoordinates, restrictionBasis]
@[simp] theorem restrictionCoordinates_restrictionIndexEquiv (x p) : restrictionCoordinates n x (restrictionIndexEquiv n p) = (fieldBasis n).repr (x p.1) p.2 := by simp [restrictionCoordinates_apply]
theorem restrictionCoordinates_symm_apply (t i) : (restrictionCoordinates n).symm t i = ∑ a, t (restrictionIndexEquiv n (i, a)) • fieldBasis n a := by
  obtain ⟨x, rfl⟩ := (restrictionCoordinates n).surjective t
  simp
@[simp] theorem restrictionBasis_restrictionIndexEquiv (p) : restrictionBasis n (restrictionIndexEquiv n p) = Pi.single p.1 (fieldBasis n p.2) := by simp [restrictionBasis]
theorem restrictionBasis_repr (x i) : (restrictionBasis n).repr x i = restrictionCoordinates n x i := rfl
@[simp] theorem restrictionCoordinates_restrictionBasis (i) : restrictionCoordinates n (restrictionBasis n i) = Pi.single i 1 := by ext j; simp [← restrictionBasis_repr, Finsupp.single_eq_pi_single]
theorem restrictionCoordinates_symm_single (i) : (restrictionCoordinates n).symm (Pi.single i 1) = restrictionBasis n i := by simp [LinearEquiv.symm_apply_eq]
theorem restrictionCoordinates_single (i) : restrictionCoordinates n (Pi.single i 1) = Pi.single (restrictionIndexEquiv n (i, 0)) 1 := by rw [← restrictionCoordinates_restrictionBasis, restrictionBasis_restrictionIndexEquiv, fieldBasis_zero]
theorem sum_restrictionIndexEquiv {M : Type*} [AddCommMonoid M] (f : Fin n → M) : ∑ i, f i = ∑ i, ∑ a, f (restrictionIndexEquiv n (i, a)) := by
  rw [← (restrictionIndexEquiv n).sum_comp, Fintype.sum_prod_type]

def mult : Fld n →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ :=
  (LinearMap.toMatrixAlgEquiv (restrictionBasis n)).toAlgHom.comp (Algebra.lsmul ℚ ℚ (Fin (frank n) → Fld n))

theorem mult_restrictionCoordinates (c x) : mult n c *ᵥ restrictionCoordinates n x = restrictionCoordinates n (c • x) := LinearMap.toMatrix_mulVec_repr (restrictionBasis n) (restrictionBasis n) _ x
theorem mult_mulVec (c t) : mult n c *ᵥ t = restrictionCoordinates n (c • (restrictionCoordinates n).symm t) := by rw [← mult_restrictionCoordinates, LinearEquiv.apply_symm_apply]
@[simp] theorem restrictionCoordinates_symm_mult (c t) : (restrictionCoordinates n).symm (mult n c *ᵥ t) = c • (restrictionCoordinates n).symm t := by rw [mult_mulVec, LinearEquiv.symm_apply_apply]
theorem mult_restrictionIndexEquiv (c p q) : mult n c (restrictionIndexEquiv n p) (restrictionIndexEquiv n q) = if p.1 = q.1 then (fieldBasis n).repr (c * fieldBasis n q.2) p.2 else 0 := by
  have := congrFun (mult_restrictionCoordinates n c (restrictionBasis n (restrictionIndexEquiv n q))) (restrictionIndexEquiv n p)
  rw [restrictionCoordinates_restrictionBasis] at this
  split_ifs with h <;> simpa [h] using this

attribute [irreducible] fieldBasis fieldLinearForm fieldBasisSign restrictionCoordinateSign restrictionBasis restrictionCoordinates mult

theorem mult_injective : Function.Injective (mult n) := have := HasField.neZero n; (mult n).toRingHom.injective

section
variable (R : Type*) [CommRing R] {S : Type*} [CommRing S]

def twistIn : GL (Fin n) R := ⟨diagonal fun i => restrictionCoordinateSign n i, diagonal fun i => restrictionCoordinateSign n i, by simp, by simp⟩
theorem val_twistIn : (twistIn n R).1 = diagonal fun i => (restrictionCoordinateSign n i : R) := rfl
@[simp] theorem twistIn_inv : (twistIn n R)⁻¹ = twistIn n R := rfl
@[simp] theorem twistIn_mul_self : twistIn n R * twistIn n R = 1 := inv_mul_cancel (twistIn n R)
@[simp] theorem val_twistIn_mul_self : (twistIn n R).1 * (twistIn n R).1 = 1 := (twistIn n R).inv_mul
@[simp] theorem transpose_twistIn : (twistIn n R).1ᵀ = (twistIn n R).1 := diagonal_transpose _
variable {R} in
theorem twistIn_mulVec (x : Fin n → R) : (twistIn n R).1 *ᵥ x = fun i => restrictionCoordinateSign n i * x i := funext (mulVec_diagonal _ _)
variable {R} in
@[simp] theorem map_twistIn (f : R →+* S) : GeneralLinearGroup.map f (twistIn n R) = twistIn n S :=
  Units.ext <| (diagonal_map (map_zero f)).trans (by simp [val_twistIn])

attribute [irreducible] twistIn

theorem fieldLinearForm_dot (x y) : fieldLinearForm n (x ⬝ᵥ y) = restrictionCoordinates n x ⬝ᵥ (twistIn n ℚ).1 *ᵥ restrictionCoordinates n y := by
  rw [twistIn_mulVec, dotProduct, dotProduct, sum_restrictionIndexEquiv n]
  simp [fieldLinearForm_mul]

theorem transpose_mult (c) : (mult n c)ᵀ = (twistIn n ℚ).1 * mult n c * (twistIn n ℚ).1 := by
  ext i j
  obtain ⟨p, rfl⟩ := (restrictionIndexEquiv n).surjective i
  obtain ⟨q, rfl⟩ := (restrictionIndexEquiv n).surjective j
  have e : fieldBasisSign n q.2 * (fieldBasis n).repr (c * fieldBasis n p.2) q.2 = fieldBasisSign n p.2 * (fieldBasis n).repr (c * fieldBasis n q.2) p.2 := by
    rw [← fieldLinearForm_mul_basis, ← fieldLinearForm_mul_basis, mul_right_comm]
  rw [val_twistIn, mul_diagonal, diagonal_mul, transpose_apply, mult_restrictionIndexEquiv, mult_restrictionIndexEquiv, restrictionCoordinateSign_restrictionIndexEquiv, restrictionCoordinateSign_restrictionIndexEquiv]
  by_cases h : p.1 = q.1
  · rw [if_pos h, if_pos h.symm, ← e, mul_right_comm, fieldBasisSign_mul_self, one_mul]
  · simp [h, Ne.symm h]

variable [Algebra ℚ R] [Algebra ℚ S]

def multIn : Fld n →ₐ[ℚ] Matrix (Fin n) (Fin n) R := (Algebra.ofId ℚ R).mapMatrix.comp (mult n)
theorem multIn_eq (c) : multIn n R c = (mult n c).map (algebraMap ℚ R) := rfl
theorem multIn_apply (c i j) : multIn n R c i j = algebraMap ℚ R (mult n c i j) := rfl
@[simp] theorem multIn_rat : multIn n ℚ = mult n := rfl

attribute [irreducible] multIn

variable {R} in
theorem map_multIn (f : R →+* S) (c) : (multIn n R c).map f = multIn n S c := by
  ext i j; simp only [map_apply, multIn_apply, RingHom.map_rat_algebraMap]

theorem transpose_multIn (c) : (multIn n R c)ᵀ = (twistIn n R).1 * multIn n R c * (twistIn n R).1 := by
  rw [multIn_eq, ← transpose_map, transpose_mult, Matrix.map_mul, Matrix.map_mul, ← map_twistIn n (algebraMap ℚ R)]; rfl

def linearIn : Subgroup (GL (Fin n) R) where
  carrier := {g | ∀ c, Commute g.1 (multIn n R c)}
  one_mem' _ := .one_left _
  mul_mem' a b c := (a c).mul_left (b c)
  inv_mem' a c := (a c).units_inv_left

variable {n R}
theorem mem_linearIn {g : GL (Fin n) R} : g ∈ linearIn n R ↔ ∀ c, g.1 * multIn n R c = multIn n R c * g.1 := .rfl

attribute [irreducible] linearIn

theorem map_mem_linearIn (f : R →+* S) {g} (h : g ∈ linearIn n R) : GeneralLinearGroup.map f g ∈ linearIn n S := mem_linearIn.2 fun c => by
  change g.1.map f * _ = _ * g.1.map f
  rw [← map_multIn n f, ← Matrix.map_mul, ← Matrix.map_mul, mem_linearIn.1 h]

theorem scalar_mem_linearIn (a : Rˣ) : GeneralLinearGroup.scalar (Fin n) a ∈ linearIn n R :=
  mem_linearIn.2 fun _ => (scalar_commute a.1 (Commute.all _) _).eq
end

def unitsMulGL : (Fld n)ˣ →* GL (Fin n) ℚ := Units.map (mult n).toMonoidHom
def multGL : (Fld n)ˣ →* GL (Fin n) 𝔸 := ratGL.comp (unitsMulGL n)
abbrev linearGL : Subgroup (GL (Fin n) 𝔸) := linearIn n 𝔸
abbrev twist : GL (Fin n) 𝔸 := twistIn n 𝔸

@[simp] theorem val_unitsMulGL (c) : (unitsMulGL n c).1 = mult n c.1 := rfl
theorem multGL_eq (c) : multGL n c = ratGL (unitsMulGL n c) := rfl
theorem val_multGL (c) : (multGL n c).1 = multIn n 𝔸 c.1 := (multIn_eq ..).symm

attribute [irreducible] unitsMulGL multGL

theorem multGL_mulVec_rat (c t) : (multGL n c).1 *ᵥ rat t = rat (mult n c.1 *ᵥ t) := by rw [multGL_eq, rationalGL_mulVec, val_unitsMulGL]
@[simp] theorem absDet_multGL (c) : absDet (multGL n c) = 1 := by simp [multGL_eq]
theorem multGL_rat (q : ℚˣ) : multGL n (Units.map (algebraMap ℚ (Fld n)).toMonoidHom q) =
    GeneralLinearGroup.scalar (Fin n) (Units.map (algebraMap ℚ 𝔸).toMonoidHom q) :=
  Units.ext <| (val_multGL ..).trans ((multIn n 𝔸).commutes q.1)

theorem twist_eq : twist n = ratGL (twistIn n ℚ) := (map_twistIn ..).symm
theorem val_twist : (twist n).1 = diagonal fun i => (restrictionCoordinateSign n i : 𝔸) := val_twistIn ..
theorem twist_inv : (twist n)⁻¹ = twist n := twistIn_inv ..
theorem twist_mul_self : twist n * twist n = 1 := twistIn_mul_self ..
theorem twist_mulVec (x) : (twist n).1 *ᵥ x = fun i => restrictionCoordinateSign n i * x i := twistIn_mulVec n x
@[simp] theorem twist_twist {X : Type*} [MulAction (GL (Fin n) 𝔸) X] (x : X) : twist n • twist n • x = x := by rw [smul_smul, twist_mul_self, one_smul]
@[simp] theorem absDet_twist : absDet (twist n) = 1 := by rw [twist_eq, absDet_rationalGL]
@[simp] theorem dualGL_twist : dualGL (twist n) = twist n := Units.ext <| by rw [val_dualGL, twist_inv, transpose_twistIn]
@[simp] theorem realGL_twist : realGL (twist n) = twistIn n ℝ := map_twistIn ..
@[simp] theorem finiteGL_twist : finiteGL (twist n) = twistIn n 𝔸f := map_twistIn ..
theorem twist_integral : finiteGL (twist n) ∈ integralGL (Fin n) := ⟨twistIn n _, by rw [finiteGL_twist, map_twistIn]⟩
theorem realMap_twist (u i) : realMap (twist n).1 u i = restrictionCoordinateSign n i * u i := by
  change ((realGL (twist n)).1 *ᵥ u.ofLp) i = _
  rw [realGL_twist, twistIn_mulVec]
@[simp] theorem norm_realMap_twist (u) : ‖realMap (twist n).1 u‖ = ‖u‖ := by simp [EuclideanSpace.norm_eq, realMap_twist]
@[simp] theorem norm_real_twist (x) : ‖real ((twist n).1 *ᵥ x)‖ = ‖real x‖ := by rw [real_mulVec, norm_realMap_twist]
@[simp] theorem finite_twist_mem {x q} : finite ((twist n).1 *ᵥ x) ∈ lattice (Fin n) q ↔ finite x ∈ lattice (Fin n) q := by
  rw [finite_mulVec]; exact integralGL_mem_iff (twist_integral n)

variable {n}

theorem mem_linearGL {g} : g ∈ linearGL n ↔ ∀ c, g * multGL n c = multGL n c * g := by
  simp only [mem_linearIn, Units.ext_iff, Units.val_mul, val_multGL]
  refine ⟨fun h c => h c, fun h c => ?_⟩
  obtain rfl | z := eq_or_ne c 0
  · simp
  · exact h (.mk0 c z)

theorem multGL_mem (c) : multGL n c ∈ linearGL n := mem_linearGL.2 fun b => by rw [← map_mul, ← map_mul, mul_comm]
theorem scalar_mem_linearGL (a : 𝔸ˣ) : GeneralLinearGroup.scalar (Fin n) a ∈ linearGL n := scalar_mem_linearIn a

def inverseTransposeOverField : GL (Fin n) 𝔸 →* GL (Fin n) 𝔸 := (MulAut.conj (twist n)).toMonoidHom.comp dualGL
theorem inverseTransposeOverField_eq (g) : inverseTransposeOverField g = twist n * dualGL g * twist n := by simp [inverseTransposeOverField]

attribute [irreducible] inverseTransposeOverField

@[simp] theorem inverseTransposeOverField_inverseTransposeOverField (g : GL (Fin n) 𝔸) : inverseTransposeOverField (inverseTransposeOverField g) = g := by
  rw [inverseTransposeOverField_eq, inverseTransposeOverField_eq, map_mul, map_mul, dualGL_twist, dualGL_dualGL, ← mul_assoc, ← mul_assoc, twist_mul_self, one_mul, mul_assoc, twist_mul_self, mul_one]
@[simp] theorem absDet_inverseTransposeOverField (g : GL (Fin n) 𝔸) : absDet (inverseTransposeOverField g) = (absDet g)⁻¹ := by simp [inverseTransposeOverField_eq]
@[simp] theorem inverseTransposeOverField_multGL (c) : inverseTransposeOverField (multGL n c) = (multGL n c)⁻¹ := Units.ext <| by
  rw [inverseTransposeOverField_eq, Units.val_mul, Units.val_mul, val_dualGL, ← map_inv, val_multGL, transpose_multIn, ← mul_assoc, ← mul_assoc,
    val_twistIn_mul_self, one_mul, mul_assoc, val_twistIn_mul_self, mul_one]
theorem inverseTransposeOverField_mem {g} (h : g ∈ linearGL n) : inverseTransposeOverField g ∈ linearGL n := mem_linearGL.2 fun c => by
  simpa using congrArg inverseTransposeOverField (mem_linearGL.1 h c⁻¹)

namespace Test
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem twist_apply (φ : Test (Fin n) E) (x) : (twist n • φ) x = φ ((twist n).1 *ᵥ x) := by rw [act_apply, twist_inv]

variable (n) in
theorem levelSeminormBound_twist : LevelSeminormBound ((twist n).1 *ᵥ ·) 1 1 := by
  have : ‖realMap (twist n).1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  simpa only [twist_inv, max_eq_left this, mul_one] using LevelSeminormBound.of_integral (twist_integral n)

@[simp] theorem level_twist (φ : Test (Fin n) E) : (twist n • φ).level = φ.level :=
  Nat.dvd_antisymm (level_act_dvd (twist_integral n) φ) (by simpa using level_act_dvd (twist_integral n) (twist n • φ))
@[simp] theorem seminorm_twist (φ : Test (Fin n) E) (k) : (twist n • φ).seminorm k = φ.seminorm k :=
  have h (φ : Test (Fin n) E) : (twist n • φ).seminorm k ≤ φ.seminorm k := by simpa using (levelSeminormBound_twist n).le (twist_apply φ) k
  (h φ).antisymm (by simpa using h (twist n • φ))
@[simp] theorem gauge_twist (φ : Test (Fin n) E) (k) : (twist n • φ).gauge k = φ.gauge k := by simp [Test.gauge]
theorem mirror_twist (φ : Test (Fin n) ℝ) : mirror (twist n • φ) = twist n • mirror φ := by simp [mirror_act]
@[simp] theorem sobolev_twist (φ : Test (Fin n) ℝ) (k) : (twist n • φ).sobolev k = φ.sobolev k := by simp [sobolev, mirror_twist]

def realPartFourierTransform : Test (Fin n) ℝ →ₗ[ℝ] Test (Fin n) ℝ := ⟨⟨fun φ => twist n • mirror φ, by simp⟩, fun c φ => by simp [smul_comm (twist n) c]⟩
theorem fmirror_eq (φ : Test (Fin n) ℝ) : realPartFourierTransform φ = twist n • mirror φ := rfl

attribute [irreducible] realPartFourierTransform

variable (φ : Test (Fin n) ℝ)
theorem fmirror_eq' : realPartFourierTransform φ = mirror (twist n • φ) := by rw [fmirror_eq, mirror_twist]
theorem twist_fmirror : twist n • realPartFourierTransform φ = mirror φ := by rw [fmirror_eq, twist_twist]
theorem realPartFourierTransform_twist : realPartFourierTransform (twist n • φ) = mirror φ := by rw [fmirror_eq', twist_twist]
theorem fmirror_apply (ξ) : realPartFourierTransform φ ξ = mirror φ ((twist n).1 *ᵥ ξ) := by rw [fmirror_eq, twist_apply]
theorem realPartFourierTransform_neg (ξ) : realPartFourierTransform φ (-ξ) = realPartFourierTransform φ ξ := by rw [fmirror_apply, fmirror_apply, mulVec_neg, mirror_neg]
@[simp] theorem realPartFourierTransform_apply_zero : realPartFourierTransform φ 0 = ∫ x, φ x := by simp [fmirror_apply]
@[simp] theorem integral_realPartFourierTransform : ∫ x, realPartFourierTransform φ x = φ 0 := by simp [fmirror_eq']
theorem fmirror_fmirror_eq : realPartFourierTransform (realPartFourierTransform φ) = mirror (mirror φ) := by rw [fmirror_eq φ, realPartFourierTransform_twist]
theorem fmirror_fmirror (x) : realPartFourierTransform (realPartFourierTransform φ) x = (φ x + φ (-x)) / 2 := by rw [fmirror_fmirror_eq, mirror_mirror]
theorem fmirror_act (g : GL (Fin n) 𝔸) (φ : Test (Fin n) ℝ) : realPartFourierTransform (g • φ) = absDet g • inverseTransposeOverField g • realPartFourierTransform φ := by
  rw [fmirror_eq, inverseTransposeOverField_eq, mul_smul, mul_smul, twist_fmirror, mirror_act, smul_comm]
theorem fmirror_multGL (c) (φ : Test (Fin n) ℝ) : realPartFourierTransform (multGL n c • φ) = multGL n c⁻¹ • realPartFourierTransform φ := by simp [fmirror_act]
theorem realPartFourierTransform_dilate (a : 𝔸ˣ) (φ : Test (Fin n) ℝ) : realPartFourierTransform (dilate a φ) = inorm a ^ n • dilate a⁻¹ (realPartFourierTransform φ) := by
  ext x; simp [fmirror_apply, mirror_dilate, mulVec_smul]
theorem level_realPartFourierTransform : (realPartFourierTransform φ).level = (mirror φ).level := by rw [fmirror_eq, level_twist]
theorem seminorm_realPartFourierTransform (k) : (realPartFourierTransform φ).seminorm k = (mirror φ).seminorm k := by rw [fmirror_eq, seminorm_twist]
theorem gauge_realPartFourierTransform (k) : (realPartFourierTransform φ).gauge k = (mirror φ).gauge k := by rw [fmirror_eq, gauge_twist]
theorem level_realPartFourierTransform_dvd : (realPartFourierTransform φ).level ∣ φ.level := level_realPartFourierTransform φ ▸ level_mirror_dvd φ
variable (n) in
theorem gauge_realPartFourierTransform_le (k : ℕ) : ∃ l, ∃ C > 0, ∀ φ : Test (Fin n) ℝ, (realPartFourierTransform φ).gauge k ≤ C * φ.gauge l := by
  simpa only [gauge_realPartFourierTransform] using gauge_mirror_le (Fin n) k
theorem sobolev_realPartFourierTransform_le (k) : (realPartFourierTransform φ).sobolev k ≤ φ.sobolev k := by rw [fmirror_eq, sobolev_twist]; exact sobolev_mirror_le φ k
end Test

namespace Exponent
def exponentFieldMirror : Exponent n →ₗ[ℝ] Exponent n := ⟨⟨fun φ => ⟨Test.realPartFourierTransform φ.1, by simp, by simp⟩, fun _ _ => ext (map_add ..)⟩, fun _ _ => ext (map_smul ..)⟩
@[simp] theorem val_exponentFieldMirror (φ : Exponent n) : (exponentFieldMirror φ).val = Test.realPartFourierTransform φ.val := rfl
theorem fmirror_eq (φ : Exponent n) : exponentFieldMirror φ = twist n • mirror φ := ext (Test.fmirror_eq _)
theorem fmirror_eq' (φ : Exponent n) : exponentFieldMirror φ = mirror (twist n • φ) := ext (Test.fmirror_eq' _)
theorem fmirror_fmirror_eq (φ : Exponent n) : exponentFieldMirror (exponentFieldMirror φ) = mirror (mirror φ) := ext (Test.fmirror_fmirror_eq _)
theorem fmirror_act (g : GL (Fin n) 𝔸) (φ : Exponent n) : exponentFieldMirror (g • φ) = absDet g • inverseTransposeOverField g • exponentFieldMirror φ := ext (Test.fmirror_act ..)
theorem fmirror_multGL (c) (φ : Exponent n) : exponentFieldMirror (multGL n c • φ) = multGL n c⁻¹ • exponentFieldMirror φ := ext (Test.fmirror_multGL ..)
end Exponent

end Grand
