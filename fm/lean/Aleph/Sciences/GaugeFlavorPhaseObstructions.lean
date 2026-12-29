import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeFlavorPhaseObstructions

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeFlavorPhaseObstructions.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: e37b482acced56ea028c881ae63464ddc2c695965f9625a07584ac4601ced4dc
-/

/-!
Checks for PDF pp.146-155. Matrices and differential-form fibers are actual
Mathlib objects. The shared-phase calculation covers arbitrary real diagonal
entries and real nearest-neighbor magnitudes, not one numerical example.
Geometric identification of the fields, operator domains, gauge vertices,
and measured inputs remains separate from these algebraic statements.
-/

noncomputable section
open scoped Matrix
namespace GaugeFlavorPhaseObstructions

theorem contact_normalization :
    (4 * Real.pi ^ 2) / (8 * 6) = Real.pi ^ 2 / 12 := by ring

theorem contact_normalization_ne_printed :
    (4 * Real.pi ^ 2) / (8 * 6) ≠ Real.pi / 12 := by
  rw [contact_normalization]
  have hp := Real.pi_gt_three
  intro h
  nlinarith

theorem four_form_on_three_dimensions
    (f : (Fin 3 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℂ) (v : Fin 4 → (Fin 3 → ℝ)) :
    f v = 0 := by
  apply f.map_linearDependent
  intro h
  have hc := h.fintype_card_le_finrank
  norm_num at hc

theorem invariant_derivative {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U D : V →ₗ[ℂ] V) (hUD : U.comp D = D.comp U) (a : V) (ha : U a = a) :
    U (D a) = D a := by
  have h := LinearMap.congr_fun hUD a
  simpa [LinearMap.comp_apply, ha] using h

theorem commuting_operator_preserves_weight {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L A : V →ₗ[ℂ] V) (hLA : L.comp A = A.comp L)
    (v : V) (w : ℂ) (hv : L v = w • v) : L (A v) = w • A v := by
  have h := LinearMap.congr_fun hLA v
  simpa [LinearMap.comp_apply, hv] using h

theorem commuting_diagonal_has_no_distinct_weight_entry {n : Type*}
    [Fintype n] [DecidableEq n] (w : n → ℂ) (A : Matrix n n ℂ)
    (h : Matrix.diagonal w * A = A * Matrix.diagonal w)
    (i j : n) (hij : w i ≠ w j) : A i j = 0 := by
  have he := congrArg (fun M : Matrix n n ℂ => M i j) h
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  have hz : (w i - w j) * A i j = 0 := by linear_combination he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hij)

def realPath (a b c x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, x, 0; x, b, y; 0, y, c]

def complexPath (a b c x y : ℝ) (u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(a : ℂ), x * u, 0; x * star u, (b : ℂ), y * v; 0, y * star v, (c : ℂ)]

def phaseDiagonal (u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, star u, star u * star v]

theorem complex_phase_unit_modulus (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  change Complex.exp ((θ : ℂ) * Complex.I) *
    (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) = 1
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

theorem realPath_isHermitian (a b c x y : ℝ) :
    (realPath a b c x y).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realPath, Matrix.conjTranspose_apply]

theorem phaseDiagonal_unitary (u v : ℂ) (hu : u * star u = 1) (hv : v * star v = 1) :
    (phaseDiagonal u v)ᴴ * phaseDiagonal u v = 1 := by
  change u * (starRingEnd ℂ) u = 1 at hu
  change v * (starRingEnd ℂ) v = 1 at hv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, Matrix.mul_apply, Fin.sum_univ_succ]
  · exact hu
  · linear_combination (v * (starRingEnd ℂ) v) * hu + hv

theorem shared_phase_removal (a b c x y : ℝ) (u v : ℂ)
    (hu : u * star u = 1) (hv : v * star v = 1) :
    (phaseDiagonal u v)ᴴ * complexPath a b c x y u v * phaseDiagonal u v =
      (realPath a b c x y).map Complex.ofReal := by
  change u * (starRingEnd ℂ) u = 1 at hu
  change v * (starRingEnd ℂ) v = 1 at hv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, complexPath, realPath, Matrix.mul_apply,
      Fin.sum_univ_succ]
  · linear_combination (x : ℂ) * hu
  · linear_combination (x : ℂ) * hu
  · linear_combination (b : ℂ) * hu
  · linear_combination ((y : ℂ) * v * (starRingEnd ℂ) v) * hu + (y : ℂ) * hv
  · linear_combination ((y : ℂ) * v * (starRingEnd ℂ) v) * hu + (y : ℂ) * hv
  · linear_combination ((c : ℂ) * v * (starRingEnd ℂ) v) * hu + (c : ℂ) * hv

theorem shared_left_unitary_cancels (D A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hD : Dᴴ * D = 1) : (D * A)ᴴ * (D * B) = Aᴴ * B := by
  rw [Matrix.conjTranspose_mul]
  calc
    Aᴴ * Dᴴ * (D * B) = Aᴴ * (Dᴴ * D) * B := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * B := by rw [hD, Matrix.mul_one]

theorem real_mixing_matrix (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (A.map Complex.ofReal)ᴴ * B.map Complex.ofReal =
      (Aᵀ * B).map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_mul]

theorem real_matrix_quartet_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) :
    ((M i j : ℂ) * M k l * star (M i l : ℂ) * star (M k j : ℂ)).im = 0 := by
  simp

theorem realPath_orthogonal_diagonalization (a b c x y : ℝ) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      Oᵀ * O = 1 ∧ Oᵀ * realPath a b c x y * O = Matrix.diagonal d := by
  let h := realPath_isHermitian a b c x y
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  · simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using h.conjStarAlgAut_star_eigenvectorUnitary

theorem real_sandwich_complexification (O R : Matrix (Fin 3) (Fin 3) ℝ) :
    (O.map Complex.ofReal)ᴴ * R.map Complex.ofReal * O.map Complex.ofReal =
      (Oᵀ * R * O).map Complex.ofReal := by
  rw [real_mixing_matrix]
  exact (Matrix.map_mul (f := Complex.ofRealHom)).symm

theorem phase_lift_diagonalizes (a b c x y : ℝ) (u v : ℂ)
    (hu : u * star u = 1) (hv : v * star v = 1)
    (O : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (hO : Oᵀ * realPath a b c x y * O = Matrix.diagonal d) :
    (phaseDiagonal u v * O.map Complex.ofReal)ᴴ * complexPath a b c x y u v *
      (phaseDiagonal u v * O.map Complex.ofReal) =
      (Matrix.diagonal d).map Complex.ofReal := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (O.map Complex.ofReal)ᴴ *
        ((phaseDiagonal u v)ᴴ * complexPath a b c x y u v * phaseDiagonal u v) *
        O.map Complex.ofReal := by simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal d).map Complex.ofReal := by
      rw [shared_phase_removal a b c x y u v hu hv, real_sandwich_complexification, hO]

theorem shared_phase_mixing_quartet_zero (u v : ℂ)
    (hu : u * star u = 1) (hv : v * star v = 1)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) :
    let V := (phaseDiagonal u v * A.map Complex.ofReal)ᴴ *
      (phaseDiagonal u v * B.map Complex.ofReal)
    (V i j * V k l * star (V i l) * star (V k j)).im = 0 := by
  dsimp only
  rw [shared_left_unitary_cancels _ _ _ (phaseDiagonal_unitary u v hu hv), real_mixing_matrix]
  exact real_matrix_quartet_zero (Aᵀ * B) i j k l

theorem phase_lift_unitary (u v : ℂ) (hu : u * star u = 1) (hv : v * star v = 1)
    (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : Oᵀ * O = 1) :
    (phaseDiagonal u v * O.map Complex.ofReal)ᴴ *
      (phaseDiagonal u v * O.map Complex.ofReal) = 1 := by
  rw [shared_left_unitary_cancels _ _ _ (phaseDiagonal_unitary u v hu hv),
    real_mixing_matrix, hO]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Actual diagonalizers exist for both matrices, and their mixing quartets vanish.
The real diagonal entries and edge magnitudes can differ arbitrarily between sectors. -/
theorem shared_phase_pair_has_real_mixing
    (a b c x y a' b' c' x' y' : ℝ) (u v : ℂ)
    (hu : u * star u = 1) (hv : v * star v = 1) :
    ∃ (U W : Matrix (Fin 3) (Fin 3) ℂ) (d e : Fin 3 → ℝ),
      Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧
      Uᴴ * complexPath a b c x y u v * U = (Matrix.diagonal d).map Complex.ofReal ∧
      Wᴴ * complexPath a' b' c' x' y' u v * W = (Matrix.diagonal e).map Complex.ofReal ∧
      ∀ i j k l : Fin 3,
        ((Uᴴ * W) i j * (Uᴴ * W) k l * star ((Uᴴ * W) i l) *
          star ((Uᴴ * W) k j)).im = 0 := by
  obtain ⟨O, d, hO, hOd⟩ := realPath_orthogonal_diagonalization a b c x y
  obtain ⟨P, e, hP, hPe⟩ := realPath_orthogonal_diagonalization a' b' c' x' y'
  refine ⟨phaseDiagonal u v * O.map Complex.ofReal,
    phaseDiagonal u v * P.map Complex.ofReal, d, e,
    phase_lift_unitary u v hu hv O hO, phase_lift_unitary u v hu hv P hP,
    phase_lift_diagonalizes a b c x y u v hu hv O d hOd,
    phase_lift_diagonalizes a' b' c' x' y' u v hu hv P e hPe, ?_⟩
  intro i j k l
  exact shared_phase_mixing_quartet_zero u v hu hv O P i j k l

theorem realPath_determinant (a b c x y : ℝ) :
    (realPath a b c x y).det = a*b*c - a*y^2 - c*x^2 := by
  simp [realPath, Matrix.det_fin_three]
  ring

theorem geometric_mean_couplings_change_determinant (a b c x y : ℝ)
    (hx : x^2 = a*b) (hy : y^2 = (4/9 : ℝ)*b*c) :
    (realPath a b c x y).det = -(4/9 : ℝ)*a*b*c := by
  rw [realPath_determinant, hx, hy]
  ring

theorem trefoil_orbifold_euler :
    (1 - (1 - 1/2) - (1 - 1/3) : ℚ) = -1/6 := by norm_num

theorem omitted_cabibbo_term_exceeds_fifty_errors :
    (41/1000 : ℝ) > 50 * (8/10000) := by norm_num

theorem printed_alpha_pull :
    ((1370360824/10000000 : ℝ) - 1370359991/10000000) / (2/10000000) =
      833/2 := by norm_num

def volumeRatioFourth (a b c d : ℝ) : ℝ := (2*a/(b^2*c))^4 * (d/160)

theorem volume_ratio_scale_power (a b c d r : ℝ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hr : r ≠ 0) :
    volumeRatioFourth (r^2*a) (r^4*b) (r*c) (r^9*d) =
      volumeRatioFourth a b c d / r^19 := by
  unfold volumeRatioFourth
  field_simp

/-- Real and imaginary coordinates for five complex coordinates. -/
abbrev TenCoordinates := Fin 5 ⊕ Fin 5

def pairedReflectionSigns : TenCoordinates → ℝ
  | Sum.inl _ => 1
  | Sum.inr i => if i = 0 ∨ i = 1 then -1 else 1

def pairedReflection : Matrix TenCoordinates TenCoordinates ℝ :=
  Matrix.diagonal pairedReflectionSigns

theorem pairedReflection_orthogonal : pairedReflectionᵀ * pairedReflection = 1 := by
  unfold pairedReflection
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  have hs : (fun i => pairedReflectionSigns i * pairedReflectionSigns i) = fun _ => 1 := by
    funext i
    cases i with
    | inl i => simp [pairedReflectionSigns]
    | inr i => simp only [pairedReflectionSigns]; split_ifs <;> norm_num
  rw [hs, Matrix.diagonal_one]

theorem pairedReflection_determinant : pairedReflection.det = 1 := by
  norm_num [pairedReflection, Matrix.det_diagonal, Fintype.prod_sum_type,
    pairedReflectionSigns, Fin.prod_univ_succ]

theorem pairedReflection_in_SO10 :
    pairedReflection ∈ Matrix.specialOrthogonalGroup TenCoordinates ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  exact ⟨pairedReflection_orthogonal, pairedReflection_determinant⟩

theorem pairedReflection_does_not_preserve_standard_J :
    pairedReflectionᵀ * Matrix.J (Fin 5) ℝ * pairedReflection ≠ Matrix.J (Fin 5) ℝ := by
  intro h
  have he := congrArg (fun M : Matrix TenCoordinates TenCoordinates ℝ =>
    M (Sum.inl 0) (Sum.inr 0)) h
  norm_num [pairedReflection, Matrix.diagonal_mul, Matrix.mul_diagonal,
    pairedReflectionSigns, Matrix.J, Matrix.fromBlocks] at he

/-- The changed form entry is tangent to a fixed unit point, not merely radial.
The smooth-sphere/contact-form identification remains a separate geometric bridge. -/
theorem pairedReflection_fixed_point_tangent_witness :
    let p : TenCoordinates → ℝ := Pi.single (Sum.inl 2) 1
    let x : TenCoordinates → ℝ := Pi.single (Sum.inl 0) 1
    let y : TenCoordinates → ℝ := Pi.single (Sum.inr 0) 1
    dotProduct p p = 1 ∧ dotProduct p x = 0 ∧ dotProduct p y = 0 ∧
      pairedReflection *ᵥ p = p ∧
      dotProduct x (Matrix.J (Fin 5) ℝ *ᵥ y) = -1 ∧
      dotProduct (pairedReflection *ᵥ x)
        (Matrix.J (Fin 5) ℝ *ᵥ (pairedReflection *ᵥ y)) = 1 := by
  dsimp only
  simp [pairedReflection, pairedReflectionSigns,
    Matrix.J, Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fin.sum_univ_succ, Pi.single_apply]

end GaugeFlavorPhaseObstructions

#print axioms GaugeFlavorPhaseObstructions.contact_normalization
#print axioms GaugeFlavorPhaseObstructions.contact_normalization_ne_printed
#print axioms GaugeFlavorPhaseObstructions.four_form_on_three_dimensions
#print axioms GaugeFlavorPhaseObstructions.invariant_derivative
#print axioms GaugeFlavorPhaseObstructions.commuting_operator_preserves_weight
#print axioms GaugeFlavorPhaseObstructions.commuting_diagonal_has_no_distinct_weight_entry
#print axioms GaugeFlavorPhaseObstructions.realPath_isHermitian
#print axioms GaugeFlavorPhaseObstructions.complex_phase_unit_modulus
#print axioms GaugeFlavorPhaseObstructions.phaseDiagonal_unitary
#print axioms GaugeFlavorPhaseObstructions.shared_phase_removal
#print axioms GaugeFlavorPhaseObstructions.shared_left_unitary_cancels
#print axioms GaugeFlavorPhaseObstructions.real_mixing_matrix
#print axioms GaugeFlavorPhaseObstructions.real_matrix_quartet_zero
#print axioms GaugeFlavorPhaseObstructions.realPath_orthogonal_diagonalization
#print axioms GaugeFlavorPhaseObstructions.real_sandwich_complexification
#print axioms GaugeFlavorPhaseObstructions.phase_lift_diagonalizes
#print axioms GaugeFlavorPhaseObstructions.shared_phase_mixing_quartet_zero
#print axioms GaugeFlavorPhaseObstructions.phase_lift_unitary
#print axioms GaugeFlavorPhaseObstructions.shared_phase_pair_has_real_mixing
#print axioms GaugeFlavorPhaseObstructions.realPath_determinant
#print axioms GaugeFlavorPhaseObstructions.geometric_mean_couplings_change_determinant
#print axioms GaugeFlavorPhaseObstructions.trefoil_orbifold_euler
#print axioms GaugeFlavorPhaseObstructions.omitted_cabibbo_term_exceeds_fifty_errors
#print axioms GaugeFlavorPhaseObstructions.printed_alpha_pull
#print axioms GaugeFlavorPhaseObstructions.volume_ratio_scale_power
#print axioms GaugeFlavorPhaseObstructions.pairedReflection_orthogonal
#print axioms GaugeFlavorPhaseObstructions.pairedReflection_determinant
#print axioms GaugeFlavorPhaseObstructions.pairedReflection_in_SO10
#print axioms GaugeFlavorPhaseObstructions.pairedReflection_does_not_preserve_standard_J
#print axioms GaugeFlavorPhaseObstructions.pairedReflection_fixed_point_tangent_witness
