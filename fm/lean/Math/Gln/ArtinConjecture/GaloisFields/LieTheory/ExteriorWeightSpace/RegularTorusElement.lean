import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.CompactStability
import Mathlib.Analysis.Real.Pi.Irrational
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam exteriorPower

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (e : Fin D.β ≃ PositiveRootIndex₂ D j) (t : T0 D)

def d0 (a : Fin D.N) : ℂ := Complex.exp (((-((a : ℕ) : ℝ)) : ℝ) * Complex.I)

theorem d0_ne (a : Fin D.N) : d0 D a ≠ 0 := Complex.exp_ne_zero _

def k0 : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun _ => invertibleDiagonalUnit D (d0 D) (d0_ne D)

theorem isConjInvariantDiagonal_regularElement : IsConjInvariantDiagonal D (k0 D) (fun _ => d0 D) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ a => d0_ne D a⟩

theorem k0_tor : InCompactTorus D (k0 D) := by
  refine ⟨fun ι => ⟨rfl, ?_⟩, fun ι a b hab => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    show Matrix.diagonal (d0 D) * star (Matrix.diagonal (d0 D)) = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext a
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, d0,
      Complex.norm_exp_ofReal_mul_I]
    simp
  · show Matrix.diagonal (d0 D) a b = 0
    exact Matrix.diagonal_apply_ne _ hab

def hgt (q : LoweringIndex D j) : ℕ := (q.1.2.1 : ℕ) - (q.1.2.2 : ℕ)

theorem loweringHeight_pos (q : LoweringIndex D j) : 0 < hgt D j q := by
  have := q.2.2
  unfold hgt
  rw [Fin.lt_def] at this
  omega

theorem loweringWeight_k0 (q : LoweringIndex D j) :
    loweringWeight D j (fun _ => d0 D) q = Complex.exp (((-(hgt D j q : ℝ)) : ℝ) * Complex.I) := by
  unfold loweringWeight d0 hgt
  have hle : (q.1.2.2 : ℕ) ≤ (q.1.2.1 : ℕ) := le_of_lt (Fin.lt_def.1 q.2.2)
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast [Nat.cast_sub hle]
  ring

theorem prod_loweringWeight_k0 (L : List (LoweringIndex D j)) :
    (L.map (loweringWeight D j (fun _ => d0 D))).prod =
      Complex.exp (((-((L.map (hgt D j)).sum : ℝ)) : ℝ) * Complex.I) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.map_cons, List.prod_cons, ih, loweringWeight_k0, ← Complex.exp_add, List.map_cons, List.sum_cons]
    congr 1
    push_cast
    ring

theorem exp_ne_one (n : ℕ) (hn : 0 < n) : Complex.exp (((-(n : ℝ)) : ℝ) * Complex.I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have him := congrArg Complex.im hm
  simp at him
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at him
    omega
  apply irrational_pi
  refine ⟨(-(n : ℚ)) / (2 * m), ?_⟩
  push_cast
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  field_simp
  linarith

theorem prod_loweringWeight_ne (L : List (LoweringIndex D j)) (hL : L ≠ []) : (L.map (loweringWeight D j (fun _ => d0 D))).prod ≠ 1 := by
  rw [prod_loweringWeight_k0]
  apply exp_ne_one
  obtain ⟨q, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  rw [List.map_cons, List.sum_cons]
  have := loweringHeight_pos D j q
  omega

end ArtinGaloisProofs.ExteriorPowerWeights
