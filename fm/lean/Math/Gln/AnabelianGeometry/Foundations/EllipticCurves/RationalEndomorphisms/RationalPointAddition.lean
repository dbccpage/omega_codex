import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.AdditiveAgreement
noncomputable section
open Classical
namespace PadicSections.G.LtL_T0_B
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A
open WeierstrassCurve.Affine

section P
variable {K L : Type} [Field K] [Field L] [Algebra K L] (S : Subfield K)

def HasCoeffsIn₃ (p : MvPolynomial (Fin 2) K) : Prop := ∀ d, p.coeff d ∈ S

variable {S}

theorem cs_add {p q : MvPolynomial (Fin 2) K} (hp : HasCoeffsIn₃ S p) (hq : HasCoeffsIn₃ S q) : HasCoeffsIn₃ S (p + q) := fun d => by
  rw [CompatibilityTheory.MvPolynomial.coeff_add]; exact S.add_mem (hp d) (hq d)

theorem cs_neg {p : MvPolynomial (Fin 2) K} (hp : HasCoeffsIn₃ S p) : HasCoeffsIn₃ S (-p) := fun d => by
  rw [CompatibilityTheory.MvPolynomial.coeff_neg]; exact S.neg_mem (hp d)

theorem cs_mul {p q : MvPolynomial (Fin 2) K} (hp : HasCoeffsIn₃ S p) (hq : HasCoeffsIn₃ S q) : HasCoeffsIn₃ S (p * q) := fun d => by
  rw [CompatibilityTheory.MvPolynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hp _) (hq _)

theorem cs_C {c : K} (hc : c ∈ S) : HasCoeffsIn₃ S (MvPolynomial.C c) := fun d => by
  rw [CompatibilityTheory.MvPolynomial.coeff_C]; split_ifs
  · exact hc
  · exact S.zero_mem

theorem cs_one : HasCoeffsIn₃ S (1 : MvPolynomial (Fin 2) K) := by
  simpa using cs_C (S := S) S.one_mem

theorem cs_zero : HasCoeffsIn₃ S (0 : MvPolynomial (Fin 2) K) := fun d => by simpa using S.zero_mem

theorem cs_X (i : Fin 2) : HasCoeffsIn₃ S (MvPolynomial.X i : MvPolynomial (Fin 2) K) := fun d => by
  rw [CompatibilityTheory.MvPolynomial.coeff_X']; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

variable (S)

def RationalValueSubfield (v : Fin 2 → L) : Subfield L where
  carrier := {z | ∃ p q, HasCoeffsIn₃ S p ∧ HasCoeffsIn₃ S q ∧ MvPolynomial.aeval v q ≠ 0 ∧
    z = MvPolynomial.aeval v p / MvPolynomial.aeval v q}
  mul_mem' := by
    rintro _ _ ⟨p, q, hp, hq, hq0, rfl⟩ ⟨p', q', hp', hq', hq0', rfl⟩
    refine ⟨p * p', q * q', cs_mul hp hp', cs_mul hq hq', by simpa using mul_ne_zero hq0 hq0', ?_⟩
    simp only [map_mul]; field_simp
  one_mem' := ⟨1, 1, cs_one, cs_one, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hp, hq, hq0, rfl⟩ ⟨p', q', hp', hq', hq0', rfl⟩
    refine ⟨p * q' + p' * q, q * q', cs_add (cs_mul hp hq') (cs_mul hp' hq), cs_mul hq hq',
      by simpa using mul_ne_zero hq0 hq0', ?_⟩
    simp only [map_add, map_mul]; field_simp
  zero_mem' := ⟨0, 1, cs_zero, cs_one, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨p, q, hp, hq, hq0, rfl⟩
    exact ⟨-p, q, cs_neg hp, hq, hq0, by simp [neg_div]⟩
  inv_mem' := by
    rintro _ ⟨p, q, hp, hq, hq0, rfl⟩
    by_cases hp0 : MvPolynomial.aeval v p = 0
    · exact ⟨0, 1, cs_zero, cs_one, by simp, by simp [hp0]⟩
    · exact ⟨q, p, hq, hp, hp0, by rw [inv_div]⟩

variable {S}

theorem algebraMap_mem_tf (v : Fin 2 → L) {c : K} (hc : c ∈ S) : algebraMap K L c ∈ RationalValueSubfield S v :=
  ⟨MvPolynomial.C c, 1, cs_C hc, cs_one, by simp, by simp⟩

theorem generator_mem_tf (v : Fin 2 → L) (i : Fin 2) : v i ∈ RationalValueSubfield S v :=
  ⟨MvPolynomial.X i, 1, cs_X i, cs_one, by simp, by simp⟩

theorem aeval_mem_tf (v w : Fin 2 → L) (hw : ∀ i, w i ∈ RationalValueSubfield S v) {r : MvPolynomial (Fin 2) K} (hr : HasCoeffsIn₃ S r) :
    MvPolynomial.aeval w r ∈ RationalValueSubfield S v := by
  rw [MvPolynomial.as_sum r, map_sum]
  refine Subfield.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  exact Subfield.mul_mem _ (algebraMap_mem_tf v (hr d)) (Subfield.prod_mem _ fun i _ => Subfield.pow_mem _ (hw i) _)

end P

section R
variable {L : Type} [Field L] (T : Subfield L)

theorem rational_point_some_iff {b : L} {x y : L} (h : (LegendreAffineCurve b).Nonsingular x y) : HasCoordsIn₂ (T : Set L) (Point.some x y h) ↔ x ∈ T ∧ y ∈ T := by
  constructor
  · intro hr; exact hr x y ⟨h, rfl⟩
  · rintro ⟨hx, hy⟩ x' y' hc
    obtain ⟨rfl, rfl⟩ := co_eq (⟨h, rfl⟩ : HasAffineCoordinates₂ (Point.some x y h) x y) hc
    exact ⟨hx, hy⟩

theorem rational_point_zero {b : L} : HasCoordsIn₂ (T : Set L) (0 : Pt b) := by
  rintro x y ⟨h, hc⟩; exact absurd hc.symm (Point.some_ne_zero h)

theorem rational_point_neg {b : L} {P : Pt b} (hP : HasCoordsIn₂ (T : Set L) P) : HasCoordsIn₂ (T : Set L) (-P) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact rational_point_zero T
  · rw [Point.neg_some, rational_point_some_iff]
    obtain ⟨hx, hy⟩ := (rational_point_some_iff T h).1 hP
    refine ⟨hx, ?_⟩
    simp only [negY, LegendreAffineCurve]
    simpa using T.neg_mem hy

theorem rational_point_add {b : L} (hb : b ∈ T) {P P' : Pt b} (hP : HasCoordsIn₂ (T : Set L) P) (hP' : HasCoordsIn₂ (T : Set L) P') :
    HasCoordsIn₂ (T : Set L) (P + P') := by
  rcases P with _ | ⟨x1, y1, h1⟩
  · rw [show (Point.zero : Pt b) = 0 from rfl, zero_add]; exact hP'
  rcases P' with _ | ⟨x2, y2, h2⟩
  · rw [show (Point.zero : Pt b) = 0 from rfl, add_zero]; exact hP
  obtain ⟨hx1, hy1⟩ := (rational_point_some_iff T h1).1 hP
  obtain ⟨hx2, hy2⟩ := (rational_point_some_iff T h2).1 hP'
  by_cases hxy : x1 = x2 ∧ y1 = (LegendreAffineCurve b).negY x2 y2
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]; exact rational_point_zero T
  rw [Point.add_some hxy, rational_point_some_iff]
  have ha1 : (LegendreAffineCurve b).a₁ ∈ T := T.zero_mem
  have ha2 : (LegendreAffineCurve b).a₂ ∈ T := T.neg_mem (T.add_mem T.one_mem hb)
  have ha3 : (LegendreAffineCurve b).a₃ ∈ T := T.zero_mem
  have ha4 : (LegendreAffineCurve b).a₄ ∈ T := hb
  have h3 : (3 : L) ∈ T := by simpa using T.natCast_mem 3
  have h2' : (2 : L) ∈ T := by simpa using T.natCast_mem 2
  have hsl : (LegendreAffineCurve b).slope x1 x2 y1 y2 ∈ T := by
    unfold WeierstrassCurve.Affine.slope WeierstrassCurve.Affine.negY
    split_ifs <;>
    repeat (first | assumption | exact T.zero_mem | exact T.one_mem | apply T.add_mem | apply T.sub_mem |
      apply T.mul_mem | apply T.div_mem | apply T.neg_mem | apply T.pow_mem)
  have hX : (LegendreAffineCurve b).addX x1 x2 ((LegendreAffineCurve b).slope x1 x2 y1 y2) ∈ T := by
    unfold WeierstrassCurve.Affine.addX
    repeat (first | assumption | exact T.zero_mem | exact T.one_mem | apply T.add_mem | apply T.sub_mem |
      apply T.mul_mem | apply T.div_mem | apply T.neg_mem | apply T.pow_mem)
  refine ⟨hX, ?_⟩
  unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY WeierstrassCurve.Affine.negY
  repeat (first | assumption | exact T.zero_mem | exact T.one_mem | apply T.add_mem | apply T.sub_mem |
    apply T.mul_mem | apply T.div_mem | apply T.neg_mem | apply T.pow_mem)

end R
end PadicSections.G.LtL_T0_B
