import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.UnramifiedPoint
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.BranchPoint
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.UniformizerFromFactorization

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem eval_eq_zero_of_isPlaceAtPoint_zero {X0 Y0 : F} {P : K[X]} {a : K} (heq : Y0 ^ 2 = aeval X0 P)
    (V : PadicSections.B.HPlace K F) (hV : IsPlaceAtPoint X0 Y0 V a 0) : P.eval a = 0 := by
  by_contra hc
  have hy : V.1.valuation Y0 < 1 := by simpa using hV.2
  have h1 : V.1.valuation (aeval X0 P) < 1 := by
    rw [← heq, map_pow]; exact pow_lt_one₀ zero_le hy two_ne_zero
  have h2 := valuation_aeval_sub_eval_lt_one₅ V hV.1 P
  have e : algebraMap K F (P.eval a) = aeval X0 P - (aeval X0 P - algebraMap K F (P.eval a)) := by
    ring
  have h3 : V.1.valuation (algebraMap K F (P.eval a)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h1 h2)
  rw [valuation_algebraMap_eq_one₂ V _ hc] at h3
  exact lt_irrefl _ h3

theorem exists_X_sub_C_mul_of_squarefree {P : K[X]} (hsq : Squarefree P) {a : K} (ha : P.eval a = 0) :
    ∃ P1 : K[X], P = (X - C a) * P1 ∧ P1.eval a ≠ 0 := by
  obtain ⟨P1, hP1⟩ := dvd_iff_isRoot.2 ha
  refine ⟨P1, hP1, fun h1 => ?_⟩
  obtain ⟨P2, hP2⟩ := dvd_iff_isRoot.2 h1
  exact not_isUnit_X_sub_C a (hsq (X - C a) ⟨P2, by rw [hP1, hP2]; ring⟩)

theorem isUnif_coordinates_at_point {X0 Y0 : F} {P : K[X]} (heq : Y0 ^ 2 = aeval X0 P)
    (hgen : IntermediateField.adjoin K ({X0, Y0} : Set F) = ⊤) (h2 : (2 : K) ≠ 0) (hY : Y0 ≠ 0)
    (a : K) (hX : X0 - algebraMap K F a ≠ 0)
    (hsimple : P.eval a = 0 → ∃ P1 : K[X], P = (X - C a) * P1 ∧ P1.eval a ≠ 0) :
    (∀ (V V' : PadicSections.B.HPlace K F) (b : K), IsPlaceAtPoint X0 Y0 V a b → IsPlaceAtPoint X0 Y0 V' a b → V = V') ∧
    (∀ (V : PadicSections.B.HPlace K F) (b : K), IsPlaceAtPoint X0 Y0 V a b → b ≠ 0 →
      PadicSections.B.IsUnif V (X0 - algebraMap K F a)) ∧
    (∀ V : PadicSections.B.HPlace K F, IsPlaceAtPoint X0 Y0 V a 0 → PadicSections.B.IsUnif V Y0) := by
  have hall1 : ∀ b : K, b ≠ 0 → ∀ h : F, h ≠ 0 → FactorsAsPowMulUnitAtPoint X0 Y0 a b (X0 - algebraMap K F a) h :=
    fun b hb => factorsAsPowMulUnit_of_ne_zero hX heq hgen (factorsAsPowMulUnitAtPoint_aeval_add_mul hX (factorsAsPowMulUnitAtPoint_t _) (factorsAsPowMulUnit_x_sub heq hb h2 hX))
  have hall0 : ∀ V : PadicSections.B.HPlace K F, IsPlaceAtPoint X0 Y0 V a 0 →
      ∀ h : F, h ≠ 0 → FactorsAsPowMulUnitAtPoint X0 Y0 a 0 Y0 h := by
    intro V hV
    obtain ⟨P1, hP, hP1⟩ := hsimple (eval_eq_zero_of_isPlaceAtPoint_zero heq V hV)
    exact factorsAsPowMulUnit_of_ne_zero hY heq hgen (factorsAsPowMulUnitAtPoint_aeval_add_mul hY (factorsAsPowMulUnitAtPoint_branch_point heq hP hP1 hY).2.2 (factorsAsPowMulUnit_y heq hP hP1 hY))
  have hy : ∀ V : PadicSections.B.HPlace K F, IsPlaceAtPoint X0 Y0 V a 0 → V.1.valuation Y0 < 1 :=
    fun V hV => by simpa using hV.2
  refine ⟨fun V V' b hV hV' => ?_, fun V b hV hb => isUnif_of_factorsAsPowMulUnitAtPoint hX (hall1 b hb) V hV hV.1,
    fun V hV => isUnif_of_factorsAsPowMulUnitAtPoint hY (hall0 V hV) V hV (hy V hV)⟩
  by_cases hb : b = 0
  · subst hb; exact isPlaceAtPoint_unique hY (hall0 V hV) V V' hV hV' (hy V hV) (hy V' hV')
  · exact isPlaceAtPoint_unique hX (hall1 b hb) V V' hV hV' hV.1 hV'.1
