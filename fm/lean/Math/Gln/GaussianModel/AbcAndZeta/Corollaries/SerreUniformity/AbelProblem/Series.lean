import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.AbelProblem.HeckeRelation
import Gln.ForMathlib.Modular.Forms.Family
import Gln.ForMathlib.Modular.Forms.Hecke
import Gln.ForMathlib.PowerSeries.PolarProduct
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Matrix Modular PowerSeries Finset
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

namespace SerreUniformityTheory.HeckeRelation

variable {p n : ℕ} [Fact p.Prime] {ψ : MatMod p} (F : HeckeRelation n ψ) (g : SL(2, ZMod p))

def graphMultiplicity (a d : ℕ) (b : ZMod p) : ℕ := F.c (a * d) (g⁻¹.1 * !![(a : ZMod p), b; 0, d])

def diagonals : Finset (ℕ × ℕ) := (Icc 1 F.m₀).biUnion Nat.divisorsAntidiagonal

theorem mem_diagonals {x : ℕ × ℕ} : x ∈ F.diagonals ↔ x.1 * x.2 ≠ 0 ∧ x.1 * x.2 ≤ F.m₀ := by
  simp +contextual [diagonals, Nat.one_le_iff_ne_zero, -mul_eq_zero]

theorem sum_diagonals (f : ℕ × ℕ → ℕ) :
    ∑ x ∈ F.diagonals, f x = ∑ m ∈ Icc 1 F.m₀, ∑ x ∈ m.divisorsAntidiagonal, f x :=
  sum_biUnion fun _ _ _ _ => by grind [disjoint_left, Nat.mem_divisorsAntidiagonal]

def cuspOrder : ℕ := ∑ x ∈ F.diagonals, ∑ b, x.2 * F.graphMultiplicity g x.1 x.2 b

theorem graphMultiplicity_eq_zero (a d : ℕ) (ne : a * d ≠ 0) (notMem : (a, d) ∉ F.diagonals)
    (b : ZMod p) :
    F.graphMultiplicity g a d b = 0 :=
  F.eq_zero (by simpa [mem_diagonals, ne, -mul_eq_zero] using notMem) _

theorem exists_regular_principalPart_eq_heckeSum (M : ℕ) :
    ∃ η ∈ regularFunctions p, ∀ g (l : ℕ), (η g).series.coeff (-l) =
      ∑ x ∈ M.divisorsAntidiagonal with x.1 ∣ l,
        x.2 * ∑ b, F.graphMultiplicity g x.2 (l / x.1) b * stdAddChar b ^ x.1 := by
  obtain rfl | hM := M.eq_zero_or_pos
  · exact ⟨0, zero_mem _, by simp⟩
  obtain ⟨f, hf, transform_eq⟩ := F.exists_rowTransform_eq
  let φ := QSeriesFunction.series ∘ f
  obtain ⟨η, hη, -, -, coeff_η⟩ := exists_heckeOperator (w := 0) hf hM
  have inversion (k a d : ℕ) (g : SL(2, ZMod p)) :
      a * ∑ b, F.graphMultiplicity g a d b * stdAddChar b ^ k = heckeCoeff a k φ (-d) g := by
    have multiplicity_eq (b) : F.graphMultiplicity g a d b =
        rowTransform !![(a : ZMod p), b; 0, d] fun Y => (φ (Y * g.1)).coeff (-(a * d : ℕ)) :=
      (transform_eq _ _ (by simp [det_adjugate])).symm.trans (rowTransform_inv_mul ..)
    simp only [multiplicity_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, sum_rowTransform_mul]
    simp [heckeCoeff, div_eq_mul_inv, mul_assoc, -cons_mul]
  refine ⟨_, hη.mem_regularFunctions, fun g l => ?_⟩
  calc _ = ∑ x ∈ M.divisorsAntidiagonal with x.1 ∣ l, heckeCoeff x.2 x.1 φ (-(l / x.1 : ℕ)) g := by
        simp +contextual [coeff_η, φ, sum_filter, Int.natCast_dvd_natCast, Int.neg_ediv_of_dvd]
    _ = _ := by simp only [inversion]

theorem exists_series_binomialProduct_dvd : ∃ S : SL(2, ZMod p) → ℂ⟦X⟧⟦X⟧, S ≠ 0 ∧
    (∀ g, binomialProduct stdAddChar (F.graphMultiplicity g) F.diagonals ∣ S g) ∧
    ∀ k, ∃ t ∈ regularFunctions p,
      ∀ g, (t g).series = .single (-F.cuspOrder g : ℤ) 1 * ↑(coeff k (S g)) := by
  choose η mem poles using F.exists_regular_principalPart_eq_heckeSum
  let : Algebra ℚ (regularFunctions p) := .compHom _ (algebraMap ℚ ℂ)
  let Θ : (regularFunctions p)⟦X⟧ := ofPowerSums fun M => ⟨η M, mem M⟩
  let ev (g) := QSeriesFunction.series.comp <|
    (Pi.evalRingHom (fun _ => QSeriesFunction p) g).comp (regularFunctions p).val.toRingHom
  have multiple (g) : ∃ S, binomialProduct stdAddChar (F.graphMultiplicity g) F.diagonals ∣ S ∧
      map (HahnSeries.ofPowerSeries ℤ ℂ) S = C (.single 1 1) ^ F.cuspOrder g * map (ev g) Θ := by
    rw [map_ofPowerSums]
    exact exists_binomialProduct_dvd_eq_ofPowerSums (F.graphMultiplicity_eq_zero g) stdAddChar
      (fun _ hx => left_ne_zero_of_mul (F.mem_diagonals.1 hx).1) (poles · g)
  choose S dvd S_eq using multiple
  have coeff_eq (k g) :
      ev g (coeff k Θ) = .single (-F.cuspOrder g : ℤ) 1 * ↑(coeff k (S g)) := by
    have shifted : ↑(coeff k (S g)) = .single 1 1 ^ F.cuspOrder g * ev g (coeff k Θ) := by
      simpa only [← map_pow, coeff_C_mul, coeff_map] using! congr(coeff k $(S_eq g))
    simp [shifted, ← mul_assoc]
  refine ⟨S, fun zero => ?_, dvd, fun k => ⟨_, (coeff k Θ).2, coeff_eq k⟩⟩
  simpa [zero, Θ, constantCoeff_ofPowerSums] using coeff_eq 0 1

end SerreUniformityTheory.HeckeRelation
