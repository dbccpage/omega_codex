import Gln.ForMathlib.Modular.Forms.Hecke
import Gln.ForMathlib.NumberField.Galois.RootsOfUnity
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Finset
open LaurentSeries (mapRingHom coeff_mapRingHom)
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

namespace Modular

open arithmeticModularFunctions

variable {N l : ℕ} [NeZero N] {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} {τ : ℍ}
  {f : MatMod N → ℍ → ℂ}

theorem valuation_sub_le_of_mk_eq {a b c : O}
    (eq : Ideal.Quotient.mk (Ideal.span {c}) a = Ideal.Quotient.mk _ b) :
    O.valuation (a - b : O) ≤ O.valuation c :=
  O.dvd_iff_valuation_le.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 eq))

theorem valuation_coeff_pow_sub_frobenius_le (hl : l.Prime) (hlO : O.valuation l < 1)
    (hσ : cyclotomicExponent N σ = l) {φ : ℂ⸨X⸩} (hφ : φ ∈ coeffSubring (cyclotomicIntegers N))
    (n : ℤ) : O.valuation ((φ ^ l).coeff n - if (l : ℤ) ∣ n then σ (φ.coeff (n / l)) else 0) ≤
      O.valuation l := by
  have := Fact.mk hl
  have := CharP.quotient O l fun unit => hlO.ne ((O.valuation_eq_one_iff l).1 unit)
  let π := Ideal.Quotient.mk (Ideal.span {(l : O)})
  let ζ : O := ⟨_, cyclotomicIntegers_le O (stdAddChar_mem_cyclotomicIntegers (N := N) 1)⟩
  obtain ⟨P, hP⟩ := Algebra.adjoin_mem_exists_aeval ℤ ζ.1 (a := φ.coeff (n / l))
    (by simpa [Algebra.adjoin_int] using! hφ (n / l))
  have comm {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (x : A) :
      ρ (P.aeval x) = P.aeval (ρ x) := (P.aeval_algHom_apply ρ.toIntAlgHom x).symm
  obtain ⟨ψ, rfl⟩ :=
    LaurentSeries.exists_mapRingHom_subtype_eq fun k => cyclotomicIntegers_le O (hφ k)
  have lift (x : O) : (P.aeval x : O) = P.aeval x.1 := comm O.subtype x
  have coeff_eq : ψ.coeff (n / l) = P.aeval ζ := Subtype.ext (hP.symm.trans (lift ζ).symm)
  have conj : σ (ψ.coeff (n / l)) = (P.aeval (ζ ^ l) : O) := by
    simpa [coeff_eq, lift, ζ, map_stdAddChar, hσ, ← AddChar.map_nsmul_eq_pow] using
      comm σ.toRingHom ζ
  have reduction : π ((ψ ^ l).coeff n) = π (if (l : ℤ) ∣ n then P.aeval (ζ ^ l) else 0) :=
    calc π ((ψ ^ l).coeff n) = (mapRingHom π ψ ^ l).coeff n := by
          rw [← map_pow, coeff_mapRingHom]
      _ = if (l : ℤ) ∣ n then frobenius _ l (π (ψ.coeff (n / l))) else 0 :=
          LaurentSeries.coeff_pow_char hl _ n
      _ = _ := by rw [coeff_eq, apply_ite π, map_zero, comm, comm, comm, frobenius_def, map_pow]
  simpa [← map_pow, apply_ite Subtype.val, conj] using valuation_sub_le_of_mk_eq reduction

theorem valuation_sum_sub_sum_pow_le (hl : l.Prime) (hlO : O.valuation l < 1) {ι : Type*}
    [Fintype ι] {a : ι → ℂ} (mem : ∀ i, a i ∈ O) {t : ℚ} (sum_eq : t = ∑ i, a i) :
    O.valuation (∑ i, a i - ∑ i, a i ^ l) ≤ O.valuation l := by
  lift a to ι → O using mem
  have := Fact.mk hl
  have := CharP.quotient O l fun unit => hlO.ne ((O.valuation_eq_one_iff l).1 unit)
  let π := Ideal.Quotient.mk (Ideal.span {(l : O)})
  let φ := (frobenius _ l).comp π
  have mul_eq : (∑ i, a i) * t.den = t.num := Subtype.ext (by simp [← sum_eq, Rat.cast_def])
  have unit : IsUnit (t.den : O) :=
    (t.isCoprime_num_den.intCast (R := O)).isUnit_of_dvd' (by simp [← mul_eq]) (by simp)
  have solves (ρ : O →+* O ⧸ Ideal.span {(l : O)}) : ρ (∑ i, a i) * π t.den = t.num := by
    simpa only [map_mul, map_natCast, map_intCast] using congr(ρ $mul_eq)
  have fixed : φ (∑ i, a i) = π (∑ i, a i) :=
    (unit.map π).mul_right_cancel (by rw [solves, solves])
  simpa using valuation_sub_le_of_mk_eq (a := ∑ i, a i) (b := ∑ i, a i ^ l) (c := l)
    (by simpa [φ, frobenius_def] using fixed.symm)

theorem valuation_apply_le_of_coeff_le {f} (hf : f ∈ weightZeroForms N (MatMod N))
    {c : ℂ} (hc : c ≠ 0)
    (le : ∀ i n, O.valuation ((f i).series.coeff n) ≤ O.valuation c) (hj : jInvariant τ ∈ O)
    (i) : O.valuation (f i τ) ≤ O.valuation c := by
  have mem_iff {x} : c⁻¹ * x ∈ O ↔ O.valuation x ≤ O.valuation c := by
    simp [← O.valuation_le_one_iff, inv_mul_le_one₀, zero_lt_iff, hc]
  exact mem_iff.1 <| apply_mem_of_mem_modularFunctions (coe_mem_modularFunctions
    (Subalgebra.smul_mem _ hf c⁻¹) (fun i n => by simpa using mem_iff.2 (le i n)) dvd_rfl i) hj

theorem valuation_pow_sub_heckeSum_le (hl : l.Prime) (hlO : O.valuation l < 1)
    (hN : O.valuation N = 1) (hj : jInvariant τ ∈ O) (Y : MatMod N)
    (hf : f ∈ arithmeticModularFunctions N) :
    O.valuation
    (f Y τ ^ l - ∑ B ∈ heckeReps l, f (reduce N B * Y) (moebiusAct B τ)) ≤ O.valuation l := by
  have coprime : l.Coprime N :=
    hl.coprime_iff_not_dvd.2 ((O.valuation.map_natCast_eq_one_iff hl hlO).1 hN)
  obtain ⟨σ, hσ⟩ := (isPrimitiveRoot_stdAddChar N).exists_algEquiv_apply_eq_pow
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)) coprime
  have exponent : cyclotomicExponent N σ = l := cyclotomicExponent_eq hσ
  obtain ⟨f, hf, rfl⟩ := hf
  let φ := QSeriesFunction.series ∘ f
  obtain ⟨η, hη, η_apply, -, coeff_η⟩ := exists_heckeOperator (w := 0) hf hl.pos
  have diagonal (Y n) : heckeCoeff 1 l φ n Y = σ ((φ Y).coeff n) := by
    simpa [φ, heckeCoeff_eq hf.mem_forms, exponent, -cons_mul] using
      congr(($(hf.isConjugate σ Y)).coeff n).symm
  let rest (Y) (n : ℤ) :=
    ∑ b, (φ (!![1, b; 0, (l : ZMod N)] * Y)).coeff (l * n) * stdAddChar (b * n : ZMod N)
  have η_eq (Y n) : (η Y).series.coeff n =
      (if (l : ℤ) ∣ n then σ ((φ Y).coeff (n / l)) else 0) + l / N * rest Y n := by
    rw [coeff_η, sum_filter, Nat.sum_divisorsAntidiagonal fun k a =>
      if (k : ℤ) ∣ n then (k : ℂ) ^ (2 * 0) * heckeCoeff a k φ (n / k) Y else 0, hl.sum_divisors]
    simp [hl.pos, diagonal, heckeCoeff.eq_1 l, rest, -cons_mul]
  have rest_le (Y n) : O.valuation (rest Y n) ≤ 1 := (O.valuation_le_one_iff _).2 <|
    sum_mem fun b _ => mul_mem (hf.mem_coeffSubring_valuationSubring O _ _)
      (cyclotomicIntegers_le O (stdAddChar_mem_cyclotomicIntegers _))
  have coeff_le (Y) (n : ℤ) :
      O.valuation ((φ Y ^ l).coeff n - (η Y).series.coeff n) ≤ O.valuation l := by
    rw [η_eq, ← sub_sub]
    refine O.valuation.map_sub_le
      (valuation_coeff_pow_sub_frobenius_le hl hlO exponent (hf.mem_coeffSubring Y) n) ?_
    grw [map_mul, map_div₀, hN, rest_le, div_one, mul_one]
  simpa [η_apply, heckeOperator, slash] using valuation_apply_le_of_coeff_le (f := f ^ l - η)
    (sub_mem (Subalgebra.pow_mem _ hf.mem_forms l) hη.mem_forms) (mod_cast hl.ne_zero)
    (by simpa using! coeff_le) hj Y

end Modular
