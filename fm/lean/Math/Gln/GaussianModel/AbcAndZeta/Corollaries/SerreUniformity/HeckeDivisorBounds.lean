import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.AbelProblem.Zeros
import Gln.ForMathlib.Modular.Forms.Igusa
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.SupremumAgainstMean
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularForm Real Modular Finset
open LaurentSeries (PoleOrderLE)
open scoped MatrixGroups Manifold

namespace SerreUniformityTheory.HeckeRelation.HasHeckeDivisor

variable {p n : ℕ} [Fact p.Prime] {ψ : MatMod p} {F : HeckeRelation n ψ} {P : ℍ}
  {f : SL(2, ZMod p) → QSeriesFunction p} (hf : F.HasHeckeDivisor P f)
include hf

theorem series_smul_mem_coeffSubring {O : ValuationSubring ℂ} {s t : ℂ} (hs : s ∈ O)
    (hsj : s * jInvariant P ∈ O) (ht : t / p ∈ O) :
    ∀ g, (t ^ (103680 * F.N) • s ^ F.N • f g).series ∈ coeffSubring O.toSubring := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le F.normDegree_le
  have norm_eq : ∏ g, s ^ F.N • f g = algebraMap ℂ _ (s ^ k) * ∏ x ∈ F.heckeMatrices,
      (s • modularPolynomialFactor p x.2 P) ^ F.normExponent x.2 := by
    rw [prod_smul, prod_const, card_univ, hf.prod_eq, ← pow_mul', hk, add_comm, pow_add, mul_smul,
      Algebra.smul_def]
    simp only [smul_pow, prod_smul, prod_pow_eq_pow_sum, expectedNorm, normDegree]
  refine regularFunctions.smul_mem_coeffSubring_of_prod_mem
    ⟨s ^ F.N • f, Subalgebra.smul_mem _ hf.mem _⟩ F.N_pos
    (fun g => by simpa using (hf.poleOrderLE g).smul _) ht ?_
  simp only [Pi.smul_apply, norm_eq, map_mul, map_prod, map_pow, QSeriesFunction.series_algebraMap]
  exact mul_mem (pow_mem (single_mem_coeffSubring 0 hs) k) <|
    prod_mem fun x hx => pow_mem (smul_modularPolynomialFactor_mem (mem_sigma.1 hx).2 hs hsj) _

theorem norm_map_prod_le {σ : ℂ ≃+* ℂ} {τ z : ℍ} (hj : σ (jInvariant τ) = jInvariant z)
    (hz : 1 / 2 ≤ z.im) :
    ‖σ ((∏ g, f g) τ)‖ * ‖discriminant z‖ ^ (Fintype.card SL(2, ZMod p) * F.N) ≤
      exp (Fintype.card SL(2, ZMod p) *
        (F.N * (log⁺ ‖σ (jInvariant P)‖ + 104 + 28 * log p))) := by
  have p_pos := NeZero.pos p
  set J := log⁺ ‖σ (jInvariant P)‖
  set A := J + 104 + 28 * log p
  have large : 14 ≤ A := by linarith [(posLog_nonneg : 0 ≤ J), log_natCast_nonneg p]
  have exponent_le {m : ℕ} (pos : 0 < m) : J + 14 * log m + 104 ≤ A / p ^ 2 * (p ^ 2 + m) :=
    calc _ = A + 14 * log (m / p ^ 2) := by
          rw [log_div (by positivity) (by positivity), log_pow]
          ring
      _ ≤ A + A * (m / p ^ 2) := by grw [log_le_self (by positivity), large]
      _ = _ := by field
  calc _ ≤ ‖σ ((∏ g, f g) τ)‖ * ‖discriminant z‖ ^ F.normDegree := by
        grw [pow_le_pow_of_le_one (norm_nonneg _) (norm_discriminant_mem hz).2 F.normDegree_le]
    _ = ∏ x ∈ F.heckeMatrices,
          ‖σ (modularPolynomialFactor p x.2 P τ) * discriminant z‖ ^ F.normExponent x.2 := by
        simp [hf.prod_eq, expectedNorm, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, normDegree]
    _ ≤ ∏ x ∈ F.heckeMatrices, exp (A / p ^ 2 * (p ^ 2 + x.1)) ^ F.normExponent x.2 := by
        gcongr with x hx
        grw [← exponent_le (pos_of_mem_heckeReps (mem_sigma.1 hx).2)]
        exact norm_map_modularPolynomialFactor_mul_le (mem_sigma.1 hx).2 P hj hz
    _ = exp (A / p ^ 2 * (∑ x ∈ F.heckeMatrices, (p ^ 2 + x.1) * F.normExponent x.2 : ℕ)) := by
        simp only [Nat.cast_sum, mul_sum, exp_sum, ← exp_nat_mul]
        congr! 2
        push_cast
        ring
    _ ≤ _ := by
        grw [F.sum_mul_normExponent_le]
        simp [field]

theorem exists_isConjugate_norm_le (σ : ℂ ≃+* ℂ) : ∃ f' : SL(2, ZMod p) → QSeriesFunction p, ∀ g,
    (f g).IsConjugate σ (f' g) ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f' g z * discriminant z ^ F.N‖ ≤
      exp (F.N * (log⁺ ‖σ (jInvariant P)‖ + 10 ^ 14 * (1 + log p) ^ 2)) := by
  obtain ⟨f', hf', e, conj⟩ := regularFunctions.exists_isConjugate hf.mem σ
  let φ (g) := f' g * levelOneMonomial p 0 0 F.N
  have form : φ ∈ forms p SL(2, ZMod p) (6 * F.N : ℕ) := by
    simpa using! SetLike.mul_mem_graded (A := forms p _) (regularFunctions_le_weightZeroForms hf')
      (levelOneMonomial_mem_forms 0 0 F.N)
  have no_pole (g) : PoleOrderLE 0 (φ g).series := by
    obtain ⟨g, rfl⟩ := e.surjective g
    have pole : PoleOrderLE (F.N * p) (f' (e g)).series := conj g ▸ (hf.poleOrderLE g).map _
    simpa [φ, mul_comm (F.N : ℤ)] using
      pole.mul ((startsWith_levelOneMonomial p 0 0 F.N).poleOrderLE (A := -(p * F.N)))
  have norm_conj : (∏ g, f g).IsConjugate σ (∏ g, f' g) := by
    rw [← Equiv.prod_comp e f']
    simpa only [QSeriesFunction.IsConjugate, map_prod] using prod_congr rfl fun g _ => conj g
  let B := F.N * (log⁺ ‖σ (jInvariant P)‖ + 104 + 28 * log p)
  have mean (z : ℍ) (hz : 1 / 2 ≤ z.im) : ∏ g, ‖φ g z‖ ≤ exp B ^ Fintype.card SL(2, ZMod p) := by
    obtain ⟨τ, hτ⟩ : ∃ τ, σ (jInvariant τ) = jInvariant z :=
      σ.surjective.comp jInvariant_surjective _
    have value : σ ((∏ g, f g) τ) = ∏ g, f' g z := by
      simpa using norm_conj.map_apply
        (prod_apply_smul (regularFunctions_le_weightZeroForms hf.mem)) hτ
    simpa [φ, ↓value, prod_mul_distrib, pow_mul', exp_nat_mul _ (Fintype.card _)] using
      hf.norm_map_prod_le hτ hz
  refine ⟨fun g => f' (e g), fun g => ⟨conj g, fun z hz => ?_⟩⟩
  calc _ = ‖φ (e g) z‖ := by simp [φ]
    _ ≤ exp (B + (6 * F.N : ℕ) * (10 ^ 12 * (1 + log p) ^ 2)) :=
        norm_le_exp_of_prod_norm_le form no_pole (by simp [F.N_pos]) mean _ hz
    _ ≤ _ := by
        push_cast [B]
        rw [mul_comm (6 : ℝ), mul_assoc, ← mul_add]
        gcongr exp (_ * ?_)
        linarith [log_natCast_nonneg p, sq_nonneg (log p)]

end SerreUniformityTheory.HeckeRelation.HasHeckeDivisor
