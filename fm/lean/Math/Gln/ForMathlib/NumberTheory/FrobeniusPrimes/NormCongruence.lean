module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Gln.ForMathlib.NumberTheory.HeckeCharacters.TotallyPositive.Defs

@[expose] public section

open scoped NumberField
open NumberField

namespace Science.HeckeL

open NumberField.mixedEmbedding Science.HeckeCharacters

variable {K : Type*} [Field K] [NumberField K] {q : Ideal (𝓞 K)}

omit [NumberField K] in
theorem isTotallyPositive_iff {x : K} :
    IsTotallyPositive x ↔ ∀ w, 0 < (mixedEmbedding K x).1 w := by
  refine ⟨fun h w => by simpa using h _, fun h σ => ?_⟩
  have h1 : ComplexEmbedding.IsReal (Complex.ofRealHom.comp σ) := by
    rw [ComplexEmbedding.isReal_iff]; ext; simp
  have h2 := h ⟨InfinitePlace.mk (Complex.ofRealHom.comp σ), _, h1, rfl⟩
  rw [mixedEmbedding_apply_isReal] at h2
  refine h2.trans_eq (Complex.ofReal_injective ?_)
  rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal h1]
  rfl

end Science.HeckeL

namespace Science.FrobeniusPrimes

open HeckeCharacters

variable {K : Type*} [Field K] [NumberField K] {m : ℕ}

theorem norm_pos_of_isTotallyPositive {x : K} (hx : x ≠ 0) (h : IsTotallyPositive x) :
    0 < Algebra.norm ℚ x := by
  classical
  have h0 (φ : K →+* ℂ) : (‖φ x‖ : ℂ) ≠ 0 := by simpa using hx
  have h1 : ∏ φ : K →+* ℂ, φ x / ‖φ x‖ = 1 := by
    refine Finset.prod_involution (fun φ _ => ComplexEmbedding.conjugate φ) (fun φ _ => ?_)
      (fun φ _ h2 h3 => h2 ?_) (fun _ _ => Finset.mem_univ _) fun φ _ => star_star φ
    · have := h0 φ
      rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj, div_mul_div_comm,
        Complex.mul_conj', sq, div_self (mul_ne_zero this this)]
    · have h4 : ComplexEmbedding.IsReal φ := ComplexEmbedding.isReal_iff.2 h3
      rw [div_eq_one_iff_eq (h0 φ), ← h4.coe_embedding_apply x, Complex.norm_real,
        Real.norm_of_nonneg (h _).le]
  rw [Finset.prod_div_distrib, div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun φ _ => h0 φ),
    Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ (fun φ => φ x)
      (fun _ => by simp [RingHom.equivRatAlgHom_apply]),
    ← Algebra.norm_eq_prod_embeddings ℚ ℂ x, ← Complex.ofReal_prod, eq_ratCast,
    ← Complex.ofReal_ratCast, Complex.ofReal_inj] at h1
  rw [← Rat.cast_pos (K := ℝ), h1]
  exact Finset.prod_pos fun φ _ => by simpa using hx

theorem norm_cast_eq_one {α : 𝓞 K} (h : α - 1 ∈ Ideal.span {(m : 𝓞 K)}) :
    ((Algebra.norm ℤ α : ℤ) : ZMod m) = 1 := by
  classical
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.1 h
  obtain rfl : α = 1 + m • β := by rw [nsmul_eq_mul, mul_comm, hβ]; ring
  rw [Algebra.norm_eq_matrix_det (RingOfIntegers.basis K), ← eq_intCast (Int.castRingHom (ZMod m)),
    RingHom.map_det, map_add, map_one, map_nsmul, map_add, map_one, map_nsmul]
  have (A : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (Module.Free.ChooseBasisIndex ℤ (𝓞 K))
    (ZMod m)) : m • A = 0 := by
    ext i j
    simp
  rw [this, add_zero, Matrix.det_one]

end Science.FrobeniusPrimes

namespace Science.MennickeSymbols

open Matrix Ideal HeckeCharacters

variable {K : Type*} [Field K] [NumberField K]

private theorem norm_nonneg {x : 𝓞 K} (h : IsTotallyPositive (x : K)) : 0 ≤ Algebra.norm ℤ x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  · have := FrobeniusPrimes.norm_pos_of_isTotallyPositive (by simpa using h0) h
    rw [← Algebra.coe_norm_int] at this
    exact_mod_cast this.le

theorem absNorm_modEq {x a : 𝓞 K} (hx : IsTotallyPositive (x : K)) (ha : IsTotallyPositive (a : K)) {m : ℕ}
    (h : (m : 𝓞 K) ∣ x - a) :
    absNorm (span {x}) ≡ absNorm (span {a}) [MOD m] := by
  classical
  obtain ⟨y, hy⟩ := h
  rw [← ZMod.natCast_eq_natCast_iff, absNorm_span_singleton, absNorm_span_singleton, ← Int.cast_natCast,
    ← Int.cast_natCast (R := ZMod m) (Int.natAbs _), Int.natAbs_of_nonneg (norm_nonneg hx),
    Int.natAbs_of_nonneg (norm_nonneg ha)]
  let b := RingOfIntegers.basis K
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b, show x = a + (m : ℤ) • y by
    rw [zsmul_eq_mul, Int.cast_natCast]; linear_combination hy, map_add, map_smul, Int.cast_det, Int.cast_det]
  congr 1
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp

end Science.MennickeSymbols

namespace Science.FrobeniusPrimes

open HeckeCharacters

variable {K : Type*} [Field K] [NumberField K] {m : ℕ}

theorem absNorm_span_cast_eq_one {α : 𝓞 K} (_h0 : α ≠ 0) (h : α - 1 ∈ Ideal.span {(m : 𝓞 K)})
    (hp : IsTotallyPositive (α : K)) : ((Ideal.absNorm (Ideal.span {α}) : ℕ) : ZMod m) = 1 := by
  simpa [← ZMod.natCast_eq_natCast_iff] using
    MennickeSymbols.absNorm_modEq (a := 1) hp (fun σ => by simp) (Ideal.mem_span_singleton.1 h)

theorem isUnit_absNorm {a : Ideal (𝓞 K)} (h : IsCoprime a (Ideal.span {(m : 𝓞 K)})) :
    IsUnit ((Ideal.absNorm a : ℕ) : ZMod m) := by
  obtain ⟨x, hx, y, hy, e⟩ := Ideal.isCoprime_iff_exists.1 h
  have h1 := norm_cast_eq_one (α := x) (m := m)
    (by rw [show x - 1 = -y by rw [← e]; ring]; exact neg_mem hy)
  obtain ⟨c, hc⟩ := Ideal.absNorm_dvd_norm_of_mem hx
  rw [hc, Int.cast_mul, Int.cast_natCast] at h1
  exact IsUnit.of_mul_eq_one _ h1

end Science.FrobeniusPrimes
