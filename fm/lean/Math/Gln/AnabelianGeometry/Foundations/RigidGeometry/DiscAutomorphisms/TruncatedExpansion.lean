import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.ParameterImage
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.CoefficientShift
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6D
variable {l : ℕ} [Fact l.Prime]

theorem padicComplex_norm_prime₁₀ : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have : (l : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] (l : ℚ_[l]) := by simp
  rw [this]
  exact (PadicComplex.norm_extends' l (l : ℚ_[l])).trans Padic.norm_p

theorem hasSum_ite_lt_sum_range {f : ℤ → ℂ_[l]} (hf : ∀ n < (0 : ℤ), f n = 0) (N : ℕ) :
    HasSum (fun n : ℤ => if n < N then f n else 0) (∑ k ∈ Finset.range N, f k) := by
  let s : Finset ℤ := (Finset.range N).map ⟨Nat.cast, Nat.cast_injective⟩
  have h : HasSum (fun n : ℤ => if n < N then f n else 0) (∑ n ∈ s, (if n < N then f n else 0)) := by
    refine hasSum_sum_of_ne_finset_zero (fun n hn => ?_)
    by_cases h1 : n < N
    · rw [if_pos h1]
      by_cases h0 : n < 0
      · exact hf n h0
      · exfalso; apply hn
        simp only [s, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨n.toNat, by omega, by omega⟩
    · rw [if_neg h1]
  convert h using 1
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  simp only [Function.Embedding.coeFn_mk]
  rw [if_pos (by have := Finset.mem_range.1 hk; omega)]

variable {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem exists_embedding_eq_coeff_expansion (a : F) (i : Fin (r + 1)) (n : ℤ) : ∃ d : Ω, b.j d = C.co (X.ex a) i n := by
  obtain ⟨k', hk'⟩ := (X.xp.2.2 a).2.1
  have hz := hk' i n
  haveI : FiniteDimensional ℚ_[l] k'.1 := k'.2
  have h1 : IsAlgebraic ℚ_[l] (⟨_, hz⟩ : k'.1) := (Algebra.IsIntegral.isIntegral (R := ℚ_[l]) _).isAlgebraic
  have h2 : IsAlgebraic ℚ_[l] (C.co (X.ex a) i n) := (IntermediateField.isAlgebraic_iff).1 h1
  obtain ⟨d, hd⟩ := (b.ok.2.2.2 _).2 h2
  exact ⟨d, hd⟩

theorem expansion_algebraMap (d : Ω) : X.ex (algebraMap Ω F d) = C.c (b.j d) := X.xp.1 d

end O6D

section O6D2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

def TruncatedExpansion₂ (d : ℕ → Ω) (ta : F) (N : ℕ) : F := ∑ n ∈ Finset.range N, algebraMap Ω F (d n) * ta ^ n

theorem coeff_expansion_truncatedExpansion (i : Fin (r + 1)) (ta : F) (hta : C.co (X.ex ta) i = Pi.single 1 1) (d : ℕ → Ω) (N : ℕ) (m : ℤ) :
    C.co (X.ex (TruncatedExpansion₂ d ta N)) i m = if 0 ≤ m ∧ m < N then b.j (d m.toNat) else 0 := by
  induction N with
  | zero =>
    simp only [TruncatedExpansion₂, Finset.range_zero, Finset.sum_empty, map_zero, Pi.zero_apply]
    rw [if_neg (by omega)]
  | succ N ih =>
    rw [TruncatedExpansion₂, Finset.sum_range_succ, ← TruncatedExpansion₂, map_add, map_add, Pi.add_apply, Pi.add_apply, ih, map_mul,
      map_pow, expansion_algebraMap, coeff_const_mul_substitution C.toLr, coeff_pow_eq_single C.toLr i hta]
    by_cases hm : m = N
    · subst hm
      rw [if_neg (by omega), if_pos (by omega), Pi.single_eq_same, mul_one, zero_add, Int.toNat_natCast]
    · rw [Pi.single_eq_of_ne hm, mul_zero, add_zero]
      split_ifs <;> first | rfl | omega

end O6D2

section O6D3
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem ne_zero_of_coeff_expansion_eq_single (i : Fin (r + 1)) {ta : F} (hta : C.co (X.ex ta) i = Pi.single 1 1) : ta ≠ 0 := by
  intro h
  have := congrFun hta 1
  rw [h, map_zero, map_zero] at this
  simp at this

theorem coeff_expansion_inv_eq_single (i : Fin (r + 1)) {ta : F} (hta : C.co (X.ex ta) i = Pi.single 1 1) :
    C.co (X.ex ta⁻¹) i = Pi.single (-1) 1 :=
  coeff_inv_eq_single_neg_one C.toLr i hta (by rw [← map_mul, mul_inv_cancel₀ (ne_zero_of_coeff_expansion_eq_single X i hta), map_one])

def ExpansionRemainder₂ (a ta : F) (d : ℕ → Ω) (N : ℕ) : F := ta⁻¹ ^ N * (a - TruncatedExpansion₂ d ta N)

theorem coeff_expansion_expansionRemainder (i : Fin (r + 1)) (ta : F) (hta : C.co (X.ex ta) i = Pi.single 1 1) (a : F)
    (ha : ∀ n < (0 : ℤ), C.co (X.ex a) i n = 0) (d : ℕ → Ω) (hd : ∀ n : ℕ, b.j (d n) = C.co (X.ex a) i n) (N : ℕ) (m : ℤ) :
    C.co (X.ex (ExpansionRemainder₂ a ta d N)) i m = if m < 0 then 0 else C.co (X.ex a) i (m + N) := by
  rw [ExpansionRemainder₂, map_mul, map_pow, coeff_parameterInv_pow_mul_shift C.toLr i (coeff_expansion_inv_eq_single X i hta), map_sub, map_sub, Pi.sub_apply, Pi.sub_apply,
    coeff_expansion_truncatedExpansion X i ta hta]
  by_cases hm : m < 0
  · rw [if_pos hm]
    by_cases h2 : 0 ≤ m + N
    · rw [if_pos ⟨h2, by omega⟩, hd, Int.toNat_of_nonneg h2, sub_self]
    · rw [if_neg (by omega), ha _ (by omega), sub_zero]
  · rw [if_neg hm, if_neg (by omega), sub_zero]

theorem eq_truncatedExpansion_add_pow_mul_remainder (ta : F) (hta0 : ta ≠ 0) (a : F) (d : ℕ → Ω) (N : ℕ) :
    a = TruncatedExpansion₂ d ta N + ta ^ N * ExpansionRemainder₂ a ta d N := by
  rw [ExpansionRemainder₂, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hta0, one_pow, one_mul]; ring

end O6D3
end PadicSections.G.LocalCurveModels
