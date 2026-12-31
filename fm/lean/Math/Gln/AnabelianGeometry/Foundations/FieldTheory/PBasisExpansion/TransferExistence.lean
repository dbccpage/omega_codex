import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.Reduction

noncomputable section

open Classical

namespace PadicSections.G.TransferExistence

open IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem tr_ex {p : ℕ} (hp : p.Prime) [CharP Ω p] (F E : IntermediateField K Ω) (hFE : F ≤ E)
    {ι : Type} [Fintype ι] (b : ι → Ω)
    (hB1 : ∀ y ∈ F, ∃ a : ι → Ω, (∀ i, a i ∈ F) ∧ y = ∑ i, a i ^ p * b i)
    (y : Ω) (hyE : y ∈ E) (hy : IsSeparable F y) :
    ∃ a : ι → Ω, (∀ i, a i ∈ E) ∧ y = ∑ i, a i ^ p * b i := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := ⟨fun n => by
    rw [← map_eq_zero_iff (algebraMap F Ω) (algebraMap F Ω).injective, map_natCast]
    exact CharP.cast_eq_zero_iff Ω p n⟩
  have : ExpChar F p := ExpChar.prime hp
  have h1 : y ∈ F⟮y ^ p⟯ := by
    rw [← adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F Ω hy p]
    exact mem_adjoin_simple_self F y
  have h2 : y ∈ Algebra.adjoin F {y ^ p} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (hy.isIntegral.pow p).isAlgebraic]
    exact h1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨f, hf⟩ := h2
  replace hf : Polynomial.aeval (y ^ p) f = y := hf
  rw [Polynomial.aeval_eq_sum_range] at hf
  choose A hA hAe using fun n : ℕ => hB1 ((f.coeff n : F) : Ω) (f.coeff n).2
  refine ⟨fun j => ∑ n ∈ Finset.range (f.natDegree + 1), A n j * y ^ n,
    fun j => sum_mem fun n _ => mul_mem (hFE (hA n j)) (pow_mem hyE _), ?_⟩
  conv_lhs => rw [← hf]
  simp_rw [sum_pow_char, mul_pow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hAe n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end PadicSections.G.TransferExistence
