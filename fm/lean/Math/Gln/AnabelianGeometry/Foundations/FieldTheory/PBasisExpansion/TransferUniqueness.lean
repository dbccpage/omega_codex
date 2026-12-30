import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.TransferExistence

noncomputable section

open Classical

namespace PadicSections.G.TransferUniqueness

open IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eq_zero_of_sum_pow_mul_eq_zero_transfer {p : ℕ} (hp : p.Prime) [CharP Ω p] (F E : IntermediateField K Ω)
    (hsep : ∀ c ∈ E, IsSeparable F c) {ι : Type} [Fintype ι] (b : ι → Ω) (hb : ∀ i, b i ∈ F)
    (hB2 : ∀ a : ι → Ω, (∀ i, a i ∈ F) → ∑ i, a i ^ p * b i = 0 → ∀ i, a i = 0)
    (a : ι → Ω) (ha : ∀ i, a i ∈ E) (h0 : ∑ i, a i ^ p * b i = 0) : ∀ i, a i = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := ⟨fun n => by
    rw [← map_eq_zero_iff (algebraMap F Ω) (algebraMap F Ω).injective, map_natCast]
    exact CharP.cast_eq_zero_iff Ω p n⟩
  have : ExpChar F p := ExpChar.prime hp
  let E' : IntermediateField F Ω := IntermediateField.adjoin F (Set.range a)
  have : Algebra.IsSeparable F E' := (isSeparable_adjoin_iff_isSeparable F _).2 (by
    rintro _ ⟨i, rfl⟩; exact hsep _ (ha i))
  have : FiniteDimensional F E' := finiteDimensional_adjoin (fun x hx => by
    obtain ⟨i, rfl⟩ := hx; exact (hsep _ (ha i)).isIntegral)
  let bE := Module.finBasis F E'
  have hli : LinearIndependent F (fun k => (bE k) ^ p ^ 1) :=
    bE.linearIndependent.map_pow_expChar_pow_of_isSeparable p 1
  have hmem : ∀ i, a i ∈ E' := fun i => subset_adjoin F _ ⟨i, rfl⟩
  set c : ι → Fin (Module.finrank F E') → F := fun i k => bE.repr ⟨a i, hmem i⟩ k
  have hai : ∀ i, a i = ∑ k, algebraMap F Ω (c i k) * (bE k : Ω) := by
    intro i
    have h1 := congrArg E'.val (bE.sum_repr ⟨a i, hmem i⟩)
    rw [map_sum] at h1
    simp only [Algebra.smul_def] at h1
    exact h1.symm
  have key : ∀ k, (∑ i, c i k ^ p * (⟨b i, hb i⟩ : F)) = 0 := by
    refine Fintype.linearIndependent_iff.mp hli _ ?_
    apply E'.val.injective
    rw [map_sum, map_zero]
    simp only [Algebra.smul_def, map_pow, pow_one, map_sum, map_mul]
    rw [← h0]
    simp_rw [hai, sum_pow_char, mul_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    show (E'.val (algebraMap F E' (c i k))) ^ p * E'.val (algebraMap F E' ⟨b i, hb i⟩) *
      (E'.val (bE k)) ^ p = _
    rw [AlgHom.commutes, AlgHom.commutes]
    simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_val]
    ring
  intro i
  rw [hai i]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hz := hB2 (fun i => algebraMap F Ω (c i k)) (fun i => (c i k).2) (by
    have := congrArg (algebraMap F Ω) (key k)
    simpa [map_sum, map_mul, map_pow] using this) i
  rw [hz, zero_mul]

theorem tr_holds : PadicSections.G.PBasisExpansionReduction.Tr := by
  intro p K Ω _ _ _ hp hc F E hFE hsep ι _ b hb hB1 hB2
  exact ⟨fun y hy => PadicSections.G.TransferExistence.tr_ex hp F E hFE b hB1 y hy (hsep y hy),
    fun a ha h0 => eq_zero_of_sum_pow_mul_eq_zero_transfer hp F E hsep b hb hB2 a ha h0⟩

end PadicSections.G.TransferUniqueness
