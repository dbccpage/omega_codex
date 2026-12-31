import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Defs
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Multiplicativity
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem ul_padicComplex (l : ℕ) [Fact l.Prime] : IsCompleteUltrametricRing ℂ_[l] := ⟨inferInstance, inferInstance, by simp⟩

theorem expansionMultiplicative_isAwayFromConstantTerms (h0 : L0) : ExpansionMultiplicative := by
  intro l _ Ω κ F _ _ _ _ b M k τ _ r X a a' ha ha' j n
  obtain ⟨N, hN⟩ := ha
  obtain ⟨N', hN'⟩ := ha'
  have hs := hasSum_expansion_mul h0 (ul_padicComplex l) X a a' j n
  have hz : ∀ i ∉ Finset.Icc (-(N : ℤ)) (n + N'), X.e a j i * X.e a' j (n - i) = 0 := by
    intro i hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    rcases hi with h1 | h1
    · rw [hN j i h1, zero_mul]
    · rw [hN' j (n - i) (by omega), mul_zero]
  rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (-(N : ℤ)) (n + N'))]
  · exact hs.unique (hasSum_sum_of_ne_finset_zero hz)
  · intro i hi
    by_contra hc
    exact hi (hz i hc)
end PadicSections.G.LocalCurveModels
