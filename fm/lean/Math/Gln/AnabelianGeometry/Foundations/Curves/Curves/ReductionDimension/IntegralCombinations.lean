import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.ResidueOfSums

noncomputable section

universe u

namespace PadicSections
namespace K

open B V

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem exists_coeff_of_largest_valuation (O : ValuationSubring E) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c : ι → E) : ∃ i0 ∈ s, (c i0 = 0 → ∀ i ∈ s, c i = 0) ∧ ∀ i ∈ s, c i * (c i0)⁻¹ ∈ O := by
  obtain ⟨i0, hi0, hmax⟩ := s.exists_max_image (fun i => O.valuation (c i)) hs
  refine ⟨i0, hi0, fun h0 i hi => ?_, fun i hi => ?_⟩
  · have := hmax i hi
    rw [h0, map_zero] at this
    exact (Valuation.zero_iff _).1 (le_antisymm this zero_le')
  · by_cases h0 : c i0 = 0
    · rw [h0, inv_zero, mul_zero]; exact O.zero_mem
    · rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hmax i hi) zero_le'

theorem RDimB_key (G : GoodRed E O F Fb) {ι : Type} {b : ι → F} (hb : RDimCut_Good G b)
    (s : Finset ι) (d : ι → E) (hd : ∀ i ∈ s, d i ∈ O) {i0 : ι} (hi0 : i0 ∈ s) (h1 : d i0 = 1) :
    (∑ i ∈ s, d i • b i) ∈ G.A ∧ G.red (∑ i ∈ s, d i • b i) ≠ 0 := by
  have hm : ∀ i ∈ s, d i • b i ∈ G.A := fun i hi => goodRed_smul_mem G (hd i hi) (hb.1 i)
  refine ⟨sum_mem hm, fun h0 => ?_⟩
  rw [reduction_sum_of_mem G s _ hm] at h0
  have h2 : ∑ i ∈ s, ResidueOrZero₃ O (d i) • G.red (b i) = 0 := by
    rw [← h0]
    exact Finset.sum_congr rfl fun i hi => (reduction_smul_eq_residueOrZero_smul G (hd i hi) (hb.1 i)).symm
  have h3 := linearIndependent_iff'.1 hb.2 s (fun i => ResidueOrZero₃ O (d i)) h2 i0 hi0
  have h4 : (⟨d i0, hd i0 hi0⟩ : O) = 1 := Subtype.ext h1
  rw [residueOrZero_of_mem₂ (hd i0 hi0), h4, map_one] at h3
  exact one_ne_zero h3

theorem goodFamily_linearIndependent (G : GoodRed E O F Fb) {ι : Type} {b : ι → F} (hb : RDimCut_Good G b) :
    LinearIndependent E b := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  obtain ⟨i0, hi0, hz, hO⟩ := exists_coeff_of_largest_valuation O s ⟨i, hi⟩ g
  have hi0' : g i0 ≠ 0 := fun h => hne (hz h i hi)
  obtain ⟨-, hr⟩ := RDimB_key G hb s (fun j => g j * (g i0)⁻¹) hO hi0 (mul_inv_cancel₀ hi0')
  apply hr
  have : ∑ j ∈ s, (g j * (g i0)⁻¹) • b j = (g i0)⁻¹ • ∑ j ∈ s, g j • b j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
  rw [this, hg, smul_zero, reduction_zero]

theorem goodFamily_coeff_mem_of_sum_mem (G : GoodRed E O F Fb) {ι : Type} {b : ι → F} (hb : RDimCut_Good G b)
    (s : Finset ι) (c : ι → E) (hc : (∑ i ∈ s, c i • b i) ∈ G.A) : ∀ i ∈ s, c i ∈ O := by
  intro i hi
  by_contra hne
  obtain ⟨i0, hi0, hz, hO⟩ := exists_coeff_of_largest_valuation O s ⟨i, hi⟩ c
  have hi0' : c i0 ≠ 0 := fun h => hne (by rw [hz h i hi]; exact O.zero_mem)
  have hni : c i0 ∉ O := fun h => hne (by
    have := mul_mem (hO i hi) h
    rwa [mul_assoc, inv_mul_cancel₀ hi0', mul_one] at this)
  have hinv : (c i0)⁻¹ ∈ O := (O.mem_or_inv_mem (c i0)).resolve_left hni
  have hres : ResidueOrZero₃ O (c i0)⁻¹ = 0 := by
    rw [residueOrZero_of_mem₂ hinv, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    rcases ValuationSubring.valuation_lt_one_or_eq_one O ⟨_, hinv⟩ with h | h
    · exact h
    · exfalso; apply hni
      rw [← O.valuation_le_one_iff]
      have h' : O.valuation (c i0)⁻¹ = 1 := h
      rw [map_inv₀, inv_eq_one] at h'
      exact h'.le
  obtain ⟨-, hr⟩ := RDimB_key G hb s (fun j => c j * (c i0)⁻¹) hO hi0 (mul_inv_cancel₀ hi0')
  apply hr
  have : ∑ j ∈ s, (c j * (c i0)⁻¹) • b j = (c i0)⁻¹ • ∑ j ∈ s, c j • b j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
  rw [this, reduction_smul_eq_residueOrZero_smul G hinv hc, hres, zero_smul]

theorem reduction_sum_smul (G : GoodRed E O F Fb) {ι : Type*} {b : ι → F} (hb : ∀ i, b i ∈ G.A)
    (s : Finset ι) (c : ι → E) (hc : ∀ i ∈ s, c i ∈ O) :
    (∑ i ∈ s, c i • b i) ∈ G.A ∧
    G.red (∑ i ∈ s, c i • b i) = ∑ i ∈ s, ResidueOrZero₃ O (c i) • G.red (b i) := by
  have hm : ∀ i ∈ s, c i • b i ∈ G.A := fun i hi => goodRed_smul_mem G (hc i hi) (hb i)
  refine ⟨sum_mem hm, ?_⟩
  rw [reduction_sum_of_mem G s _ hm]
  exact Finset.sum_congr rfl fun i hi => reduction_smul_eq_residueOrZero_smul G (hc i hi) (hb i)

end K
end PadicSections
