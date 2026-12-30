import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.ClassFunctions
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Frobenius
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.VirtualCharacterRing
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Reduction

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace BrauerInductionSpan

theorem induced_nilpotent_mem_induced_span {G : Type} [Group G] [Finite G] (E : Subgroup G) (hE : Group.IsNilpotent E)
    (φ : E → ℂ) (hφ : IsVirtualCharacter₂ φ) : InIntegralNilpotentInducedSpan G (inducedClassFunction₂ E φ) :=
  ⟨1, fun _ => 1, fun _ => E, fun _ => φ, fun _ => isIntegral_one, fun _ => hE, fun _ => hφ,
    fun g => by simp⟩

theorem inIntegralNilpotentInducedSpan_sum₂ {G : Type} [Group G] [Finite G] {ι : Type} (s : Finset ι) (F : ι → G → ℂ)
    (h : ∀ i ∈ s, InIntegralNilpotentInducedSpan G (F i)) : InIntegralNilpotentInducedSpan G (fun g => ∑ i ∈ s, F i g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert induced_span_zero_mem G using 1
    funext g; simp
  | insert a s ha ih =>
    have := induced_span_add_mem G _ _ (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    convert this using 1
    funext g; simp [Finset.sum_insert ha]

theorem virtualCharacter_conj {G : Type} [Group G] (χ : G → ℂ) (hχ : IsVirtualCharacter₂ χ) (x g : G) :
    χ (x * g * x⁻¹) = χ g := by
  obtain ⟨a, b, ρ₁, ρ₂, h⟩ := hχ
  have key : ∀ {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ),
      ((ρ (x * g * x⁻¹)).1 : Matrix (Fin n) (Fin n) ℂ).trace = ((ρ g).1 : Matrix (Fin n) (Fin n) ℂ).trace := by
    intro n ρ
    have hCA : ((ρ x⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) * (ρ x).1 = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hCA, Matrix.one_mul]
  rw [h, h, key, key]

theorem virtual_char_mul_induced_mem_span {G : Type} [Group G] [Finite G] (χ : G → ℂ) (hχ : IsVirtualCharacter₂ χ) (E : Subgroup G)
    (hE : Group.IsNilpotent E) (φ : E → ℂ) (hφ : IsVirtualCharacter₂ φ) :
    InIntegralNilpotentInducedSpan G (fun g => χ g * inducedClassFunction₂ E φ g) := by
  have hv : IsVirtualCharacter₂ (fun h : E => χ h * φ h) :=
    ((virtualCharactersFormRing_holds E).2.1 _ _ (glue_vc_comp E.subtype χ hχ) hφ).2
  have := induced_nilpotent_mem_induced_span E hE _ hv
  convert this using 1
  funext g
  rw [frobeniusInductionFormula_holds G E χ φ (fun x g => virtualCharacter_conj χ hχ x g) g]

theorem induced_span_mul_mem_of_induction (hI : InductionPreservesVirtualCharacters) : InducedSpanMulClosed := by
  intro G _ _ f h hf hh
  obtain ⟨n, a, E, φ, ha, hE, hφ, hs⟩ := hf
  obtain ⟨m, b, F, ψ, hb, hF, hψ, ht⟩ := hh
  have hB : InIntegralNilpotentInducedSpan G (fun g => ∑ i, ∑ j, (a i * b j) *
      (inducedClassFunction₂ (E i) (φ i) g * inducedClassFunction₂ (F j) (ψ j) g)) :=
    inIntegralNilpotentInducedSpan_sum₂ Finset.univ (fun i g => ∑ j, (a i * b j) * (inducedClassFunction₂ (E i) (φ i) g * inducedClassFunction₂ (F j) (ψ j) g))
      (fun i _ => inIntegralNilpotentInducedSpan_sum₂ Finset.univ
        (fun j g => (a i * b j) * (inducedClassFunction₂ (E i) (φ i) g * inducedClassFunction₂ (F j) (ψ j) g))
        (fun j _ => induced_span_smul_mem G _ _ ((ha i).mul (hb j))
          (virtual_char_mul_induced_mem_span (inducedClassFunction₂ (E i) (φ i)) (hI G (E i) (φ i) (hφ i)) (F j) (hF j) (ψ j) (hψ j))))
  convert hB using 1
  funext g
  show f g * h g = _
  rw [hs g, ht g, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

end BrauerInductionSpan
end GreenBrauerCharacters
end G
end PadicSections
