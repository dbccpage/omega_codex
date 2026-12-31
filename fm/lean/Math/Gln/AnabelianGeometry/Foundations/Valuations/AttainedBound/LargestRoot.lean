import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.IndependentForms
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.RootValues
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.GaussValue

namespace PadicSections
namespace G

open MvPolynomial

theorem GrdNineARoot_holds : MonicFamilyExtremalRoot := by
  intro k₁ _ _ O s m b hm
  choose κ hκle hκgen using fun i => GrdNineARootGauss_exists O (b i)
  have hex : ∀ i : Fin m, ∃ α : k₁, α ^ (m - i) = κ i :=
    fun i => IsAlgClosed.exists_pow_nat_eq (κ i) (by omega)
  choose α hα using hex
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_max_image (fun i => O.valuation (α i))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨y, hyO, hyv⟩ := hκgen i₀
  obtain ⟨ρ, hρ, hρv⟩ := GrdNineARootVal_lower O (fun i => eval y (b i)) i₀
  refine ⟨y, hyO, ρ, hρ, ?_⟩
  intro y' hy' ρ' hρ'
  have hup := GrdNineARootVal_upper O (fun i => eval y' (b i)) (α i₀) (fun i => by
    calc O.valuation (eval y' (b i)) ≤ O.valuation (κ i) := hκle i y' hy'
      _ = O.valuation (α i) ^ (m - i) := by rw [← hα i, map_pow]
      _ ≤ O.valuation (α i₀) ^ (m - i) := pow_le_pow_left₀ zero_le (hi₀ i (Finset.mem_univ _)) _)
    ρ' hρ'
  have hlow : O.valuation (α i₀) ≤ O.valuation ρ := by
    have h1 : O.valuation (α i₀) ^ (m - i₀) ≤ O.valuation ρ ^ (m - i₀) := by
      rw [← map_pow, hα, ← hyv]; exact hρv
    exact le_of_pow_le_pow_left₀ (by omega) zero_le h1
  exact hup.trans hlow

end G
end PadicSections
