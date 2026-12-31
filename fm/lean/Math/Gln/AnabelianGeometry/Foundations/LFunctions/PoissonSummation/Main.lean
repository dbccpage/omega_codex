import Gln.AnabelianGeometry.Foundations.LFunctions.PoissonSummation.NormalisedIdentity
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem heckeFunctionalEquation_holds : HeckeFunctionalEquation := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv f ch hP hf0 j
  obtain ⟨hFF, hW, hψ, hpi⟩ := hEnv
  obtain ⟨hu, hfd, -, h1, hd, hdeg0, hresc, -, -⟩ := FunctionFieldLFunctionRoots.base_holds ka K hFF
  have hF := FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hFF
  have hres : ∀ V : B.HPlace ka K, Finite (PlaceResidueField ka K V) := fun V =>
    Nat.finite_of_card_ne_zero (by rw [(hresc V).2]; exact pow_ne_zero _ Nat.card_pos.ne')
  set q : EllAdicAlgClosure l := (Nat.card ka : EllAdicAlgClosure l) with hq
  have hq0 : q ≠ 0 := by rw [hq, Nat.cast_ne_zero]; exact Nat.card_pos.ne'
  have hq1 : q - 1 ≠ 0 := by
    rw [hq, sub_ne_zero, ← Nat.cast_one, Ne, Nat.cast_inj]
    exact (Finite.one_lt_card (α := ka)).ne'
  set n := 2 * g - 2 + f.deg - j with hn
  obtain ⟨S, hS⟩ := exists_isDivisorClassReps hdeg0 hF.2.1 n
  have hS' := isDivisorClassReps_image_sub hS (K0 + f)
  have hdegK : (K0 + f).deg - n = j := by
    rw [hn, divisor_add_deg, hW.2.1]; ring
  rw [hdegK] at hS'
  have hcB := card_sub_one_mul_finsum_effectiveDivisors (R := EllAdicAlgClosure l) hu hd h1 hfd hdeg0 hF.1 hS f.support
    (fun E => ((ch (piE pi E) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l))
  have hcA := card_sub_one_mul_finsum_effectiveDivisors (R := EllAdicAlgClosure l) hu hd h1 hfd hdeg0 hF.1 hS' f.support
    (fun E => (((ch⁻¹) (piE pi E) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l))
  rw [Finset.sum_image (fun D₁ _ D₂ _ h => by simpa using h)] at hcA
  have hcfB : cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch f.support n = ∑ᶠ (E : B.HDiv ka K)
      (_ : 0 ≤ E ∧ E.deg = n ∧ ∀ v ∈ f.support, E v = 0), ((ch (piE pi E) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) := by
    unfold cf; simp only [one_mul]
  have hcfA : cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch⁻¹ f.support j = ∑ᶠ (E : B.HDiv ka K)
      (_ : 0 ≤ E ∧ E.deg = j ∧ ∀ v ∈ f.support, E v = 0), (((ch⁻¹) (piE pi E) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) := by
    unfold cf; simp only [one_mul]
  have hper : ∀ D' ∈ S, GsD ψ om pi K0 ch⁻¹ f *
        (∑ a ∈ exactOrderFunctions f.support (K0 + f - D'),
          (((ch⁻¹) (piE pi (chosenDivisor (ka := ka) a + (K0 + f - D'))) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l)) =
      q ^ (j + 1 - g) * ∑ b ∈ exactOrderFunctions f.support D', ((ch (piE pi (chosenDivisor (ka := ka) b + D')) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) := by
    intro D' hD'
    have h := gaussSum_mul_sum_exactOrderFunctions hW hfd ψ hψ hpi hres hd hf0 hP D'
    have hdeg : (K0 + f - D').deg = j := by
      rw [divisor_sub_deg, hS.1 D' hD', ← hdegK]
    rw [hdeg] at h
    exact h
  have hsum := Finset.sum_congr rfl hper
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [← hcA, ← hcB, ← hcfA, ← hcfB] at hsum
  have key : (q - 1) * cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch f.support n =
      (q - 1) * (q ^ (g - 1 - j) * GsD ψ om pi K0 ch⁻¹ f * cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch⁻¹ f.support j) := by
    have hqq : q ^ (g - 1 - j) * q ^ (j + 1 - g) = 1 := by
      rw [← zpow_add₀ hq0]; ring_nf; exact zpow_zero q
    calc (q - 1) * cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch f.support n
        = q ^ (g - 1 - j) * (q ^ (j + 1 - g) * ((q - 1) * cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch f.support n)) := by
          rw [← mul_assoc, hqq, one_mul]
      _ = _ := by rw [← hsum]; ring
  exact mul_left_cancel₀ hq1 key

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
