import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.NormalizedPoisson

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem heckeFunctionalEquationCoeff_of_base_of_finiteness (hBase : Base) (hFin : FunctionFieldDivisorFiniteness) : HeckeFunctionalEquationCoeff := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv M ch hch hnt j
  obtain ⟨hFF, hW, hψ, hpi⟩ := hEnv
  obtain ⟨hu, hfd, -, h1, hd, hdeg0, hresc, -, -⟩ := hBase ka K hFF
  have hF := hFin ka K hFF
  have hres : ∀ V : B.HPlace ka K, Finite (PlaceResidueField ka K V) := fun V =>
    Nat.finite_of_card_ne_zero (by rw [(hresc V).2]; exact pow_ne_zero _ Nat.card_pos.ne')
  set f := HeckeConductorPlaces M ch with hf
  set q : PadicAlgCl l := (Nat.card ka : PadicAlgCl l) with hq
  have hq0 : q ≠ 0 := by rw [hq, Nat.cast_ne_zero]; exact Nat.card_pos.ne'
  have hq1 : q - 1 ≠ 0 := by
    rw [hq, sub_ne_zero, ← Nat.cast_one, Ne, Nat.cast_inj]
    exact (Finite.one_lt_card (α := ka)).ne'
  set n := cC g M ch - j with hn
  obtain ⟨S, hS⟩ := exists_isDivisorClassReps hdeg0 hF.2.1 n
  have hS' := isDivisorClassReps_image_sub hS (K0 + fD f)
  have hdegK : (K0 + fD f).deg - n = j := by
    rw [hn, divisor_add_deg, hW.2.1]; unfold cC; ring
  rw [hdegK] at hS'
  have hcB := card_sub_one_mul_finsum_effectiveDivisors (R := PadicAlgCl l) hu hd h1 hfd hdeg0 hF.1 hS f
    (fun E => ((ch (piE pi E) : (PadicAlgCl l)ˣ) : PadicAlgCl l))
  have hcA := card_sub_one_mul_finsum_effectiveDivisors (R := PadicAlgCl l) hu hd h1 hfd hdeg0 hF.1 hS' f
    (fun E => (((ch⁻¹) (piE pi E) : (PadicAlgCl l)ˣ) : PadicAlgCl l))
  rw [Finset.sum_image (fun D₁ _ D₂ _ h => by simpa using h)] at hcA
  have hcfB : cf pi (fun _ => (1 : PadicAlgCl l)) ch f n = ∑ᶠ (E : B.HDiv ka K)
      (_ : 0 ≤ E ∧ E.deg = n ∧ ∀ v ∈ f, E v = 0), ((ch (piE pi E) : (PadicAlgCl l)ˣ) : PadicAlgCl l) := by
    unfold cf; simp only [one_mul]
  have hcfA : cf pi (fun _ => (1 : PadicAlgCl l)) ch⁻¹ f j = ∑ᶠ (E : B.HDiv ka K)
      (_ : 0 ≤ E ∧ E.deg = j ∧ ∀ v ∈ f, E v = 0), (((ch⁻¹) (piE pi E) : (PadicAlgCl l)ˣ) : PadicAlgCl l) := by
    unfold cf; simp only [one_mul]
  have hper : ∀ D' ∈ S, HeckeGaussSum₂ ψ om pi K0 ch⁻¹ f *
        (∑ a ∈ exactOrderFunctions f (K0 + fD f - D'),
          (((ch⁻¹) (piE pi (chosenDivisor (ka := ka) a + (K0 + fD f - D'))) : (PadicAlgCl l)ˣ) : PadicAlgCl l)) +
        (if f = ∅ then 1 else 0) * ((ch (piE pi D') : (PadicAlgCl l)ˣ) : PadicAlgCl l) =
      q ^ (j + 1 - g) * ((∑ b ∈ exactOrderFunctions f D', ((ch (piE pi (chosenDivisor (ka := ka) b + D')) : (PadicAlgCl l)ˣ) : PadicAlgCl l)) +
        (if f = ∅ then 1 else 0) * ((ch (piE pi D') : (PadicAlgCl l)ˣ) : PadicAlgCl l)) := by
    intro D' hD'
    have h := poisson_identity_normalized hres hW hfd ψ hψ hch hpi hu hd D'
    have hdeg : (K0 + fD f - D').deg = j := by
      rw [divisor_sub_deg, hS.1 D' hD', ← hdegK]
    rw [hdeg] at h
    exact h
  have hsum := Finset.sum_congr rfl hper
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hz : (if f = ∅ then (1 : PadicAlgCl l) else 0) * ∑ D' ∈ S, ((ch (piE pi D') : (PadicAlgCl l)ˣ) : PadicAlgCl l) = 0 := by
    by_cases hf0 : f = ∅
    · rw [if_pos hf0, one_mul]
      obtain ⟨E, u, hE0, hU, hne⟩ := hnt
      have hu1 : ch u = 1 := hecke_eq_one_of_principalUnit_on_conductor hch u hU (fun v hv => by
        rw [← hf, hf0] at hv; exact absurd hv (Finset.notMem_empty v))
      rw [map_mul, hu1, mul_one] at hne
      exact sum_hecke_piE_classReps_eq_zero hch hf0 hpi hu hS hE0 hne
    · rw [if_neg hf0, zero_mul]
  rw [hz, add_zero, add_zero, ← hcA, ← hcB, ← hcfA, ← hcfB] at hsum
  rw [← hq] at hsum
  have key : (q - 1) * cf pi (fun _ => (1 : PadicAlgCl l)) ch f n =
      (q - 1) * (q ^ (g - 1 - j) * HeckeGaussSum₂ ψ om pi K0 ch⁻¹ f * cf pi (fun _ => (1 : PadicAlgCl l)) ch⁻¹ f j) := by
    have hqq : q ^ (g - 1 - j) * q ^ (j + 1 - g) = 1 := by
      rw [← zpow_add₀ hq0]; ring_nf; exact zpow_zero q
    calc (q - 1) * cf pi (fun _ => (1 : PadicAlgCl l)) ch f n
        = q ^ (g - 1 - j) * (q ^ (j + 1 - g) * ((q - 1) * cf pi (fun _ => (1 : PadicAlgCl l)) ch f n)) := by
          rw [← mul_assoc, hqq, one_mul]
      _ = _ := by rw [← hsum]; ring
  exact mul_left_cancel₀ hq1 key

end FunctionFieldLFunctionRoots
end G
end PadicSections
