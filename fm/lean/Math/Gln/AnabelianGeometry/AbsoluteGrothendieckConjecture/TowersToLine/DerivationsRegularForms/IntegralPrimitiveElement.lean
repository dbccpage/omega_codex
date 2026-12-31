import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.IntegralGenerator.Part03

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial
noncomputable section

variable {CC : Type} [NormedField CC] [CharZero CC] (K : Subfield CC)

theorem exists_integral_primitive_element₂ (p : ℕ) [Fact p.Prime] (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (H0 : Subfield CC) (hH0 : H0 ≤ K)
    (S : Finset CC) (hS : ∀ s ∈ S, isAlgebraicOverSubfield H0 s) :
    ∃ (x0 : CC) (F : CC[X]), GaussFieldAbelConverse.GenOver K (Subfield.closure ((K : Set CC) ∪ {x0})) x0 F ∧
      isAlgebraicOverSubfield H0 x0 ∧ (∀ s ∈ S, s ∈ Subfield.closure ((H0 : Set CC) ∪ {x0})) ∧
      x0 ∈ Subfield.closure ((H0 : Set CC) ∪ (S : Set CC)) := by
  classical
  set E := IntermediateField.adjoin H0 (S : Set CC) with hE
  have : FiniteDimensional H0 E :=
    IntermediateField.finiteDimensional_adjoin fun s hs => isIntegral_of_isAlgebraicOverSubfield H0 (hS s hs)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element H0 E
  have hα' : IntermediateField.adjoin H0 {(α : CC)} = E := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congr_arg IntermediateField.lift hα
  set a : CC := (α : CC)
  have haH : IsIntegral H0 a := (Algebra.IsIntegral.isIntegral (R := H0) α).map (IsScalarTower.toAlgHom H0 E CC)
  have haK : IsIntegral K a := isIntegral_of_isAlgebraicOverSubfield K (isAlgebraicOverSubfield_mono K hH0 (isAlgebraicOverSubfield_of_isIntegral H0 haH))
  obtain ⟨x0, F, hL, -, N, hx0⟩ := exists_integral_generator_prime_pow_mul K p hp haK
  have hc : algebraMap H0 CC ((p : H0) ^ N) = (p : CC) ^ N := by rw [map_pow, map_natCast]
  have hc0 : ((p : H0) ^ N) ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap H0 CC) h0
    rw [hc, map_zero] at h1
    exact (pow_ne_zero N (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) h1
  have hx0' : x0 = algebraMap H0 CC ((p : H0) ^ N) * a := by rw [hc, hx0]
  have hadj : IntermediateField.adjoin H0 {x0} = E := by rw [hx0', adjoin_algebraMap_mul_eq H0 _ hc0, hα']
  refine ⟨x0, F, hL, ?_, fun s hs => ?_, ?_⟩
  · rw [hx0']
    exact isAlgebraicOverSubfield_of_isIntegral H0 (IsIntegral.mul isIntegral_algebraMap haH)
  · apply mem_subfield_closure_of_mem_adjoin H0
    rw [hadj]
    exact IntermediateField.subset_adjoin H0 _ hs
  · apply mem_subfield_closure_of_mem_adjoin H0
    have hm := IntermediateField.mem_adjoin_simple_self H0 x0
    rw [hadj] at hm
    exact hm

end
end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
