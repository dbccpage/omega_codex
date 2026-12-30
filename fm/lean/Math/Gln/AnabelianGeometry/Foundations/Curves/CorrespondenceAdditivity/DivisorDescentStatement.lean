import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.VanishingOnForms
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.RegularityFromUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DivisorRationalPlusPrincipal : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (E : IntermediateField K Ω) (X : C.Dv), k0 K k Ω ≤ E → X ∈ RationallySpannedDivisors C E → X ∈ B.DegreeZeroDivisors Ω C.F →
    C.fl X ≤ k0 K k Ω → ∃ X₀ ∈ RationallySpannedDivisors C (k0 K k Ω), ∃ f ∈ C.FunctionSubfieldOver E, f ≠ 0 ∧ B.IsDivOf Ω C.F f (X - X₀)

namespace RationalDivisorMonotone

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem gl_mono {C : Cv K Ω} {L L' : IntermediateField K Ω} (h : L ≤ L') {X : C.Dv}
    (hX : X ∈ RationallySpannedDivisors C L) : X ∈ RationallySpannedDivisors C L' := by
  intro N
  have hN := hX N
  unfold Cv.IsSpannedOverSubfield at hN ⊢
  apply le_antisymm
  · conv_lhs => rw [hN]
    exact Submodule.span_mono fun x hx => ⟨hx.1, FormValueLinearity.functionsOver_mono₅ h hx.2⟩
  · rw [Submodule.span_le]; exact fun x hx => hx.1

end RationalDivisorMonotone

theorem vanishesOnRationalForms_of_divisorRationalPlusPrincipal (hAv0 : LocalEquationProperties) (hDe2 : DerivationStatementTwo) (hRg : LiftedDerivationRegular) (hXo : DivisorRationalPlusPrincipal) : VanishesOnRationalForms := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X hX hfl D δ γ had h hh hk
  have hE : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun c hc =>
    IntermediateField.subset_adjoin _ _ (Or.inl hc)
  obtain ⟨X₀, hX₀, f, hf, hf0, hdiv⟩ := hXo p K k Ω hp hU C hC _ X hE hX.1 hX.2 hfl
  have hX₀E := RationalDivisorMonotone.gl_mono hE hX₀
  obtain ⟨G, hG, -, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC (C'.ptF (k0 K k Ω) P)
  have hY : X - X₀ ∈ RationallySpannedDivisors C (C'.ptF (k0 K k Ω) P) :=
    (hG _).mp (G.sub_mem ((hG X).mpr hX.1) ((hG X₀).mpr hX₀E))
  obtain ⟨γ₀, hγ₀⟩ := hAv0.1 p K k Ω hp hU C hC (k0 K k Ω) X₀ hX₀
  have hγ₀E : IsLocalEquationFamilyOver C (C'.ptF (k0 K k Ω) P) X₀ γ₀ := fun V =>
    ⟨FormValueLinearity.functionsOver_mono₅ hE (hγ₀ V).1, (hγ₀ V).2⟩
  obtain ⟨γ₁, hγ₁⟩ := hAv0.1 p K k Ω hp hU C hC _ (X - X₀) hY
  have hDer := LiftedDerivationValues.derOn_pointField_of_fl hp hU hDe2 hC' Δ' hP had.1
  have hKp := hRg p K k Ω hp hU C hC Δ _ D δ hE hDer had.2.1 had.2.2.1
  have hsum := (hAv0.2.1 p K k Ω hp hU C hC Δ _ D δ 0 h X₀ hDer had.2.1 (zero_mem _) hKp hh
    hX₀E).2 (X - X₀) γ₀ γ₁ γ hY hγ₀E hγ₁ (by rw [add_sub_cancel]; exact had.2.2.2)
  rw [add_sub_cancel] at hsum
  have hc := hAv0.2.2.1 p K k Ω hp hU C hC Δ _ D δ 0 h (X - X₀) hDer had.2.1 (zero_mem _) hKp hh
    hY f hf hf0 hdiv γ₁ hγ₁
  have hrs0 : ∀ V : C.CurvePlace₂, Δ.rs V 0 = 0 := fun V => by
    have := residue_smul_add hp hU hC Δ V 1 0 0
    rw [one_smul, add_zero, one_mul] at this
    linear_combination (-1 : Ω) * this
  have hkill := DerivationKillsBaseField.kill hp hU hC Δ hE hDer had.2.1 had.2.2.1
  have h0 : Δ.av δ 0 X₀ γ₀ h = 0 := by
    unfold CoordinateDerivation₂.av
    refine Finset.sum_eq_zero fun V _ => ?_
    rw [hkill _ (hγ₀ V).1]
    simp [hrs0]
  rw [hsum, h0, hc, zero_add, zero_mul, zero_mul, hrs0, neg_zero]

end PadicSections.G.Mv
