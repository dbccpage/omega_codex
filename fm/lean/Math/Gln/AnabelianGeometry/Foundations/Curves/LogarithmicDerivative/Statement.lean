import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.LocalEquations
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LocalPlaceTerm {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    (δ : C.F → C.F) (x h : C.F) (V : C.CurvePlace₂) (γ : C.F) : Ω :=
  Δ.rs V ((δ γ - Finsupp.single C.inf x V * Δ.dr γ) / γ * h)

def ExistsFunctionOfOrder : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X : C.Dv), X ∈ RationallySpannedDivisors C L → ∀ V : C.CurvePlace₂,
    ∃ g ∈ C.FunctionSubfieldOver L, ∀ τ : C.F, B.IsUnif V τ → V.1.valuation g = V.1.valuation τ ^ (X V)

def LocalTermDependsOnOrder : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (x h : C.F),
    DerOn L.toSubfield D → IsDerivationLiftToFunctions C L D δ → x ∈ C.FunctionSubfieldOver L → Δ.IsPolarPartOfDerivation L δ (Finsupp.single C.inf x) →
    h ∈ Δ.FormsWithBoundedPoles 0 → ∀ (V : C.CurvePlace₂) (γ₁ γ₂ : C.F), γ₁ ∈ C.FunctionSubfieldOver L → γ₂ ∈ C.FunctionSubfieldOver L → γ₁ ≠ 0 → γ₂ ≠ 0 →
    V.1.valuation γ₁ = V.1.valuation γ₂ → LocalPlaceTerm Δ δ x h V γ₁ = LocalPlaceTerm Δ δ x h V γ₂

def LocalTermAdditive : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (x h : C.F),
    DerOn L.toSubfield D → IsDerivationLiftToFunctions C L D δ → x ∈ C.FunctionSubfieldOver L → Δ.IsPolarPartOfDerivation L δ (Finsupp.single C.inf x) →
    h ∈ Δ.FormsWithBoundedPoles 0 → ∀ (V : C.CurvePlace₂) (γ₁ γ₂ : C.F), γ₁ ∈ C.FunctionSubfieldOver L → γ₂ ∈ C.FunctionSubfieldOver L → γ₁ ≠ 0 → γ₂ ≠ 0 →
    LocalPlaceTerm Δ δ x h V (γ₁ * γ₂) = LocalPlaceTerm Δ δ x h V γ₁ + LocalPlaceTerm Δ δ x h V γ₂

theorem localEquationExistence_of_existsFunctionOfOrder (hE : ExistsFunctionOfOrder) : LocalEquationExistence₂ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L X hX
  choose g hg using hE p K k Ω hp hU C hC L X hX
  exact ⟨g, fun V => ⟨(hg V).1, (hg V).2⟩⟩

theorem localEquationTermAdditivity_of_localTerm (hT : LocalTermDependsOnOrder) (hM : LocalTermAdditive) : LocalEquationTermAdditivity := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D δ x h X hD hδ hx hK hh hX
  have : IsAlgClosed Ω := hU.2.2.1
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  have T := hT p K k Ω hp hU C hC Δ L D δ x h hD hδ hx hK hh
  have M := hM p K k Ω hp hU C hC Δ L D δ x h hD hδ hx hK hh
  have hne : ∀ (Y : C.Dv) (γ : C.CurvePlace₂ → C.F), IsLocalEquationFamilyOver C L Y γ → ∀ V, γ V ≠ 0 := by
    intro Y γ hγ V h0
    obtain ⟨t, ht⟩ := hun V
    have := (hγ V).2 t ht
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero V ht) this.symm
  have h1 : ∀ V, LocalPlaceTerm Δ δ x h V 1 = 0 := by
    intro V
    have := M V 1 1 (Subfield.one_mem _) (Subfield.one_mem _) one_ne_zero one_ne_zero
    rw [mul_one] at this
    linear_combination (-1 : Ω) * this
  have hunit : ∀ (Y : C.Dv) (γ : C.CurvePlace₂ → C.F), IsLocalEquationFamilyOver C L Y γ → ∀ V, Y V = 0 →
      LocalPlaceTerm Δ δ x h V (γ V) = 0 := by
    intro Y γ hγ V hV
    rw [T V (γ V) 1 (hγ V).1 (Subfield.one_mem _) (hne Y γ hγ V) one_ne_zero ?_, h1]
    obtain ⟨t, ht⟩ := hun V
    rw [(hγ V).2 t ht, hV, zpow_zero, map_one]
  have key : ∀ (Y : C.Dv) (γ : C.CurvePlace₂ → C.F), IsLocalEquationFamilyOver C L Y γ → ∀ S : Finset C.CurvePlace₂, Y.support ⊆ S →
      Δ.av δ x Y γ h = ∑ V ∈ S, LocalPlaceTerm Δ δ x h V (γ V) := by
    intro Y γ hγ S hS
    change ∑ V ∈ Y.support, LocalPlaceTerm Δ δ x h V (γ V) = _
    refine Finset.sum_subset hS (fun V _ hV => hunit Y γ hγ V ?_)
    simpa [Finsupp.mem_support_iff] using hV
  refine ⟨fun γ γ' hγ hγ' => ?_, fun X' γ γ' γ₂ _ hγ hγ' hγ₂ => ?_⟩
  · change ∑ V ∈ X.support, LocalPlaceTerm Δ δ x h V (γ V) =
      ∑ V ∈ X.support, LocalPlaceTerm Δ δ x h V (γ' V)
    refine Finset.sum_congr rfl (fun V _ => ?_)
    refine T V (γ V) (γ' V) (hγ V).1 (hγ' V).1 (hne _ _ hγ V) (hne _ _ hγ' V) ?_
    obtain ⟨t, ht⟩ := hun V
    rw [(hγ V).2 t ht, (hγ' V).2 t ht]
  · let S := X.support ∪ X'.support ∪ (X + X').support
    rw [key (X + X') γ₂ hγ₂ S (fun V hV => by simp only [S, Finset.mem_union]; tauto),
      key X γ hγ S (fun V hV => by simp only [S, Finset.mem_union]; tauto),
      key X' γ' hγ' S (fun V hV => by simp only [S, Finset.mem_union]; tauto),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun V _ => ?_)
    rw [← M V (γ V) (γ' V) (hγ V).1 (hγ' V).1 (hne _ _ hγ V) (hne _ _ hγ' V)]
    refine T V (γ₂ V) (γ V * γ' V) (hγ₂ V).1 (Subfield.mul_mem _ (hγ V).1 (hγ' V).1)
      (hne _ _ hγ₂ V) (mul_ne_zero (hne _ _ hγ V) (hne _ _ hγ' V)) ?_
    obtain ⟨t, ht⟩ := hun V
    rw [(hγ₂ V).2 t ht, map_mul, (hγ V).2 t ht, (hγ' V).2 t ht, Finsupp.add_apply,
      zpow_add₀ (B.Voc_unif_ne_zero V ht)]

end PadicSections.G.Mv
