import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Descent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LocalLiftIdentity : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K → ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (D : Ω → Ω) (δ : C.F → C.F) (x : C.F)
    (δ' : C'.F → C'.F) (x' : C'.F),
    IsPointFieldDegreeZeroDivisor k C P X → X ∈ RationallySpannedDivisors C (C'.ptF ⊥ P) → DerOn (⊥ : IntermediateField K Ω).toSubfield D →
    IsDerivationLiftToFunctions C ⊥ D δ → x ∈ C.FunctionSubfieldOver ⊥ → Δ.IsPolarPartOfDerivation ⊥ δ (Finsupp.single C.inf x) →
    IsDerivationLiftToFunctions C' ⊥ D δ' → x' ∈ C'.FunctionSubfieldOver ⊥ → Δ'.IsPolarPartOfDerivation ⊥ δ' (Finsupp.single C'.inf x') →
    IsForwardDifferentialMap k Δ Δ' P X A →
    ∀ h : Δ.FormsWithBoundedPoles 0, (h : C.F) ∈ C.FunctionSubfieldOver ⊥ → ∀ ζ : C'.CurvePlace₂ →₀ C'.F,
      PhR k p Δ Δ' P X (Finsupp.single C.inf (x * (h : C.F))) ζ →
      ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧
      ∃ F ∈ C'.FunctionSubfieldOver ⊥, ∀ (U : C'.CurvePlace₂) (s : Sp Ω) (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F)
        (rp' : C'.CurvePlace₂ → C'.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' → rp' P = U →
        C'.vl P ((ζ + Finsupp.single C'.inf (x' * ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F))) U - F) ∈ s.w

theorem regularLiftIdentity_of_local (hLoc : LocalLiftIdentity) (hAR : DerivationReductionStep) : RegularLiftIdentity := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK X A D δ x δ' x' hGX hXb hD hLf hx hKp
    hLf' hx' hKp' hA h hh ζ hζ
  obtain ⟨hAk, F, hF, hloc⟩ := hLoc p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK X A D δ x δ' x' hGX hXb hD
    hLf hx hKp hLf' hx' hKp' hA h hh ζ hζ
  refine ⟨F, fun V τ hτ => ?_⟩
  simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
  rw [V.1.valuation_le_one_iff]
  set G := (ζ + Finsupp.single C'.inf (x' * ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F))) V - F with hG
  have hGk : G ∈ C'.FunctionSubfieldOver (k0 K k Ω) := by
    refine sub_mem (add_mem (hζ.1 V) ?_) (FL_mono₂ C' bot_le hF)
    rw [Finsupp.single_apply]
    split_ifs
    · exact mul_mem (FL_mono₂ C' bot_le hx') hAk
    · exact zero_mem _
  have hreg : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 := ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.1 hP
  have haP : C'.vl P G ∈ C'.ptF (k0 K k Ω) P :=
    IntermediateField.subset_adjoin K _ (Or.inr ⟨G, hGk, hreg G hGk, rfl⟩)
  obtain ⟨g, hgk, hgV, hg⟩ := (hAR p K k Ω hp hU).2 C' hC' P V hP _ haP
    (fun s u' rd' rp' hs hR' hPV => hloc V s u' rd' rp' hs hR' hPV)
  have huniq := (((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).2.1 hP _ haP).1
  have : g = G := huniq.unique ⟨hgk, hg⟩ ⟨hGk, rfl⟩
  rw [← this]; exact hgV

end PadicSections.G.Mv
