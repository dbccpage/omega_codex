import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.RegularSubspace
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import Gln.AnabelianGeometry.Foundations.Curves.LeadingTerms.SumsAndProducts

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SpecializationVanishing

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def IsQuadraticSectionValue (C : Cv K Ω) (L0 : IntermediateField K Ω) (E : C.Dv) (P₁ P₂ : C.CurvePlace₂) (ks : C.F → Ω) {X : Type}
    (γ : X → Ω) : Prop :=
  ∃ q ∈ B.LSp (2 • E), q ∈ C.FunctionSubfieldOver L0 ∧ q ∈ P₂.1 ∧ ks q = 0 ∧ ∀ (x : X) (s : Sp Ω),
    s.IsSpecializationOver (C.ptF L0 P₂) → PlaceSpecializesTo C L0 s P₁ P₂ → s.SpecializesTo₂ (γ x) (C.vl P₂ q)

theorem to_self_of_mem {C : Cv K Ω} {L0 : IntermediateField K Ω} {P₂ : C.CurvePlace₂} {s : Sp Ω}
    (hs : s.IsSpecializationOver (C.ptF L0 P₂)) {c : Ω} (hc : c ∈ L0) : s.SpecializesTo₂ c c :=
  hs c (IntermediateField.subset_adjoin K _ (Or.inl hc))

theorem algebraMap_mem_rationalFunctions (C : Cv K Ω) (L0 : IntermediateField K Ω) {c : Ω} (hc : c ∈ L0) :
    algebraMap Ω C.F c ∈ C.FunctionSubfieldOver L0 :=
  Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)

theorem to_zero (s : Sp Ω) : s.SpecializesTo₂ 0 0 := ⟨s.w.zero_mem, map_zero _⟩

def PqS [IsAlgClosed Ω] (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (L0 : IntermediateField K Ω) (E : C.Dv)
    (P₁ P₂ : C.CurvePlace₂) (ks : C.F → Ω) (X : Type)
    (hka : ∀ q ∈ B.LSp (2 • E), ∀ q' ∈ B.LSp (2 • E), ks (q + q') = ks q + ks q')
    (hks : ∀ (c : Ω), ∀ q ∈ B.LSp (2 • E), ks (c • q) = c * ks q) : Submodule L0 (X → Ω) where
  carrier := {γ | IsQuadraticSectionValue C L0 E P₁ P₂ ks γ}
  add_mem' := by
    rintro γ γ' ⟨q, hq, hqF, hqV, hq0, hγ⟩ ⟨q', hq', hqF', hqV', hq0', hγ'⟩
    refine ⟨q + q', add_mem hq hq', add_mem hqF hqF', add_mem hqV hqV', by rw [hka q hq q' hq', hq0, hq0', add_zero],
      fun x s h1 h2 => ?_⟩
    rw [PlaceValueLinearity.value_add₂ C hF P₂ q q' hqV hqV']
    exact SpecializationSumProduct.to_add (hγ x s h1 h2) (hγ' x s h1 h2)
  zero_mem' := by
    have h00 : ks 0 = 0 := by
      have e := hka 0 (zero_mem _) 0 (zero_mem _)
      rw [add_zero] at e
      exact left_eq_add.mp e
    refine ⟨0, zero_mem _, zero_mem _, zero_mem _, h00, fun x s _ _ => ?_⟩
    have : C.vl P₂ 0 = 0 := by simpa using PlaceValueLinearity.value_algebraMap₃ C P₂ 0
    rw [this]; exact to_zero s
  smul_mem' := by
    rintro c γ ⟨q, hq, hqF, hqV, hq0, hγ⟩
    refine ⟨(c : Ω) • q, Submodule.smul_mem _ _ hq, ?_, ?_, by rw [hks _ q hq, hq0, mul_zero],
      fun x s h1 h2 => ?_⟩
    · rw [Algebra.smul_def]; exact mul_mem (algebraMap_mem_rationalFunctions C L0 c.2) hqF
    · rw [Algebra.smul_def]; exact mul_mem (P₂.2.1 _) hqV
    · rw [PlaceValueLinearity.value_smul₂ C hF P₂ _ q hqV]
      exact SpecializationSumProduct.to_mul (to_self_of_mem h1 c.2) (hγ x s h1 h2)

end SpecializationVanishing

end PadicSections.G.Mv
