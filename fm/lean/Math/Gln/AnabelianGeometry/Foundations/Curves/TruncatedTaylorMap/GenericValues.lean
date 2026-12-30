import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TruncatedTaylorMap.OnePoint
import Gln.AnabelianGeometry.Foundations.Curves.TruncatedTaylorMap.LinearlyDisjointGluing
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.RootRationality
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Part02
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem mem_valuationSubring_genericPoint (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (i : Fin C.g) :
    ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ (P i).1 := by
  intro f hf
  have h1 := (((hGv p K k Ω hp hU C hC _).2 (P i)).1).mp (hP i)
  exact h1 f (functionsOver_le_of_le C le_sup_left hf)

theorem eq_of_value_genericPoint_eq (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (i : Fin C.g) (f f' : C.F)
    (hf : f ∈ C.FunctionSubfieldOver (k0 K k Ω)) (hf' : f' ∈ C.FunctionSubfieldOver (k0 K k Ω)) (h : C.vl (P i) f = C.vl (P i) f') :
    f = f' := by
  have hreg := mem_valuationSubring_genericPoint hGv hp hU hC P hP i
  have hGp : C.IsGenericPointOver (k0 K k Ω) (P i) := (((hGv p K k Ω hp hU C hC _).2 (P i)).1).mpr hreg
  have hmem : C.vl (P i) f ∈ C.ptF (k0 K k Ω) (P i) :=
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨f, hf, hreg f hf, rfl⟩)
  obtain ⟨-, huniq, -⟩ := (hGv p K k Ω hp hU C hC _).2 (P i)
  exact ((huniq hGp _ hmem).1).unique ⟨hf, rfl⟩ ⟨hf', h.symm⟩

def GenericValueAlgebra (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Q P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (i : Fin C.g) : Subalgebra (k0 K k Ω) Ω where
  carrier := {a | ∃ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ (Q i).1 ∧ a = C.vl (P i) f}
  mul_mem' := by
    have : IsAlgClosed Ω := hU.2.2.1
    rintro _ _ ⟨f, hf, hfQ, rfl⟩ ⟨g, hg, hgQ, rfl⟩
    have hreg := mem_valuationSubring_genericPoint hGv hp hU hC P hP i
    exact ⟨f * g, (C.FunctionSubfieldOver _).mul_mem hf hg, mul_mem hfQ hgQ,
      (PlaceValueLinearity.value_mul₃ C hC.1 (P i) f g (hreg f hf) (hreg g hg)).symm⟩
  add_mem' := by
    have : IsAlgClosed Ω := hU.2.2.1
    rintro _ _ ⟨f, hf, hfQ, rfl⟩ ⟨g, hg, hgQ, rfl⟩
    have hreg := mem_valuationSubring_genericPoint hGv hp hU hC P hP i
    exact ⟨f + g, (C.FunctionSubfieldOver _).add_mem hf hg, add_mem hfQ hgQ,
      (PlaceValueLinearity.value_add₂ C hC.1 (P i) f g (hreg f hf) (hreg g hg)).symm⟩
  algebraMap_mem' c := by
    have : IsAlgClosed Ω := hU.2.2.1
    exact ⟨algebraMap Ω C.F c, Subfield.subset_closure (Or.inr ⟨c, c.2, rfl⟩),
    (Q i).2.1 _, (PlaceValueLinearity.value_algebraMap₃ C (P i) c).symm⟩

end

end PadicSections.G
