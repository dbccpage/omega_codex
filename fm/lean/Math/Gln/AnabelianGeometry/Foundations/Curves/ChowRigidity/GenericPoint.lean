import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.GenericPointStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Descent
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem genericPointAdjoinRoot_of (hFn : FunctionsOverAdjoinRoot) : GenericPointAdjoinRoot := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C' hC' P hP L₁ b hL₁ hbk hbp hbL
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hreg : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.1 hP
  have hGp : C'.IsGenericPointOver L₁ P :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' L₁).2 P).1.2 (fun f hf => hreg f (FL_mono₂ C' hL₁ hf))
  refine ⟨fun hbE => hbL ?_, ?_⟩
  · refine (((genericValuesStatement_holds p K k Ω hp hU C' hC' L₁).2 P).2.1 hGp b hbE).2 ?_
    refine ⟨X ^ p - C (⟨b ^ p, hbp⟩ : L₁), X_pow_sub_C_ne_zero hp.pos _, ?_⟩
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 rfl
  · have hL₁E : L₁ ≤ C'.ptF L₁ P := fun a ha => IntermediateField.subset_adjoin K _ (Or.inl ha)
    refine (IntermediateField.adjoin_le_iff (F := K)).2 ?_
    rintro x (hx | ⟨f, hf, hfP, rfl⟩)
    · exact (sup_le_sup_right hL₁E _) hx
    · obtain ⟨g, rfl⟩ := (hFn p K k Ω hp hU C' hC' L₁ b hbp hbL).2 f hf
      rw [aeval_eq_sum_range]
      have hmem : ∀ i ∈ Finset.range (g.natDegree + 1),
          (g.coeff i) • (algebraMap Ω C'.F b) ^ i ∈ P.1 := by
        intro i _
        rw [Algebra.smul_def]
        refine P.1.mul_mem _ _ (hreg _ (FL_mono₂ C' hL₁ (g.coeff i).2)) ?_
        rw [← map_pow]; exact P.2.1 _
      rw [PlaceValueLinearity.value_sum₂ C' hC'.1 P _ _ hmem]
      refine sum_mem fun i hi => ?_
      have hc : algebraMap (C'.FunctionSubfieldOver L₁) C'.F (g.coeff i) ∈ P.1 :=
        hreg _ (FL_mono₂ C' hL₁ (g.coeff i).2)
      rw [Algebra.smul_def, ← map_pow, PlaceValueLinearity.value_mul₃ C' hC'.1 P (algebraMap (C'.FunctionSubfieldOver L₁) C'.F (g.coeff i))
        (algebraMap Ω C'.F (b ^ i)) hc (P.2.1 _), PlaceValueLinearity.value_algebraMap₃]
      refine mul_mem ((le_sup_left : C'.ptF L₁ P ≤ _) ?_) (pow_mem ((le_sup_right :
        IntermediateField.adjoin K {b} ≤ _) (IntermediateField.mem_adjoin_simple_self K b)) _)
      exact IntermediateField.subset_adjoin K _ (Or.inr ⟨_, (g.coeff i).2, hc, rfl⟩)

end PadicSections.G.Mv
