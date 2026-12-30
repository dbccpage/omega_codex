import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.GenericPointStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.RadicalCompositum
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Descent
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Main02
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.GenericPoint
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.FunctionsOverRadical
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem class_descent_degree_p_step_of_lift_value (hAvP : RegularLiftDerivationValue) (hDr : LocalEquationAuxiliaryB) (hAv0 : LocalEquationProperties) (hKa0 : KodairaSpencerStatement) :
    ClassDescentDegreePStep := by
  have hFn := functionsOverAdjoinRoot_holds
  have hGen := genericPointAdjoinRoot_of hFn
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred L₁ L₂ b hL₁ hbk hbp hL₂ hfl
  by_cases hbL : b ∈ L₁
  · exact hfl.trans (ptF_mono C' P (hL₂.trans
      (sup_le le_rfl ((IntermediateField.adjoin_simple_le_iff).2 hbL))))
  obtain ⟨hbE, hE⟩ := hGen p K k Ω hp hU C' hC' P hP L₁ b hL₁ hbk hbp hbL
  have hL₁E : L₁ ≤ C'.ptF L₁ P := fun a ha => IntermediateField.subset_adjoin K _ (Or.inl ha)
  have hbpE : b ^ p ∈ C'.ptF L₁ P := hL₁E hbp
  have hfl2 : C.fl X ≤ C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b} :=
    hfl.trans ((ptF_mono C' P hL₂).trans hE)
  haveI : CharP K p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  haveI : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  obtain ⟨hE2a, hE2b⟩ := mem_sup_adjoin_iff_aeval (C'.ptF L₁ P) b p hp hbpE
  have hDer := derOn_adjoinRootDerivation (C'.ptF L₁ P).toSubfield b p hp hbpE hbE
    (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}).toSubfield hE2a hE2b
  have hD0 : ∀ a ∈ C'.ptF L₁ P, AdjoinRootDerivation (C'.ptF L₁ P).toSubfield b a = 0 :=
    fun a ha => adjoinRootDerivation_eq_zero_of_mem (C'.ptF L₁ P).toSubfield b p hp hbpE hbE ha
  have hD1 : AdjoinRootDerivation (C'.ptF L₁ P).toSubfield b b = 1 := by
    have e := adjoinRootDerivation_aeval (C'.ptF L₁ P).toSubfield b p hp hbpE hbE Polynomial.X
    rwa [aeval_X, derivative_X, map_one] at e
  obtain ⟨hb'E, hFn2⟩ := hFn p K k Ω hp hU C hC (C'.ptF L₁ P) b hbpE hbE
  have hb'p : (algebraMap Ω C.F b) ^ p ∈ C.FunctionSubfieldOver (C'.ptF L₁ P) := by
    rw [← map_pow]
    exact Subfield.subset_closure (Or.inr ⟨_, hbpE, rfl⟩)
  have hFLle : C.FunctionSubfieldOver (C'.ptF L₁ P) ≤ C.FunctionSubfieldOver (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) :=
    FL_mono₂ C le_sup_left
  have hb'2 : algebraMap Ω C.F b ∈ C.FunctionSubfieldOver (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) :=
    Subfield.subset_closure (Or.inr ⟨b, (le_sup_right : IntermediateField.adjoin K {b} ≤ _)
      (IntermediateField.mem_adjoin_simple_self K b), rfl⟩)
  have hS' : ∀ g : (C.FunctionSubfieldOver (C'.ptF L₁ P))[X], aeval (algebraMap Ω C.F b) g ∈
      C.FunctionSubfieldOver (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) := by
    intro g
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hFLle (g.coeff i).2) (pow_mem hb'2 _)
  have hDerδ := derOn_adjoinRootDerivation (C.FunctionSubfieldOver (C'.ptF L₁ P)) (algebraMap Ω C.F b) p hp hb'p hb'E
    (C.FunctionSubfieldOver (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b})) hFn2 hS'
  let φ : (C'.ptF L₁ P).toSubfield →+* C.FunctionSubfieldOver (C'.ptF L₁ P) :=
    (algebraMap Ω C.F).restrict _ _ (fun x hx => Subfield.subset_closure (Or.inr ⟨x, hx, rfl⟩))
  have hmap : ∀ f : (C'.ptF L₁ P).toSubfield[X],
      algebraMap Ω C.F (aeval b f) = aeval (algebraMap Ω C.F b) (f.map φ) := by
    intro f
    rw [aeval_def, aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    rfl
  have hLf : IsDerivationLiftToFunctions C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b})
      (AdjoinRootDerivation (C'.ptF L₁ P).toSubfield b)
      (AdjoinRootDerivation (C.FunctionSubfieldOver (C'.ptF L₁ P)) (algebraMap Ω C.F b)) := by
    refine ⟨hDerδ, fun a ha => ?_⟩
    obtain ⟨f, rfl⟩ := hE2a a ha
    rw [hmap, adjoinRootDerivation_aeval (C.FunctionSubfieldOver (C'.ptF L₁ P)) (algebraMap Ω C.F b) p hp hb'p hb'E,
      adjoinRootDerivation_aeval (C'.ptF L₁ P).toSubfield b p hp hbpE hbE f, hmap, derivative_map]
  have hδ0' : ∀ f ∈ C.FunctionSubfieldOver (C'.ptF L₁ P),
      AdjoinRootDerivation (C.FunctionSubfieldOver (C'.ptF L₁ P)) (algebraMap Ω C.F b) f = 0 :=
    fun f hf => adjoinRootDerivation_eq_zero_of_mem _ _ p hp hb'p hb'E hf
  have hKp : Δ.IsPolarPartOfDerivation (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b})
      (AdjoinRootDerivation (C.FunctionSubfieldOver (C'.ptF L₁ P)) (algebraMap Ω C.F b)) (Finsupp.single C.inf 0) := by
    intro V f hf hfV
    rw [Finsupp.single_zero, Finsupp.zero_apply, zero_mul, sub_zero]
    obtain ⟨t, ht0, htV, htu⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 V
    have htF : t ∈ C.FunctionSubfieldOver (C'.ptF L₁ P) := Subfield.subset_closure (Or.inl ht0)
    refine (hKa0 p K k Ω hp hU C hC Δ _ _ hDer).2.2.2.1 _ t V (C.vl V t) hLf (hFLle htF) htu ?_ f hf hfV
    rw [hδ0' t htF]; exact V.1.zero_mem
  have hδ0 : ∀ f ∈ C.FunctionSubfieldOver (C'.ptF L₁ P),
      AdjoinRootDerivation (C.FunctionSubfieldOver (C'.ptF L₁ P)) (algebraMap Ω C.F b) f = 0 :=
    fun f hf => adjoinRootDerivation_eq_zero_of_mem _ _ p hp hb'p hb'E hf
  obtain ⟨G, hG1, -, hG3⟩ := JacobianConstruction.ra p K k Ω hp hU C hC (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b})
  obtain ⟨y, hy, hXy⟩ := ((hG3 X hGX.2).1).1 hfl2
  have hXyG : X + y ∈ RationallySpannedDivisors C (C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b}) := (hG1 _).1 hXy
  obtain ⟨γ, hγ⟩ := hAv0.1 p K k Ω hp hU C hC _ (X + y) hXyG
  have hav := hAvP p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred L₁ b hL₁ hbk hbp hbL _ _ y γ
    hDer hD0 hD1 hLf hKp hδ0 hy hXyG hγ
  have hF₀ : ∀ f ∈ C.F₀, AdjoinRootDerivation (C.FunctionSubfieldOver (C'.ptF L₁ P)) (algebraMap Ω C.F b) f = 0 :=
    fun f hf => hδ0 f (Subfield.subset_closure (Or.inl hf))
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hy0 : y ∈ B.DegreeZeroDivisors Ω C.F := PadicSections.G.PrincipalDegreeZero.mem_Div0_of_mem_Prin hC.1 hy
  have hDiv : X + y ∈ B.DegreeZeroDivisors Ω C.F := add_mem hGX.2 hy0
  have hD := hDr p K k Ω hp hU C hC Δ _ _ _ (X + y) γ hDer hLf hF₀ hXyG hDiv hγ hav
  have hfleq : C.fl (X + y) = C.fl X := ((JacobianConstruction.j5 p K k Ω hp hU C hC ⊥ X X hGX.2 hGX.2).2.1 y hy).1
  intro a ha
  obtain ⟨f, rfl⟩ := hE2a _ (hfl2 ha)
  exact aeval_mem_of_adjoinRootDerivation_eq_zero _ b p hp hbpE hbE f (hD _ (by rw [hfleq]; exact ha))

end PadicSections.G.Mv
