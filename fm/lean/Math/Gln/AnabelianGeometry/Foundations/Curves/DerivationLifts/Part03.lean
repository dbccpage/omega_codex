import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem liftsDifferByParameterDerivation_of_killsParameter (hS : DerivationEqZeroOfKillsParameter) : LiftsDifferByParameterDerivation := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hd L D _ δ δ' hδ hδ' f hf
  have ht : Δ.t₀ ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl Δ.h₀)
  have hdrL : ∀ g ∈ C.FunctionSubfieldOver L, Δ.dr g ∈ C.FunctionSubfieldOver L := (hd.2.2.2 L).2
  set c := δ' Δ.t₀ - δ Δ.t₀ with hc
  have hcL : c ∈ C.FunctionSubfieldOver L := (C.FunctionSubfieldOver L).sub_mem ((hδ'.1 _ ht _ ht).1) ((hδ.1 _ ht _ ht).1)
  let e : C.F → C.F := fun g => δ' g - δ g - c * Δ.dr g
  have he : DerOn (C.FunctionSubfieldOver L) e := by
    intro a ha b hb
    obtain ⟨a1, a2, a3⟩ := hδ.1 a ha b hb
    obtain ⟨b1, b2, b3⟩ := hδ'.1 a ha b hb
    refine ⟨?_, ?_, ?_⟩
    · exact (C.FunctionSubfieldOver L).sub_mem ((C.FunctionSubfieldOver L).sub_mem b1 a1) ((C.FunctionSubfieldOver L).mul_mem hcL (hdrL a ha))
    · simp only [e, b2, a2, map_add]; ring
    · simp only [e, b3, a3, Derivation.leibniz, smul_eq_mul]; ring
  have hL : ∀ a ∈ L, e (algebraMap Ω C.F a) = 0 := by
    intro a ha
    simp only [e, hδ.2 a ha, hδ'.2 a ha, Derivation.map_algebraMap, mul_zero, sub_self]
  have h0 : e Δ.t₀ = 0 := by simp only [e, Δ.h₁, hc, mul_one, sub_self]
  have := hS p K k Ω hp hU C hC Δ hd L e he hL h0 f hf
  simp only [e] at this
  linear_combination this

end PadicSections.G.Mv
