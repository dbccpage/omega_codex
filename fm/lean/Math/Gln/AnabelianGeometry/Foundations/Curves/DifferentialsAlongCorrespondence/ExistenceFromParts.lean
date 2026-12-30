import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.AdmissibleChoice
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem srA_of_srAx_srAb_de2 (hx : SrAx) (hb : SrAb) (hDe2 : DerivationStatementTwo) : SrA := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X hX
  obtain ⟨A, D, δ, γ, had, hA⟩ := hx p K k Ω hp hU C hC Δ C' hC' Δ' P hP X hX
  refine ⟨A, ?_, ?_⟩
  · intro D' δ' γ' hF hL ht hLe h hh
    have h1 := hA h hh
    exact ⟨h1.1, h1.2.trans (hb p K k Ω hp hU C hC Δ C' hC' Δ' P hP X hX D D' δ δ' γ γ' had
      ⟨hF, hL, ht, hLe⟩ h h.2 hh)⟩
  · intro A₂ hA₂
    have gv := genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)
    have hreg : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 := (gv.2 P).1.mp hP
    have key : ∀ h : Δ.FormsWithBoundedPoles 0, (h : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω) → A₂ h = A h := by
      intro h hh
      obtain ⟨h1, h2⟩ := hA₂ D δ γ had.1 had.2.1 had.2.2.1 had.2.2.2 h hh
      obtain ⟨h3, h4⟩ := hA h hh
      have ha : C'.vl P (A h : C'.F) ∈ C'.ptF (k0 K k Ω) P :=
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨_, h3, hreg _ h3, rfl⟩)
      obtain ⟨f, _, huniq⟩ := ((gv.2 P).2.1 hP _ ha).1
      have e1 := huniq _ ⟨h1, h2.trans h4.symm⟩
      have e2 := huniq _ ⟨h3, rfl⟩
      exact Subtype.ext (e1.trans e2.symm)
    have hspan : Submodule.span Ω ((Δ.FormsWithBoundedPoles 0 : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)) = Δ.FormsWithBoundedPoles 0 := by
      have h0 := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).1 0
      have e : Δ.K₀ + C.nInf 0 = Δ.K₀ + 0 := by simp [Cv.nInf]
      rw [e] at h0
      exact h0.symm
    have main : ∀ x (hx : x ∈ Submodule.span Ω ((Δ.FormsWithBoundedPoles 0 : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)))
        (hx' : x ∈ Δ.FormsWithBoundedPoles 0), ((A₂ ⟨x, hx'⟩ : Δ'.FormsWithBoundedPoles 0) : C'.F) = A ⟨x, hx'⟩ := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => intro hy'; exact congrArg Subtype.val (key ⟨y, hy'⟩ hy.2)
      | zero =>
        intro h0
        have e : (⟨0, h0⟩ : Δ.FormsWithBoundedPoles 0) = 0 := rfl
        rw [e, map_zero, map_zero]
      | add y z hy hz ihy ihz =>
        intro hyz
        have hy' : y ∈ Δ.FormsWithBoundedPoles 0 := hspan ▸ hy
        have hz' : z ∈ Δ.FormsWithBoundedPoles 0 := hspan ▸ hz
        have e : (⟨y + z, hyz⟩ : Δ.FormsWithBoundedPoles 0) = ⟨y, hy'⟩ + ⟨z, hz'⟩ := rfl
        rw [e, map_add, map_add, Submodule.coe_add, Submodule.coe_add, ihy hy', ihz hz']
      | smul c y hy ihy =>
        intro hcy
        have hy' : y ∈ Δ.FormsWithBoundedPoles 0 := hspan ▸ hy
        have e : (⟨c • y, hcy⟩ : Δ.FormsWithBoundedPoles 0) = c • ⟨y, hy'⟩ := rfl
        rw [e, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, ihy hy']
    ext h
    exact main h (hspan.symm ▸ h.2) h.2

end PadicSections.G.Mv
