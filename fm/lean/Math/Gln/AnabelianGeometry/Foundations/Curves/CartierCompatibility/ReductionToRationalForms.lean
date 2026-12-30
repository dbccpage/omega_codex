import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.RationalFormsStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem cartierCommutationReduction_of_cartierOperator (hCa : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) : CartierCommutationReduction := by
  intro h1 p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hGp X A hGX hIsA h h' hh'
  have : IsAlgClosed Ω := hU.2.2.1
  have cC := hCa p K k Ω hp hU C hC Δ
  have cC' := hCa p K k Ω hp hU C' hC' Δ'
  have cadd : ∀ a b : C.F, Δ.CartierOperator p (a + b) = Δ.CartierOperator p a + Δ.CartierOperator p b := cC.2.1.1
  have cadd' : ∀ a b : C'.F, Δ'.CartierOperator p (a + b) = Δ'.CartierOperator p a + Δ'.CartierOperator p b := cC'.2.1.1
  have cpow : ∀ f a : C.F, Δ.CartierOperator p (f ^ p * a) = f * Δ.CartierOperator p a := cC.2.1.2.1
  have cpow' : ∀ f a : C'.F, Δ'.CartierOperator p (f ^ p * a) = f * Δ'.CartierOperator p a := cC'.2.1.2.1
  have com : ∀ a : C.F, a ∈ Δ.FormsWithBoundedPoles 0 → Δ.CartierOperator p a ∈ Δ.FormsWithBoundedPoles 0 := by
    intro a ha; have := cC.2.2.2.2.1 0 a; simp only [smul_zero] at this; exact this ha
  have c0 : Δ.CartierOperator p 0 = 0 := by have := cadd 0 0; simp only [add_zero] at this; linear_combination -this
  have c0' : Δ'.CartierOperator p 0 = 0 := by
    have := cadd' 0 0; simp only [add_zero] at this; linear_combination -this
  have hsp : (Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) =
      Submodule.span Ω (((Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)) := by
    have hG := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).1 0
    have he : Δ.K₀ + C.nInf 0 = Δ.K₀ + 0 := by simp [Cv.nInf]
    rw [he] at hG
    exact hG
  have hsub : ∀ x ∈ Submodule.span Ω (((Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)),
      x ∈ Δ.FormsWithBoundedPoles 0 := fun x hx => by rw [hsp]; exact hx
  have key : ∀ x ∈ Submodule.span Ω (((Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)),
      ∀ (hx : x ∈ Δ.FormsWithBoundedPoles 0) (hc : Δ.CartierOperator p x ∈ Δ.FormsWithBoundedPoles 0),
      ((A ⟨Δ.CartierOperator p x, hc⟩ : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.CartierOperator p (A ⟨x, hx⟩) := by
    intro x hxs
    induction hxs using Submodule.span_induction with
    | mem x hxS =>
      intro hx hc
      exact h1 p K k Ω hp hU C hC Δ C' hC' Δ' P hGp X A hGX hIsA ⟨x, hx⟩ ⟨Δ.CartierOperator p x, hc⟩ hxS.2 rfl
    | zero =>
      intro hx hc
      have e1 : (⟨Δ.CartierOperator p 0, hc⟩ : Δ.FormsWithBoundedPoles 0) = 0 := Subtype.ext c0
      have e2 : (⟨0, hx⟩ : Δ.FormsWithBoundedPoles 0) = 0 := rfl
      rw [e1, e2, map_zero, Submodule.coe_zero, c0']
    | add x y hxs hys ihx ihy =>
      intro hxy hc
      have hx := hsub x hxs
      have hy := hsub y hys
      have e1 : (⟨Δ.CartierOperator p (x + y), hc⟩ : Δ.FormsWithBoundedPoles 0) = ⟨Δ.CartierOperator p x, com x hx⟩ + ⟨Δ.CartierOperator p y, com y hy⟩ :=
        Subtype.ext (cadd x y)
      have e2 : (⟨x + y, hxy⟩ : Δ.FormsWithBoundedPoles 0) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e1, e2, map_add, map_add, Submodule.coe_add, Submodule.coe_add, cadd',
        ihx hx (com x hx), ihy hy (com y hy)]
    | smul c x hxs ih =>
      intro hcx hc
      have hx := hsub x hxs
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
      have hca : Δ.CartierOperator p (c • x) = b • Δ.CartierOperator p x := by
        rw [Algebra.smul_def, ← hb, map_pow, cpow, ← Algebra.smul_def]
      have e1 : (⟨Δ.CartierOperator p (c • x), hc⟩ : Δ.FormsWithBoundedPoles 0) = b • ⟨Δ.CartierOperator p x, com x hx⟩ := Subtype.ext hca
      have e2 : (⟨c • x, hcx⟩ : Δ.FormsWithBoundedPoles 0) = c • ⟨x, hx⟩ := rfl
      rw [e1, e2, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, ih hx (com x hx)]
      rw [← hb, Algebra.smul_def (b ^ p), map_pow, cpow', Algebra.smul_def]
  have hm : (h : C.F) ∈ Submodule.span Ω (((Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)) := by
    rw [← hsp]; exact h.2
  have e : h' = ⟨Δ.CartierOperator p h, com h h.2⟩ := Subtype.ext hh'
  rw [e]
  exact key h hm h.2 (com h h.2)

end PadicSections.G.Mv
