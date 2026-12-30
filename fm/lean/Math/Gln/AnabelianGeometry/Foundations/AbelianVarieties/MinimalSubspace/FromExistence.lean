import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.SpanIntersection
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.InfimumOfSubspaces
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.AlgebraicValuesStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.AlgebraicValues

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem minimalSubspace_of_existence (hL2 : L2) (hEx : MinimalSubspaceStatements.AdmissibleSubspaceExists) : N0a := by
  have hAlg := FieldValuesAlgebraic.alg_holds
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hG n hn
  have hmeet : ∀ N N' : Submodule (k0 K k Ω) (S.X → Ω), S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U n N →
      S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U n N' → S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U n (N ⊓ N') := by
    intro N N' hN hN'
    refine ⟨fun γ hγ => hN.1 γ hγ.1, fun L Ψ hΨ => ?_⟩
    have hCl : IsAlgClosedFiniteTrdeg L := hΨ.1
    have hG2 : G2 C₁ C₂ L S.P₁ S.P₂ := hΨ.2.1
    refine PadicSections.G.SpanFieldIntersection.span_meet (k0 K k Ω) L (MinimalSubspaceStatements.k0_le hU L hCl) N N' ?_ Ψ
      (hN.2 L Ψ hΨ) (hN'.2 L Ψ hΨ)
    intro ι _ c γ x hc hγ hs π
    let e := (Fintype.equivFin ι).symm
    have halg : ∀ i, IsAlgebraic (S.E₀ (k0 K k Ω)) (γ i x) := by
      intro i
      rcases hγ i with hi | hi
      · exact hAlg p K k Ω hp hU h T hT C₁ C₂ S hS x _ ((hN.1 _ hi).1 x)
      · exact hAlg p K k Ω hp hU h T hT C₁ C₂ S hS x _ ((hN'.1 _ hi).1 x)
    have hs' : ∑ j, c (e j) * γ (e j) x = 0 := by
      rw [Equiv.sum_comp e (fun i => c i * γ i x)]; exact hs
    have := hL2 p K k Ω hp hU h T hT C₁ C₂ S hS L hCl hG2 π (Fintype.card ι)
      (fun j => c (e j)) (fun j => γ (e j) x) (fun j => hc _) (fun j => halg _) hs'
    rw [Equiv.sum_comp e (fun i => (π (c i) : Ω) * γ i x)] at this
    exact this
  have := PadicSections.G.SubmoduleInfOfIntersection.sInf_of_meet (S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U n) hmeet
    (hEx p K k Ω hp hU h T hT C₁ C₂ S U hS hG n hn)
  exact this

end PadicSections.G.Mv
