import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.UpperBound

noncomputable section

open Classical

namespace PadicSections.G.SectionSubmoduleSpan

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeDimensionBounds PadicSections.G.DegreeUpperBoundProof

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def secSub {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (N : ℕ)
    (hN : 2 ≤ N) : Submodule (k0 K k Ω) (T.M → Ω) where
  carrier := T.Sec (k0 K k Ω) N 0
  zero_mem' := (Products₂.s0d p K k Ω hp hU h T hT (k0 K k Ω) (Products₂.c0 p K k Ω hp hU).1 N 0 hN
    (fun σ _ => smul_zero σ)).1
  add_mem' := fun ha hb => (Products₂.s0d p K k Ω hp hU h T hT (k0 K k Ω) (Products₂.c0 p K k Ω hp hU).1 N 0
    hN (fun σ _ => smul_zero σ)).2.1 _ _ ha hb
  smul_mem' := fun c f hf => (Products₂.s0d p K k Ω hp hU h T hT (k0 K k Ω)
    (Products₂.c0 p K k Ω hp hU).1 N 0 hN (fun σ _ => smul_zero σ)).2.2 c c.2 f hf

theorem span_sec_le {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (N : ℕ) (hN : 2 ≤ N) {f : T.M → Ω} (hf : f ∈ Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) N 0)) :
    f ∈ T.Sec (k0 K k Ω) N 0 := by
  have : Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) N 0) ≤ secSub hp hU T hT N hN :=
    Submodule.span_le.2 (fun x hx => hx)
  exact this hf

end PadicSections.G.SectionSubmoduleSpan
