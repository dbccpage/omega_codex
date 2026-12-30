import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ExactPoleOrderProduct

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem rational_of_mem_thetaVanishingPlaces (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (β : T.M) (hβ : T.IsFixedOverSubfield (k0 K k Ω) β)
    (hfin : (ThetaVanishingPlaces C T π β).Finite) (V : C.CurvePlace₂) (hV : V ∈ ThetaVanishingPlaces C T π β) :
    C.IsRationalPointOver (k0 K k Ω) V := by
  have hcl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hpc := JacobianConstruction.pc p K k Ω hp hU C hC (k0 K k Ω) V hcl
  refine hpc.1.1 (hpc.2 (hfin.subset ?_))
  rintro W ⟨σ, hσ, rfl⟩
  obtain ⟨y, hy, hy0⟩ := hV
  refine ⟨σ • y, (hπ V y hy).2.1 σ hσ, ?_⟩
  obtain ⟨-, -, Q, -, hQ⟩ := hT.o4 σ
  have e : σ • y + β = σ • (y + β) := by rw [smul_add, hβ σ hσ]
  rw [e, hQ, hy0, map_zero, mul_zero]

end PadicSections.G.Mv
