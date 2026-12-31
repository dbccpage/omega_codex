import Gln.AbcConjecture.NumberFields.Torelli.Defs

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Matrix
open scoped Manifold Topology

variable {g : ℕ}

namespace Surf
variable (S : Surf)

def genus : ℕ := Module.finrank ℂ (Submodule.span ℂ {a | ∀ P, S.HolAt 1 a P})

def HasMass (a : S.C → ℂ) (r : ℝ) : Prop := ∃ m : Measure S.C, m univ = ENNReal.ofReal r ∧
  ∀ P s, MeasurableSet s → s ⊆ (chartAt ℂ P).source → m s = ∫⁻ z in chartAt ℂ P '' s, ‖S.rd 1 0 a P z‖ₑ ^ 2

def HasPeriods (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ φ : S.C → ℂ → Fin g → ℂ,
  (∀ P, AnalyticAt ℂ (φ P) (S.pt P) ∧ ∀ᶠ z in 𝓝 (S.pt P), ∃ m n : Fin g → ℤ,
    φ P z - φ (S.loc P z) (S.pt (S.loc P z)) = (τ *ᵥ fun j => (m j : ℂ)) + fun j => (n j : ℂ)) ∧
  ∀ v : Fin g → ℂ, S.HasMass (fun P => v ⬝ᵥ deriv (φ P) (S.pt P)) (star v ⬝ᵥ τ.map (fun x => (x.im : ℂ)) *ᵥ v).re

def Iso (S' : Surf) : Prop :=
  ∃ σ : S.C ≃ S'.C, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) σ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) σ.symm

end Surf

def JacobianExists : Prop := ∀ S : Surf, ∃ (Λ : AddSubgroup (EuclideanSpace ℂ (Fin S.genus))) (c : Curve Λ),
  Principal Λ ∧ c.toSurf = S ∧ c.Minimal

def GenusOccurs : Prop := ∀ g, 2 ≤ g → ∃ S : Surf, S.genus = g

end AbcNumberFields.Torelli
