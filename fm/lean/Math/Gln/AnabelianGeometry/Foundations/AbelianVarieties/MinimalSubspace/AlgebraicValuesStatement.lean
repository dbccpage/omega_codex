import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace MinimalSubspaceStatements

def Alg : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ (x : S.X), ∀ a ∈ S.E (k0 K k Ω) x,
    IsAlgebraic (S.E₀ (k0 K k Ω)) a

def AdmissibleSubspaceExists : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∃ N : Submodule (k0 K k Ω) (S.X → Ω),
    S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U n N ∧ Module.Finite (k0 K k Ω) N

theorem k0_le {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) :
    k0 K k Ω ≤ L := by
  rintro a ⟨y, rfl⟩
  have hy : IsAlgebraic K y := by
    have := hU.2.1.isAlgebraic
    exact Algebra.IsAlgebraic.isAlgebraic y
  have ha : IsAlgebraic K (IsScalarTower.toAlgHom K k Ω y) :=
    hy.algHom (IsScalarTower.toAlgHom K k Ω)
  have haL : IsAlgebraic L (IsScalarTower.toAlgHom K k Ω y) := ha.tower_top L
  have : IsAlgClosed L := hL.1
  have hirr := minpoly.irreducible haL.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible L hirr
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one L _ hdeg
  change (IsScalarTower.toAlgHom K k Ω) y ∈ L
  rw [← hc]
  exact c.2

end MinimalSubspaceStatements

end PadicSections.G.Mv
