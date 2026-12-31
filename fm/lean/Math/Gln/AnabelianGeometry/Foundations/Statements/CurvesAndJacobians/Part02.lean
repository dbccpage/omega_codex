import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections.G.Mv

def FiniteDimensionalCharPStatement : Prop :=
  ∀ (p : ℕ) (k V : Type) [Field k] [IsAlgClosed k] [CharP k p] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V], p.Prime → ∀ C : V →+ V, (∀ (a : k) (v : V), C (a ^ p • v) = a • C v) →
    Function.Bijective C →
    Submodule.span k {v | C v = v} = ⊤ ∧
      ∀ (n : ℕ) (v : Fin n → V), (∀ i, C (v i) = v i) →
        (∀ c : Fin n → ℕ, ∑ i, c i • v i = 0 → ∀ i, p ∣ c i) → LinearIndependent k v

def Tri : Prop :=
  ∀ (k F Ω : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω],
    B.IsFunField k F → ∀ (dr : Derivation k F F) (U : Submodule k F) (e : Fin 3 → F →ₐ[k] Ω)
    (a : Fin 3 → Ω), dr ≠ 0 → 4 ≤ Module.finrank k U →
    (∀ i j, i ≠ j → Algebra.trdeg k ↥((e i).range ⊔ (e j).range) = 2) → a ≠ 0 →
    (∀ u ∈ U, ∑ i, a i * e i u = 0) →
    ∃ U' : Submodule k F, U' ≤ U ∧ Module.finrank k U' + 1 = Module.finrank k U ∧
      ∀ u ∈ U', ∀ u' ∈ U', u * dr u' = u' * dr u

end PadicSections.G.Mv
