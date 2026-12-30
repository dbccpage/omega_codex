import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.JohnsonHomomorphismModP
import Gln.AnabelianGeometry.CoveringTowers.Example.LineSteps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

open Function Topology Tower.Example AnabelianReciprocity.Forms.HyperbolicCurveLGroup AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings

variable {n : ℕ} {N : Subgroup (ProSurface 0 n)}

structure FillsCuspsOfCover {Δ : Type} [Group Δ] [TopologicalSpace Δ] (q : N →ₜ* Δ) : Prop where
  surjective : Surjective q
  ker : q.toMonoidHom.ker =
    (Subgroup.closure {x : N | ∃ (i : Fin n) (k : ℕ), IsConj (η (SurfaceGroup.c i) ^ k) x.1}).topologicalClosure

def Realises {E : Type} [Group E] [TopologicalSpace E] {Δ : Subgroup E} [Δ.Normal] (q : N →ₜ* Δ)
    (β : Aut (ProSurface 0 n)) : Prop :=
  (∀ x, β x ∈ N ↔ x ∈ N) → ∃ e : E, ∀ x x' : N, β x = x' → q x' = MulAut.conjNormal e (q x)

def CoverWithoutAutomorphismsHasModel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (S : Fin r → K) (μ : _) (N : Subgroup (ProSurface 0 (r + 1))),
    IsMarking (Ω := LineField K) (withInfinity (algebraMap K (AlgebraicClosure K) ∘ S)) μ →
    IsOpen (N : Set (ProSurface 0 (r + 1))) → (∀ y, (∀ x, y * x * y⁻¹ ∈ N ↔ x ∈ N) → y ∈ N) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (Y : AnabelianReciprocityLaw.Extension L) (M : Y.Model L)
      (q : N →ₜ* Y.Δ), M.C.cusps = ∅ ∧ FillsCuspsOfCover q ∧
      ∀ (σ : AnabelianReciprocityLaw.GaloisGroup K) e β, Line.Acts μ σ.toRingEquiv e β → Realises q β

def TrigonalVanishingCyclesAndJohnsonElement : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime], 3 ≤ g → ∃ N : Subgroup (ProSurface 0 (2 * g + 1 + 1 + 1)),
    IsOpen (N : Set (ProSurface 0 (2 * g + 1 + 1 + 1))) ∧ (∀ y, (∀ x, y * x * y⁻¹ ∈ N ↔ x ∈ N) → y ∈ N) ∧
    ∃ U ∈ 𝓝 (1 : Aut (ProSurface 0 (2 * g + 1 + 1 + 1))),
      ∀ (E : Type) [Group E] [TopologicalSpace E] [T2Space E] (Δ : Subgroup E) [Δ.Normal]
        (q : N →ₜ* Δ), FillsCuspsOfCover q → (∀ P ∈ pushes 0 (2 * g + 1 + 1), ∃ β, P⁻¹ * β ∈ U ∧ Realises q β) →
        HasVanishingCycles p (2 * g) Δ ∧ HasJohnsonElement p Δ

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
