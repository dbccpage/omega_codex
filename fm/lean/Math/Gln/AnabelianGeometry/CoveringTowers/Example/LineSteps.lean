import Gln.AnabelianGeometry.CoveringTowers.Example.Definitions
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Action
import Gln.AnabelianGeometry.ReciprocityLaw.FunctionField

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Function Topology Matrix AnabelianReciprocity.Forms.HyperbolicCurveLGroup AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings

abbrev LineField (K : Type) [Field K] := AlgebraicClosure (RatFunc (AlgebraicClosure K))

def HilbertStep : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (s : Finset (LineField K)), Set.Infinite {a : K |
    ∃ V : ValuationSubring (LineField K), LiesOver V (some (algebraMap K (AlgebraicClosure K) a)) ∧
      ∀ γ : LineField K ≃ₐ[RatFunc (AlgebraicClosure K)] LineField K,
        ∃ (σ : AnabelianReciprocityLaw.GaloisGroup K) (e : LineField K ≃+* LineField K),
          Semilinear (σ.toRingEquiv : AlgebraicClosure K →+* AlgebraicClosure K) (e : LineField K →+* LineField K) ∧
            (∀ x, e x ∈ V ↔ x ∈ V) ∧ ∀ x ∈ s, e x = γ x}

def MonodromyStep : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ), 2 ≤ r → ∀ U ∈ 𝓝 (1 : Aut (ProSurface 0 (r + 1 + 1))),
    ∃ (S : Fin (r + 1) → K) (μ : _), Injective S ∧
      IsMarking (Ω := LineField K) (withInfinity (algebraMap K (AlgebraicClosure K) ∘ S)) μ ∧
      ∀ P ∈ pushes 0 (r + 1), ∃ (σ : AnabelianReciprocityLaw.GaloisGroup K) (e β : _),
        Line.Acts μ σ.toRingEquiv e β ∧ P⁻¹ * β ∈ U

structure IsDoubleCover {n : ℕ} {Δ : Type} [Group Δ] [TopologicalSpace Δ] (N : Subgroup (ProSurface 0 n))
    (q : N →ₜ* Δ) : Prop where
  isOpen : IsOpen (N : Set (ProSurface 0 n))
  index : N.index = 2
  notMem : ∀ i, η (SurfaceGroup.c i) ∉ N
  surjective : Surjective q
  ker : ∀ x : N, q x = 1 ↔
    x.1 ∈ (Subgroup.normalClosure (Set.range fun i => η (SurfaceGroup.c i) ^ 2)).topologicalClosure

def HyperellipticStep : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (g : ℕ) (S : Fin (2 * g + 1) → K) (μ : _), 1 ≤ g → Injective S →
    IsMarking (Ω := LineField K) (withInfinity (algebraMap K (AlgebraicClosure K) ∘ S)) μ →
    ∃ (Y : AnabelianReciprocityLaw.Extension K) (M : Y.Model K) (N : Subgroup (ProSurface 0 (2 * g + 1 + 1))) (q : N →ₜ* Y.Δ),
      M.C.cusps = ∅ ∧ IsDoubleCover N q ∧ ∀ (σ : AnabelianReciprocityLaw.GaloisGroup K) e β, Line.Acts μ σ.toRingEquiv e β →
        ∃ y : Y.E, ∀ x x' : N, β (β x) = x' → q x' = MulAut.conjNormal y (q x)

def PicardLefschetzStep : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime], p ≠ 2 → 1 ≤ g → ∃ U ∈ 𝓝 (1 : Aut (ProSurface 0 (2 * g + 1 + 1))),
    ∀ (Δ : Type) [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [T2Space Δ]
      (N : Subgroup (ProSurface 0 (2 * g + 1 + 1))) (q : N →ₜ* Δ), IsDoubleCover N q →
      ∃ h : Δ →ₜ* Multiplicative (Fin (2 * g) → ZMod p), IsHomologyMod h ∧
        ∀ i, ∃ P ∈ pushes 0 (2 * g + 1), ∃ a : Fin (2 * g) → ZMod p, (∀ j, a j = 0 ↔ j = i) ∧
          ∀ β, P⁻¹ * β ∈ U → ∀ x : N, ∃ x' : N, β (β x) = x' ∧
            (h (q x')).toAdd = (h (q x)).toAdd + Pi.single i (a ⬝ᵥ (h (q x)).toAdd)

def ModelsExist : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (C : AnabelianReciprocityLaw.FieldCurve K),
    ∃ (Y : AnabelianReciprocityLaw.Extension K) (M : Y.Model K), M.C = C

end MainClauses.AnabelianReciprocity.Tower.Example
