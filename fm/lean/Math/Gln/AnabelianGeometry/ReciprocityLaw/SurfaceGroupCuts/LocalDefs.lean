import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open NumberField Filter Topology Weights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup padicCyclotomicChar)

structure LocalExtension {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (X : Extension K)
    (ι : AlgebraicClosure K →+* PadicAlgCl p) where
  Γ : Subgroup (padicAbsGaloisGroup p)
  isOpen : IsOpen (Γ : Set (padicAbsGaloisGroup p))
  E : Type
  [group : Group E]
  [topology : TopologicalSpace E]
  [isTopologicalGroup : IsTopologicalGroup E]
  [compact : CompactSpace E]
  [t2 : T2Space E]
  [totallyDisconnected : TotallyDisconnectedSpace E]
  π : E →* Γ
  continuous : Continuous π
  surjective : Function.Surjective π
  map : E →* X.E
  continuous_map : Continuous map
  injective : Function.Injective map
  proj_apply : ∀ e y, ι (X.proj (map e) y) = (π e).1 (ι y)
  ker : X.Δ ≃ₜ* π.ker
  map_ker : ∀ x, map (ker x) = x

namespace LocalExtension
attribute [instance] group topology isTopologicalGroup compact t2 totallyDisconnected
end LocalExtension

def LocalDichotomy : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure K →+* PadicAlgCl p) (v : Place K) (g n : ℕ) (a b : Fin g → X.Δ)
    (c : Fin n → X.Δ), X.IsHyperbolic → p ≠ 2 → Induces ι v → X.HodgeTateAt p → X.WeightsAt v →
    2 < 2 * g + n → IsSurfacePresentation a b c →
    X.cuspGroups = {I | ∃ (i : Fin n) (d : X.Δ), I = procyclicClosure ((d * c i * d⁻¹ : X.Δ) : X.E)} →
    ∃ P : LocalExtension X ι, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.MkAll p P.π (P.ker ∘ c) ∧ AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p P.π ∧
      (n = 0 ∧ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsQuotE p P.π.ker.subtype P.π (P.ker ∘ c) g True ∨
        ∃ (k : ℕ) (G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups P.π.ker k n), 0 < k + n ∧ AbsoluteGrothendieck.ProfiniteNodalTheorem.Nod p P.π (P.ker ∘ c) g G)

def PeriodicCyclotomic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure K →+* PadicAlgCl p) (v : Place K), X.IsHyperbolic → p ≠ 2 → Induces ι v →
    X.HodgeTateAt p → X.WeightsAt v → ∀ y ∈ X.periodic p, ∀ᶠ z : localGroup X ι in 𝓝 1, ∃ d : X.Δ,
      Tendsto (fun m => y ^ (padicCyclotomicChar z.1.2).val.appr m) atTop
        (𝓝 (d * MulAut.conjNormal z.1.1 y * d⁻¹))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
