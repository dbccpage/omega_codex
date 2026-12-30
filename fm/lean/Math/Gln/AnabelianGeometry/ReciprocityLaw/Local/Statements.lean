import Gln.AnabelianGeometry.ReciprocityLaw.LocalStatement
import Gln.AnabelianGeometry.ReciprocityLaw.FunctionField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsQuotE PreAll)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)

variable (p : ℕ) [Fact p.Prime]

structure Chart {K : Type} [Field K] [Algebra ℚ_[p] K] (X : Extension K) where
  θ : AlgebraicClosure K ≃ₐ[ℚ_[p]] PadicAlgCl p
  Γ : Subgroup (padicAbsGaloisGroup p)
  isOpen : IsOpen (Γ : Set (padicAbsGaloisGroup p))
  π : X.E →* Γ
  continuous : Continuous π
  surjective : Function.Surjective π
  apply : ∀ e z, θ (X.proj e z) = (π e).1 (θ z)
  ker : π.ker = X.Δ

variable {p} in
def Chart.ι {K : Type} [Field K] [Algebra ℚ_[p] K] {X : Extension K} (c : Chart p X) :
    AlgebraicClosure K →ₐ[ℚ_[p]] ℂ_[p] :=
  (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp c.θ.toAlgHom

structure Matching {L : Type} [Field L] (Y : Extension L) {Γ : Subgroup (padicAbsGaloisGroup p)} {F E : Type}
    [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E] (ι : F →* E) (π : E →* Γ) {n : ℕ}
    (x : Fin n → F) where
  θ : AlgebraicClosure L ≃+* PadicAlgCl p
  j : E ≃ₜ* Y.E
  isOpen : IsOpen (Γ : Set (padicAbsGaloisGroup p))
  continuous_ι : Continuous ι
  injective : Function.Injective ι
  range : ι.range = π.ker
  continuous_π : Continuous π
  surjective : Function.Surjective π
  apply : ∀ e z, θ (Y.proj (j e) z) = (π e).1 (θ z)
  cuspGroups : Y.cuspGroups = {I | ∃ (i : Fin n) (d : F), I = procyclicClosure (j (ι (d * x i * d⁻¹)))}

def HasForm {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] (π : E →* Γ)
    (V : Subgroup π.ker) (w : ℕ) : Prop :=
  ∃ (ψ : V → ℂ_[p]) (U : Subgroup E), IsOpen (U : Set E) ∧ ψ ≠ 0 ∧ AbsoluteGrothendieck.FreeProPHodgeTateWeights.isContinuousHomToCp p V ψ ∧
    ∀ e ∈ U, ∀ (u : V) (y : π.ker), (y : E) = e * ((u : π.ker) : E) * e⁻¹ →
      ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = AbsoluteGrothendieck.L0.chi p (π e) ^ w * (π e : padicAbsGaloisGroup p) • ψ u

def WeightsAgree : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ_[p] K] (X : Extension K) (c : Chart p X),
    ((∀ R, X.LayerWeightsZeroOne c.ι R) ↔ AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p c.π) ∧
    ∀ (R : OpenSubgroup X.E) (w : ℕ),
      X.LayerHasWeight c.ι R w ↔ HasForm p c.π (R.toSubgroup.subgroupOf c.π.ker) w

def WeightsOfCurves : Prop :=
  p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker), AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.IsClosedSurfaceGroupExtension₂ p π α β →
    (IsQuotE p π.ker.subtype π (nl π.ker) g True ∨
      ∃ (k : ℕ) (G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups π.ker k 0), AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.LeglessNodalConclusion p π g G) →
    AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ ∀ V : Subgroup π.ker, IsOpen (V : Set π.ker) → HasForm p π V 0 ∧ HasForm p π V 1

def CurveDescends : Prop :=
  ∀ (L : Type) [Field L] (Y : Extension L) (Γ : Subgroup (padicAbsGaloisGroup p)) (F E : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (ι : F →* E) (π : E →* Γ) (g n : ℕ) (x : Fin n → F),
    Matching p Y ι π x → IsQuotE p ι π x g True → Nonempty (Y.Model L)

def CurveAscends : Prop :=
  p ≠ 2 → ∀ (L : Type) [Field L] (Y : Extension L) (Γ : Subgroup (padicAbsGaloisGroup p)) (F E : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (ι : F →* E) (π : E →* Γ) (g n : ℕ) (a b : Fin g → F)
    (c x : Fin n → F), Matching p Y ι π x → 2 < 2 * g + n → PreAll a b c → procyclicClosure x = procyclicClosure c →
    (∀ e i, ∃ d, procyclicClosure (e * ι (x i) * e⁻¹) = procyclicClosure (ι (d * x i * d⁻¹))) →
    Y.Model L → IsQuotE p ι π x g True

def CurveIffModel : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (Y : Extension L), Y.IsCurve ↔ Nonempty (Y.Model L)

def GraphsAgree : Prop :=
  p ≠ 2 → ∀ (K : Type) [Field K] [Algebra ℚ_[p] K] (X : Extension K) (c : Chart p X) (g : ℕ),
    X.IsGraphOfCurves g ↔ ∃ (k : ℕ) (G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups c.π.ker k 0), AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.LeglessNodalConclusion p c.π g G

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
