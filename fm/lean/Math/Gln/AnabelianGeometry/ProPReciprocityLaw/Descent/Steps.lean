import Gln.AnabelianGeometry.ProPReciprocityLaw.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology AnabelianReciprocityLaw

section
variable {P : Type} [Group P]

open Classical in
def restrictAut (V : Subgroup P) (α : MulAut P) : MulAut V :=
  if h : ∀ x, x ∈ V ↔ α x ∈ V then
    { α.toEquiv.subtypeEquiv h with map_mul' := fun x y => Subtype.ext (map_mul α x.1 y.1) } else 1

def AgreeGenerically (p : ℕ) [Fact p.Prime] [TopologicalSpace P] (V : Subgroup P) {G : Type}
    (l : Filter G) (Φ Ψ : G → MulAut P) : Prop :=
  ∀ᶠ t in generic p V, AgreeProjectively t l (restrictAut V ∘ Φ) (restrictAut V ∘ Ψ)

end

def Marking.id {K : Type} [Field K] (X : Extension K) : Marking X X.Δ := ⟨.id _, .id⟩

namespace Descent

structure Realization (p : ℕ) {K : Type} [Field K] (X : Extension K)
    extends UniversalCover p (AlgebraicClosure K) X.Δ where
  act : X.E →* E ≃+* E
  act_coe : ∀ (δ : X.Δ) y, act δ y = δ • y
  act_algebraMap : ∀ e c, act e (algebraMap _ E c) = algebraMap _ E (X.proj e c)
  eventually_act_eq : ∀ y, ∀ᶠ e in 𝓝 1, act e y = y

variable (p : ℕ) [Fact p.Prime]

def CurveAlongIffModel (p : ℕ) : Prop :=
  ∀ (K k : Type) [Field K] [CharZero K] [Field k] [Algebra K k] (X : Extension K)
    (θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure k), IsCurveAlong p X θ ↔ Nonempty (ProModel p X k)

def SpreadsOut : Prop :=
  ∀ (k P : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (X : UniversalCover p k P),
    (∀ N : OpenNormalSubgroup P, IsPGroup p (P ⧸ N.toSubgroup)) →
      ∃ Y : Curve p k P, Y.toUniversalCover = X

def LocalCurveExists : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K)
    (ι : AlgebraicClosure K →+* PadicAlgCl p), IsProSurfaceGroup p g X.Δ → IsGeometric p X →
    ∃ Y : Curve p (PadicAlgCl p) X.Δ, (Marking.id X).Induces ι (localGalois p) Y.aut

def MembersAgree : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K)
    (ι : AlgebraicClosure K →+* PadicAlgCl p) (Y : Curve p (PadicAlgCl p) X.Δ)
    (Ψ : (PadicAlgCl p ≃+* PadicAlgCl p) → MulAut X.Δ), 2 ≤ g → IsProSurfaceGroup p g X.Δ →
    IsGeometric p X → (Marking.id X).Induces ι (localGalois p) Y.aut →
    (Marking.id X).Induces ι (globalGalois _) Ψ →
    ∀ᶠ V : OpenNormalSubgroup X.Δ in atBot, AgreeGenerically p V.toSubgroup (globalGalois _) Y.aut Ψ

def GenericMochizuki : Prop :=
  ∀ (g : ℕ) (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] (X Y : Curve p (PadicAlgCl p) P), 2 ≤ g → IsProSurfaceGroup p g P →
    (∃ᶠ V : OpenNormalSubgroup P in atBot, AgreeGenerically p V.toSubgroup (localGalois p) X.aut Y.aut) →
    ∃ ε : X.E ≃ₐ[PadicAlgCl p] Y.E, ∀ (γ : P) y, ε (γ • y) = γ • ε y

def WeilDescent : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K)
    (ι : AlgebraicClosure K →+* PadicAlgCl p) (Y : Curve p (PadicAlgCl p) X.Δ), 2 ≤ g →
    IsProSurfaceGroup p g X.Δ →
    (∀ (σ : PadicAlgCl p ≃+* PadicAlgCl p) (e : X.E), (∀ y, ι (X.proj e y) = σ (ι y)) →
      ∃ ε : Y.E ≃+* Y.E, (∀ c, ε (algebraMap _ Y.E c) = algebraMap _ Y.E (σ c)) ∧
        ∀ (γ : X.Δ) y, ε (γ • y) = MulAut.conjNormal e γ • ε y) →
    Nonempty (Realization p X)

def ModelOfRealization : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (X : Extension K),
    (∀ N : OpenNormalSubgroup X.Δ, IsPGroup p (X.Δ ⧸ N.toSubgroup)) → Realization p X →
      Nonempty (ProModel p X K)

end Descent
end MainClauses.AnabelianReciprocity.ProP
