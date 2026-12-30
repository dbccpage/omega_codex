import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.SelmerConditions.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
noncomputable section
namespace ArtinSoluble.L.Rep
open Matrix Lines IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R ν ι κ : Type} [CommRing R] [Fintype ν] [DecidableEq ν]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Type) [CommRing A] [Algebra A R] (W : MatRep K.toSubgroup ν R)

variable (K ν R) in
abbrev Chain : Type := K.toSubgroup →₀ ν → R

def Chain.map {R' : Type} [CommRing R'] (f : R →+* R') (c : Chain K R ν) : Chain K R' ν :=
  c.mapRange (f ∘ ·) (funext fun _ => map_zero f)

structure IsCycle (v : Place p) (c : Chain K R ν) : Prop where
  mem : ∀ g ∈ c.support, (g : 𝔾 p) ∈ v.D
  zero : (c.sum fun g a => a ᵥ* (W g - 1)) = 0

def cycles : Submodule R (Chain K R ν) := .span R {c | ∃ v ∈ pPlaces p, IsCycle W v c}

def Indep (c : κ → Chain K R ν) : Prop :=
  ∃ v : κ → Place p, (∀ i, v i ∈ pPlaces p ∧ IsCycle W (v i) (c i)) ∧ (∀ i j, v j ∈ (v i).prime K → v j = v i) ∧
    ∀ i, ∃ h ∈ W.localOneCocycles A (v i), ∀ j, v j = v i → ((c j).sum fun g a => a ⬝ᵥ h (inK _ g)) = if j = i then 1 else 0

structure GModel (T Z : Set (Place p)) (κ : Type) [Fintype κ] where
  z : Place p
  mem : z ∈ Z
  n : ℕ
  B : Matrix (Fin n) (Fin n ⊕ κ) R
  u : Place p × Place p → Matrix ν (Fin n ⊕ κ) R
  presents : Presents (W.H1 A T Z) B u

namespace GModel
variable {A W} {T Z : Set (Place p)}
def det (M : GModel A W T Z κ) (c : κ → Chain K R ν) : R :=
  (fromRows M.B (.of fun k => (c k).sum fun g a => a ᵥ* M.u (M.z, g • M.z))).det

def num (M : GModel A W T Z (κ ⊕ ι)) (Q : ι → Marked p) (ℓ : ι → ν → R) (c : κ → Chain K R ν) (J : Finset ι) : R :=
  M.det (Sum.elim c fun i => .single (inK K.toSubgroup (if i ∈ J then (Q i).φ else (Q i).τ)) (ℓ i))
end GModel

variable (K ν) in
def half : ℕ := Fintype.card ν * (K.toSubgroup.index / 2)

variable (S : Set (Place p)) (Q : ι → Marked p) (ℓ : ι → ν → R)

abbrev LModel := GModel A W (S ∪ primes K Q) (S \ pPlaces p) (Fin (half K ν) ⊕ ι)

def forms : Set (Finset ι → R) := {d | ∃ (M : LModel A W S Q) (c : _), (∀ k, c k ∈ cycles W) ∧ d = M.num Q ℓ c}

def Separates : Prop := ∀ (M : LModel A W S Q) (e : Fin (2 * half K ν) → Chain K R ν), Indep A W e →
  LinearIndependent R fun I : Fin (half K ν) ↪o Fin (2 * half K ν) => M.num Q ℓ (e ∘ I)

structure Regular : Prop where
  odd : p ≠ 2
  complex : TotallyComplex K.toSubgroup
  level : IsLevel K S
  tame : (S \ pPlaces p).Nonempty
  rep : W.IsRep A S
  spans : Submodule.span R (Set.range W) = ⊤
  inv : ∀ w ∈ S, localInv W.lin w = ⊥ ∧ localInv (W.tate A).lin w = ⊥

structure Adapted (H : Subgroup K.toSubgroup) (γ τ : K.toSubgroup) (l : ν → R) : Prop extends Regular A W S where
  normal : H.Normal
  closed : IsClosed (H : Set K.toSubgroup)
  inertia : inertiaOff K.toSubgroup S ⊆ H
  triv : ∀ g ∈ H, W g = 1 ∧ eps p g = 1
  central : ∀ g, τ * g * τ⁻¹ * g⁻¹ ∈ H
  scalar : eps p τ = 1 ∧ ∃ a : R, W τ = a • 1 ∧ ¬ IsOfFinOrder a
  eps_γ : eps p γ = 1
  line : IsLineMat 1 (W γ) l 0 0

structure InCoset (H : Subgroup K.toSubgroup) (γ : K.toSubgroup) : Prop extends IsNew K S Q where
  le : ∀ i, (Q i).w.D ≤ K
  frob : ∀ i, γ⁻¹ * inK K.toSubgroup (Q i).φ ∈ H

end ArtinSoluble.L.Rep
