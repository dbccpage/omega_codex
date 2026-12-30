import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices

open PadicHodge
open scoped TensorProduct Topology
noncomputable section
namespace ArtinAllFields.SL.Loc
variable {p : ℕ} [Fact p.Prime]

variable (p) in
structure Base where
  H : Subgroup (Γ p)
  isOpen : IsOpen (H : Set (Γ p))
  f : ℕ
  f_pos : 0 < f
  frob : H
  deg_frob : Deg frob.val 0 f
  f_dvd : ∀ g ∈ H, ∀ k, Deg g 0 k → f ∣ k

@[ext] structure Pt (F : Base p) (N : ℕ) where
  ρ : F.H →ₜ* GL (Fin N) (Qp p)
  χ : Fin N → F.H →ₜ* (Qp p)ˣ
  u : Fin N → (Qp p)ˣ
  χ_frob : ∀ i, χ i F.frob = 1
  ρ_small : ∀ g i j, ‖((ρ g).val - 1) i j‖ < 1
  χ_small : ∀ i g, ‖(χ i g).val - 1‖ < 1

abbrev Coord (F : Base p) (N : ℕ) : Type := (F.H × Fin N × Fin N) ⊕ (Fin N × F.H) ⊕ Fin N

variable {F : Base p} {N : ℕ}

def Pt.coord (z : Pt F N) : Coord F N → Qp p
  | .inl (g, i, j) => (z.ρ g).val i j
  | .inr (.inl (i, g)) => z.χ i g
  | .inr (.inr i) => z.u i

instance : TopologicalSpace (Pt F N) := .induced Pt.coord inferInstance

def Pt.Conj (z z' : Pt F N) : Prop := z'.χ = z.χ ∧ z'.u = z.u ∧ ∃ Y : GL (Fin N) (Qp p), ∀ g, z'.ρ g = Y * z.ρ g * Y⁻¹

def Stable (S : Set (Pt F N)) : Prop := ∀ z ∈ S, ∀ z', z.Conj z' → z' ∈ S

variable (F N) in
def ball (r C : ℝ) : Set (Pt F N) := {z | (∀ g i j, ‖((z.ρ g).val - 1) i j‖ ≤ r) ∧ (∀ i g, ‖(z.χ i g).val - 1‖ ≤ r) ∧
  ∀ i, ‖(z.u i).val‖ ≤ C ∧ ‖(z.u i).val‖⁻¹ ≤ C}

variable (F N) in
structure Family where
  E : PadicCoeffField p
  [finite : FiniteDimensional ℚ_[p] E]
  A : Type
  [ring : CommRing A]
  [algebra : Algebra (OE E) A]
  [isLocal : IsLocalRing A]
  [noetherian : IsNoetherianRing A]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [residue : Finite (IsLocalRing.ResidueField A)]
  reduced : ∀ a : A, (∀ x : A →ₐ[OE E] Qp p, x a = 0) → a = 0
  ρ : F.H →* GL (Fin N) A
  χ : Fin N → F.H →* Aˣ
  u : Fin N → A
  m : ℕ
  u_dvd : ∀ i, ∃ k : ℕ, u i ∣ (p : A) ^ k
  pt : (A →ₐ[OE E] Qp p) → Pt F N
  pt_ρ : ∀ x g i j, ((pt x).ρ g).val i j = x ((ρ g).val i j)
  pt_χ : ∀ x i g, ((pt x).χ i g).val = x (χ i g)
  pt_u : ∀ x i, (p : Qp p) ^ m * (pt x).u i = x (u i)

attribute [instance] Family.finite Family.ring Family.algebra Family.isLocal Family.noetherian Family.complete Family.residue

namespace Family
variable (𝓕 : Family F N)

def points : Set (Pt F N) := Set.range 𝓕.pt

def Inner : Prop := ∃ π : OE 𝓕.E, ‖π.val‖ < 1 ∧ (∀ g i j, algebraMap _ 𝓕.A π ∣ ((𝓕.ρ g).val - 1) i j) ∧
  ∀ i g, algebraMap _ 𝓕.A π ∣ (𝓕.χ i g).val - 1

abbrev Fn : Type := Qp p ⊗[OE 𝓕.E] 𝓕.A

def eval (x : 𝓕.A →ₐ[OE 𝓕.E] Qp p) : 𝓕.Fn →ₐ[Qp p] Qp p :=
  Algebra.TensorProduct.lift (AlgHom.id _ _) x fun _ _ => Commute.all _ _

def Irred : Prop := IsDomain 𝓕.Fn

def deriv (t : 𝓕.A →ₐ[OE 𝓕.E] DualNumber (Qp p)) : Coord F N → Qp p
  | .inl (g, i, j) => (t ((𝓕.ρ g).val i j)).snd
  | .inr (.inl (i, g)) => (t (𝓕.χ i g)).snd
  | .inr (.inr i) => (t (𝓕.u i)).snd / (p : Qp p) ^ 𝓕.m

end Family

def Closed (S : Set (Pt F N)) : Prop :=
  ∀ 𝓕 : Family F N, 𝓕.Inner → ∃ I : Set 𝓕.Fn, ∀ x, 𝓕.pt x ∈ S ↔ ∀ a ∈ I, 𝓕.eval x a = 0

def Joined (S : Set (Pt F N)) (z z' : Pt F N) : Prop :=
  ∃ 𝓕 : Family F N, 𝓕.Irred ∧ 𝓕.points ⊆ S ∧ z ∈ 𝓕.points ∧ z' ∈ 𝓕.points

def DimGe (d : ℕ) (S : Set (Pt F N)) (z : Pt F N) : Prop :=
  ∃ 𝓕 : Family F N, IsDomain 𝓕.A ∧ Function.Injective 𝓕.pt ∧ (d + 1 : ℕ) ≤ ringKrullDim 𝓕.A ∧ 𝓕.points ⊆ S ∧ z ∈ 𝓕.points

def tangent (S : Set (Pt F N)) (z : Pt F N) : Submodule (Qp p) (Coord F N → Qp p) :=
  Submodule.span _ {v | ∃ (𝓕 : Family F N) (t : 𝓕.A →ₐ[OE 𝓕.E] DualNumber (Qp p)), 𝓕.Inner ∧ 𝓕.points ⊆ S ∧
    𝓕.pt ((TrivSqZeroExt.fstHom _ _ _).comp t) = z ∧ v = 𝓕.deriv t}

def TanLe (d : ℕ) (S : Set (Pt F N)) (z : Pt F N) : Prop := Module.rank (Qp p) (tangent S z) ≤ d

structure SmoothAt (d : ℕ) (S : Set (Pt F N)) (z : Pt F N) : Prop where
  dim : DimGe d S z
  tan : TanLe d S z

end ArtinAllFields.SL.Loc
