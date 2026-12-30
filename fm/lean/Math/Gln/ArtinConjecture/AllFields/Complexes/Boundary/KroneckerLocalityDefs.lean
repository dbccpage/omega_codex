import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernelDefs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.DirectSum
noncomputable section
open scoped Classical
namespace ArtinAllFields.Bd.Loc
open Matrix Kron
open Ch (cob cup)
open Cx (Af Pl idem integ wild)
variable {K J J₂ J' R Q : Type} [Field K] [NumberField K] [Fintype J] [DecidableEq J] [Fintype J₂] [DecidableEq J₂] [Fintype J'] [DecidableEq J']
  [CommRing R] [AddCommGroup Q] [TopologicalSpace Q] (p : ℕ) (P : Set (Pl K)) (χ : Kˣ →* R) (e : J₂ ⊕ J' ≃ J) (lo : Set J')

def wt : J → ℕ := sumVec e (1, fun j => if j ∈ lo then 0 else 2)

structure IsTri (γ : GL J K) (γ₂ : GL J₂ K) : Prop where
  tri : γ.val.BlockTriangular (wt e lo)
  mid : ∀ i j, γ.val (e (.inl i)) (e (.inl j)) = γ₂.val i j

def IsUni (γ : GL J K) : Prop := ∀ i j, wt e lo j ≤ wt e lo i → γ.val i j = if i = j then 1 else 0

def infl (F : Submodule K (J₂ → K)) : Submodule K (J → K) := AffineCocycles.sumSub e F (Ch.vanish K K loᶜ)

def fibre : Submodule (Af K) (J' → Af K) where
  carrier := {x | (∀ j ∈ lo, idem P * x j = 0) ∧ ∀ j ∉ lo, idem Pᶜ * x j = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual [mul_add]
  smul_mem' r x := by simp +contextual [mul_left_comm _ r]

variable (K J J₂) in
abbrev TVx : Type := GL J K × GL J K × LVx K J₂

def triSite : Site (TVx K J J₂) (J → Af K) R where
  allowed s := ∀ v ∈ s, v.2.1.val.BlockTriangular (wt e lo)
  dom := .univ
  supp s := stable P (s.map fun v => infl e lo v.2.2.2)
  sym := {x | ∃ γ γ₂, IsTri e lo γ γ₂ ∧ x = (fun v => (γ * v.1, γ * v.2.1, actVx γ₂ v.2.2), act P γ, χ γ.det)}

variable (g : ℕ) (j : Q →+ J' → Af K) (T : List (GL J K) → (J₂ → Af K) → Set Q → R)

def alongFib (s : List (GL J K)) (U : Set (J → Af K)) (y : J₂ → Af K) : R := T s y {q | sumVec e (y, j q) ∈ U}

structure IsFibTrace : Prop where
  deg : ∀ s, s.length ≠ g + 1 → T s = 0
  dist : ∀ s y, IsDist .univ (T s y)
  smooth : ∀ s V, IsTest .univ V → IsLocallyConstant (T s · V)
  closed : ∀ s y V, IsTest .univ V → cob (T · y V) s = 0
  tame : ∀ s y V z, IsTest .univ V → idem (wild p K) • j z = 0 → T s y ((z + ·) '' V) = T s (idem (wild p K) • y) V
  eqv : ∀ γ γ₂, IsTri e lo γ γ₂ → ∀ s y U, (∀ δ ∈ s, δ.val.BlockTriangular (wt e lo)) → IsTest .univ U →
    χ γ.det * alongFib e j T (s.map (γ * ·)) (act P γ '' U) (act P γ₂ y) = χ γ₂.det * alongFib e j T s U y
  monic : ∀ (N : Type) [AddCommGroup N] (π : N →+ Q) (ν : N → GL J K) y, DenseRange π → (∀ a, IsUni e lo (ν a)) →
    (∀ a, act P (ν a) (sumVec e (y, 0)) = sumVec e (y, j (π a))) → ∀ m : ℤ, ∃ (t : Fin g → N) (V : AddSubgroup Q),
      IsTest .univ (V : Set Q) ∧ (∀ i, π (t i) ∈ V) ∧ (p : R) ∣ kuhn (T · y V) (fun I => ν (∑ i ∈ I, t i)) - m

def defect (c : List (Vx K J) → Set (J → Af K) → R) (c₂ : List (Vx K J₂) → Set (J₂ → Af K) → R) (s : List (TVx K J J₂)) (U : Set (J → Af K)) : R :=
  c (s.map fun v => ((v.1, infl e lo v.2.2.2), 0)) U -
    cup g (fun s : List (TVx K J J₂) => integ (c₂ (s.map (·.2.2, 0)))) (fun s => alongFib e j T (s.map (·.2.1))) s U

end ArtinAllFields.Bd.Loc
