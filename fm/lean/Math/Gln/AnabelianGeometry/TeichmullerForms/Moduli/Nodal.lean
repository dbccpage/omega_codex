import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Points
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Cover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
open Rigidity WithZero MulAction

structure Gluing (k E : Type) [Field k] [CommRing E] [Algebra k E] where
  partner : Point k E → Point k E
  partner_partner : ∀ P, partner (partner P) = P
  branches : Finset (Point k E)
  mem_branches : ∀ P, P ∈ branches ↔ partner P ≠ P

attribute [simp] Gluing.partner_partner

structure Coordinate (k G : Type) (n : ℕ) (E : Type) [Field k] [Group G] [CommRing E] [Algebra k E]
    [IsFunctionRing k E] [MulSemiringAction G E] where
  x : E
  expand : E →ₐ[k] Series G n k
  pole : G × Fin n ↪ Point k E
  injective : Function.Injective expand
  expand_x : expand x = Series.coord
  expand_smul : ∀ (γ : G) f, expand (γ • f) = γ • expand f
  mem_stalk_pole : ∀ i f m, f ∈ (pole i).stalk m ↔ ∀ l < -m, Series.coeff i l (expand f) = 0
  exists_pole : ∀ P : Point k E, x ∉ P.stalk 0 → ∃ i, pole i = P

namespace Gluing
variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  (X : Gluing k E)

def regular (P : Point k E) : Submodule k E :=
  P.stalk 0 ⊓ ((X.partner P).stalk 0 ⊓ LinearMap.eqLocus (X.partner P).eval P.eval)

omit [CharZero k] in
theorem mem_regular {P : Point k E} {f : E} : f ∈ X.regular P ↔
    f ∈ P.stalk 0 ∧ f ∈ (X.partner P).stalk 0 ∧ (X.partner P).eval f = P.eval f := .rfl

open Classical in
def canonical (x : E) (P : Point k E) : ℤ := P.ordDiff x + if P ∈ X.branches then 1 else 0

def IsDifferentialAt (x : E) (m : ℕ) (f : E) (P : Point k E) : Prop :=
  f ∈ P.stalk (m * X.canonical x P) ∧
    (P ∈ X.branches → (X.partner P).iteratedResidue x m f = (-1) ^ m * P.iteratedResidue x m f)

def branchesOn (c : Component k E) : Finset (Place k c.F) :=
  X.branches.preimage (Point.mk c) fun _ _ _ _ h => by simpa using h

def degree (c : Component k E) : ℤ := 2 * genus k c.F - 2 + (X.branchesOn c).card

def IsConnected : Prop := Nonempty (Component k E) ∧ ∀ s : Set (Component k E), s.Nonempty →
  (∀ P : Point k E, P.component ∈ s → (X.partner P).component ∈ s) → s = .univ

structure IsBranchPolynomial (x : E) (Δ : Polynomial k) : Prop where
  monic : Δ.Monic
  exists_point : ∀ a, Δ.IsRoot a → ∃ P, 0 < X.canonical x P ∧ P.eval x = a
  node : ∀ P ∈ X.branches, Δ.rootMultiplicity (P.eval x) = 2
  smooth : ∀ P ∉ X.branches, 0 < P.ordDiff x → Δ.rootMultiplicity (P.eval x) = 1

variable (G : Type) [Group G] [MulSemiringAction G E] [SMulCommClass G k E]

structure IsAdmissible : Prop where
  partner_smul : ∀ (γ : G) P, X.partner (γ • P) = γ • X.partner P
  free : ∀ P ∉ X.branches, ∀ γ : G, γ • P = P → γ = 1
  smul_ne_partner : ∀ P ∈ X.branches, ∀ γ : G, γ • P ≠ X.partner P

structure IsStable (g : ℕ) : Prop where
  connected : X.IsConnected
  degree_pos : ∀ c, 0 < X.degree c
  sum_degree : ∑ c, X.degree c = Nat.card G * (2 * g - 2)

structure IsSimplyBranched (x : E) : Prop where
  regular : ∀ P ∈ X.branches, x ∈ X.regular P
  node : ∀ P ∈ X.branches, P.ordDiff x + 1 = Nat.card (stabilizer G P)
  smooth : ∀ P ∉ X.branches, P.ordDiff x ≤ 1
  conjugate : ∀ P Q, 0 < X.canonical x P → 0 < X.canonical x Q → P.eval x = Q.eval x →
    ∃ γ : G, γ • P = Q ∨ γ • X.partner P = Q

variable {G} [Fintype G] {n : ℕ} (j : Coordinate k G n E) (W : Cover G n k)

structure Presents : Prop where
  range_eq : j.expand.range = W.fractions
  finite : ∀ P ∈ X.branches, j.x ∈ P.stalk 0
  mem_ring : ∀ f, j.expand f ∈ W.ring ↔ ∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ X.regular P

structure Models (Δ : Polynomial k) : Prop extends X.Presents j W where
  admissible : X.IsAdmissible G
  simple : X.IsSimplyBranched G j.x
  branch : X.IsBranchPolynomial j.x Δ

end Gluing
end MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
