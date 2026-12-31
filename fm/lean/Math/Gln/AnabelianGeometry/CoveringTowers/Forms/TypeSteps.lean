import Gln.AnabelianGeometry.CoveringTowers.Forms.Types

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms

open Matrix Topology

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}}

variable (p G) in
def SatisfiesTate : Prop :=
  ∀ (H : OpenSubgroup G) (c : H → H → (PadicAlgCl p)ˣ) (n : ℕ), 0 < n → (∀ x y, c x y ^ n = 1) →
    IsLocallyConstant (Function.uncurry c) → (∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) →
    ∃ b : H → (PadicAlgCl p)ˣ, IsLocallyConstant b ∧ ∀ x y, c x y * b (x * y) = b x * b y

variable (p) in
structure OpenRep (H : OpenSubgroup G) where
  dim : ℕ
  rep : H.toSubgroup →ₜ* Matrix (Fin dim) (Fin dim) (PadicAlgCl p)

def OpenRep.character {H : OpenSubgroup G} (R : OpenRep p H) : G → PadicAlgCl p :=
  Function.extend Subtype.val (fun γ => (R.rep γ).trace) 0

def OpenRep.IsReducible {H : OpenSubgroup G} (R : OpenRep p H) : Prop :=
  ∃ A B : OpenRep p H, 0 < A.dim ∧ 0 < B.dim ∧ R.character = A.character + B.character

variable (ρ : FullRepresentation p g G) {X : Level p g k G} (Θ : ArtinSystem p X)
  (R : ∀ i, OpenRep p (Θ.type i).base)

def inducedFamily : Family p X.group := fun N e =>
  Θ.sum N (fun i γ => (R i).character (γ⁻¹ * X.proj e * γ)) e

def HasDimensions : Prop :=
  ∀ i, ¬ (Θ.type i).IsTrivialOn X.kernel → (R i).dim = (2 * g - 2) * (Θ.type i).dim

def HasDeterminants : Prop :=
  ∀ i, ¬ (Θ.type i).IsTrivialOn X.kernel → ∀ γ,
    ((R i).rep γ).det = algebraMap ℚ_[p] _ (ρ.multiplier γ : ℤ_[p]) ^ (g - 1)

variable (X)

structure InductionStep : Prop where
  finite : ∀ (Θ : ArtinSystem p X) (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel →
    {i | (Θ.type i).IsTrivialOn N}.Finite
  character : ∀ (Θ : ArtinSystem p X) R (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel →
    ∃ (n : ℕ) (r : X.group →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      (∀ x ∈ N, r x = 1) ∧ ∀ e, inducedFamily Θ R N e = (r e).trace
  invariants : ∀ (Θ : ArtinSystem p X) R (N' N : Subgroup X.group) [N'.Normal] [N.Normal],
    IsOpenIn N' X.kernel → N' ≤ N → N ≤ X.kernel →
    inducedFamily Θ R N = eigenspaceTrace (inducedFamily Θ R N') N' (1 : N →* PadicAlgCl p)
  deck : ∀ (Θ : ArtinSystem p X) R, HasDimensions Θ R → inducedFamily Θ R X.kernel 1 = 2 * g →
    ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel → ∀ x ∈ X.kernel,
      (x ∈ N → inducedFamily Θ R N x = 2 + (2 * g - 2) * N.relIndex X.kernel) ∧
      (x ∉ N → inducedFamily Θ R N x = 2)
  irreducible : ∀ (Θ : ArtinSystem p X) R (U : Cover X) (χ : U.subgroup →* PadicAlgCl p) (n : ℕ),
    IsOpen (χ.ker : Set U.subgroup) →
    IsIrreducibleCharacter (characterStabilizer χ) n ((inducedFamily Θ R).member χ) →
    ∀ i, (Θ.type i).Contains χ → ¬ (R i).IsReducible

structure DecompositionStep : Prop where
  exists_system : SatisfiesTate p G → Nonempty (ArtinSystem p X)
  exists_components : ∀ (Θ : ArtinSystem p X) V, IsIntegralFamily ρ X V →
    ∃ R, HasDimensions Θ R ∧ Agree X V (inducedFamily Θ R)

def DeterminantStep (X : Level p g 1 G) : Prop :=
  ∀ V, IsIntegralFamily ρ X V → (IsUnimodular ρ X V ↔ ∃ (Θ : ArtinSystem p X) (R : _), Θ.IsSplit ∧
    HasDimensions Θ R ∧ HasDeterminants ρ Θ R ∧ Agree X V (inducedFamily Θ R))

def HasIntegerTraces (V : Family p X.group) : Prop :=
  ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel → ∀ n : ℕ,
    Dense {e : X.group | ∃ (q : ℕ) (s : Multiset (PadicAlgCl p)), IsPrimePow q ∧
      ρ.multiplier (X.proj e) = q ∧ (∀ j : ℕ, V N (e ^ j) = (s.map (· ^ j)).sum) ∧
      (∀ α ∈ s, IsIntegral ℤ α ∧ ∀ ι : PadicAlgCl p →+* ℂ, ‖ι α‖ = √(q : ℝ)) ∧
      ∀ x ∈ X.kernel, ∀ j ∈ Finset.Icc 1 n, ∃ m : ℤ, V N (x * e ^ j) = m}

def UnimodularStep (X : Level p g 1 G) : Prop :=
  ∀ L : Lift X, HasIntegerTraces ρ X L.family → IsUnimodular ρ X L.family

end MainClauses.AnabelianReciprocity.Tower.Forms
