import Gln.AnabelianGeometry.CoveringTowers.Statement

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix

variable (p : ℕ) [Fact p.Prime] {Δ Δ' : Type} [Group Δ] [TopologicalSpace Δ] [Group Δ']
  [TopologicalSpace Δ'] {G : ProfiniteGrp.{0}} (X : Extension Δ G)

structure ArtinType where
  base : OpenSubgroup G
  dim : ℕ
  rep : base.toSubgroup.comap X.proj.toMonoidHom →* Matrix (Fin dim) (Fin dim) (PadicAlgCl p)
  isOpen_ker : IsOpen {e | rep e = 1}

namespace ArtinType

variable {p X} (θ : ArtinType p X)

abbrev domain : Subgroup X.group := θ.base.toSubgroup.comap X.proj.toMonoidHom

def character : X.group → PadicAlgCl p := Function.extend Subtype.val (fun e => (θ.rep e).trace) 0

def IsTrivialOn (N : Subgroup X.group) : Prop := ∀ e : θ.domain, e.1 ∈ N → θ.rep e = 1

def Contains {U : Subgroup X.group} (χ : U →* PadicAlgCl p) : Prop :=
  ∃ (h : X.group) (v : Fin θ.dim → PadicAlgCl p), v ≠ 0 ∧
    ∀ u : U, ∃ hu : h⁻¹ * u * h ∈ θ.domain, θ.rep ⟨_, hu⟩ *ᵥ v = χ u • v

end ArtinType

structure ArtinSystem where
  index : Type
  type : index → ArtinType p X
  dim_pos : ∀ i, 0 < (type i).dim
  irreducible : ∀ i, IsIrreducibleCharacter X.kernel (type i).dim (type i).character
  stabilizer : ∀ i e, (∀ x ∈ X.kernel, (type i).character (e⁻¹ * x * e) = (type i).character x) →
    e ∈ (type i).domain
  complete : ∀ (n : ℕ) (r : X.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), 0 < n →
    IsOpen {x | r x = 1} → Submodule.span (PadicAlgCl p) (Set.range r) = ⊤ →
    ∃! i, ∃ e, ∀ x, (r x).trace = (type i).character (e⁻¹ * x * e)

variable {p X}

def ArtinSystem.sum (Θ : ArtinSystem p X) (N : Subgroup X.group) (a : Θ.index → G → PadicAlgCl p)
    (e : X.group) : PadicAlgCl p :=
  ∑ᶠ (i) (_ : (Θ.type i).IsTrivialOn N) (h : X.group ⧸ (Θ.type i).domain),
    (Θ.type i).character (h.out⁻¹ * e * h.out) * a i (X.proj h.out)

def ArtinSystem.IsSplit (Θ : ArtinSystem p X) : Prop :=
  ∃ s : G →ₜ* X.group, (∀ γ, X.proj (s γ) = γ) ∧ ∀ i, (Θ.type i).IsTrivialOn s.toMonoidHom.range

variable (p) in
def Extension.Surjection.family {Y : Extension Δ' G} (f : Y.Surjection X) : Family p X.group :=
  fun N e => homologyTrace p (N.comap f.hom.toMonoidHom) (Function.surjInv f.surjective e)

end MainClauses.AnabelianReciprocity.Tower
