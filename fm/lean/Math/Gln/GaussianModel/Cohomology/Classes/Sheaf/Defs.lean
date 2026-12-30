import Gln.GaussianModel.Cohomology.Classes.ModuleProduct
import Gln.GaussianModel.Cohomology.Rank.Defs
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Regularity
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Defs

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function GaussianCohomology Finset

variable {k : Type} [Field k] (X : Variety k) {Λ : Type} [Ring Λ] [Algebra k Λ]

section
variable [X.Projective]

theorem exists_polarising_system : ∃ (n : ℕ) (S : X.System (Fin n)), X.Polarises S.deg := by
  obtain ⟨h, p, g⟩ := X.exists_polarises_generated
  obtain ⟨n, S, rfl⟩ := g.exists_fin
  exact ⟨n, S, p⟩

@[irreducible] def width : ℕ := X.exists_polarising_system.choose

theorem exists_coordinates : ∃ S : X.System (Fin X.width), X.Polarises S.deg := by
  unfold width; exact X.exists_polarising_system.choose_spec

@[irreducible] def coordinates : X.System (Fin X.width) := X.exists_coordinates.choose

abbrev pol : X.G := X.coordinates.deg

theorem polarises_pol : X.Polarises X.pol := by unfold pol coordinates; exact X.exists_coordinates.choose_spec
theorem ample_pol : X.Ample X.pol := X.polarises_pol.ample
theorem generated_pol : X.Generated X.pol := .of_forms X.coordinates.mem X.coordinates.irr_le

end

namespace Rep
variable {X} (E F G : X.Rep Λ)

def Like : Prop := Nonempty (E.H 0 ≅ F.H 0)

def Short : Prop := ∃ (E' F' G' : X.Rep Λ) (u : E' ⟶ F') (v : F' ⟶ G'), Tor.Short u.mod v.mod ∧ E.Like E' ∧ F.Like F' ∧ G.Like G'

structure Fine (g : X.G) : Prop where
  higher (i : ℕ) : E.cohomologyDegreePart (i + 1) g = ⊥
  finite : Module.Finite Λ ((E.H 0).Part g)
  projective : Module.Projective Λ ((E.H 0).Part g)

def RegularFrom (h g : X.G) : Prop := ∀ n : ℕ, E.Fine (g + n • h)

def IsSheaf : Prop := ∃ h g, X.Ample h ∧ E.RegularFrom h g

def IsFree : Prop := ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : Module Λ V) (_ : IsScalarTower k Λ V) (_ : Module.Finite Λ V)
  (_ : Module.Projective Λ V) (g : X.G), E.Like (X.freeOn Λ V g)

def Syzygy : X.Rep Λ → ℕ → Prop
  | E, 0 => E.IsSheaf
  | E, n + 1 => ∃ L Q : X.Rep Λ, E.Short L Q ∧ L.IsFree ∧ Q.Syzygy n

def AdditiveOn {B : Type*} [AddCommGroup B] (P : X.Rep Λ → Prop) (μ : X.Rep Λ → B) : Prop :=
  ∀ ⦃E F G : X.Rep Λ⦄, E.Short F G → P E → P F → P G → μ F = μ E + μ G

abbrev Additive {B : Type*} [AddCommGroup B] (μ : X.Rep Λ → B) : Prop := AdditiveOn IsSheaf μ

abbrev Standard [X.Projective] : Prop := E.RegularFrom X.pol 0

variable {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R)

def dimH (i : ℕ) (g : X.G) : ℝ := rdim R ((E.H i).Part g)

variable [X.Projective]

def total (g : X.G) : ℝ := ∑ i ∈ range X.width, E.dimH i g

def chi (g : X.G) : ℝ := ∑ i ∈ range X.width, (-1) ^ i * E.dimH i g

def size : ℝ := ∑ n ∈ range X.width, E.total (n • X.pol)

inductive Built (P : X.Rep R → Prop) : X.Rep R → ℝ → Prop
  | of {E c} : E.IsSheaf → P E → E.size ≤ c → Built P E c
  | left {E F G a b c} : Short E F G → Built P F a → Built P G b → a + b ≤ c → Built P E c
  | middle {E F G a b c} : Short E F G → Built P E a → Built P G b → a + b ≤ c → Built P F c
  | right {E F G a b c} : Short E F G → Built P E a → Built P F b → a + b ≤ c → Built P G c
  | null {E : X.Rep R} {c} : X.Null E → 0 ≤ c → Built P E c

end Rep

variable {X} in
class Map.FiniteTor {Y : Variety k} (f : Map Y X) : Prop where
  out : ∃ d, ∀ (V : X.Mod) (i : ℕ), d < i → Y.Null (f.tor V i)

end RamanujanBound.Variety
