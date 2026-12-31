import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.IntersectionNumbers
import Gln.GaussianModel.AllRanks.Chain.Fixed
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Adeles

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit FormsAsCovers.Graph
open GaussianFoundations.Ideles (Adele)

class Values (E : Type*) extends AddCommGroup E, Lattice E, Module ℝ E, IsOrderedAddMonoid E, IsOrderedModule ℝ E where
  archimedean {x y : E} : (∀ ε : ℝ, 0 < ε → x ≤ ε • y) → x ≤ 0
  exists_unit (x : ℕ → E) : ∃ C : E, ∀ i, ∃ r : ℝ, |x i| ≤ r • |C|

instance : Values ℝ where
  archimedean {x y} h := ge_of_tendsto (f := (· * y)) (x := nhdsWithin 0 (.Ioi 0))
    (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_mul_const y).tendsto' _ _ (zero_mul y))) (eventually_nhdsWithin_of_forall h)
  exists_unit x := ⟨1, fun i => ⟨|x i|, by simp⟩⟩

variable {P : Type} {n : ℕ}

def legs (c : Chain n) (N : ℕ) : ℝ := c.z + c.mirror.z + c.zp N + c.mirror.zp N

def Small (c : P → Chain n) (u : P → ℝ) : Prop := ∃ N ≠ 0, ∃ C ≥ 0, ∀ p, |u p| ≤ C * legs (c p) N

structure Support (P : Type) (n : ℕ) where
  chain : P → Chain n
  band : P → ℝ
  band_nonneg (p) : 0 ≤ band p
  cells : Set (P → ℝ)
  nonempty : cells.Nonempty
  directed : DirectedOn (· ≥ ·) cells

def Apart (a Z : P → ℝ) (l : Multiset (P → ℝ)) : Prop := ∀ p, a p ≤ Z p ∨ ∃ u ∈ l, |u p| ≤ Z p

namespace Support
variable (S : Support P n)

def Null (l : Multiset (P → ℝ)) : Prop := ∃ a ∈ S.cells, ∃ Z, Small S.chain Z ∧ Apart a Z l

def Within (a : P → ℝ) (R : ℝ) (l : Multiset (P → ℝ)) : Prop := ∃ Z, Small S.chain Z ∧ Apart a (R • S.band + Z) l

def Vertical (l : Multiset (P → ℝ)) : Prop := ∃ a ∈ S.cells, ∃ R, S.Within a R l

variable [Divisors P]

def Convex (u : P → ℝ) : Prop := ∃ v, IsConvex v ∧ Small S.chain (u - v)

def Dom (H u : P → ℝ) : Prop := S.Convex (H + u) ∧ S.Convex (H - u)

def IsDiv (u : P → ℝ) : Prop := ∃ H v, Dominates H v ∧ Small S.chain (u - v)

structure Proper (l : Multiset (P → ℝ)) : Prop where
  div : ∀ u ∈ l, S.IsDiv u
  vertical : S.Vertical l

end Support

structure Degree [Divisors P] (S : Support P n) (E : Type*) [Values E] where
  deg : Multiset (P → ℝ) → E
  add {u v l} : S.Proper (u ::ₘ l) → S.Proper (v ::ₘ l) → deg ((u + v) ::ₘ l) = deg (u ::ₘ l) + deg (v ::ₘ l)
  smul {u l} (r : ℝ) : S.Proper (u ::ₘ l) → deg ((r • u) ::ₘ l) = r • deg (u ::ₘ l)
  null {l} : (∀ u ∈ l, S.IsDiv u) → S.Null l → deg l = 0
  flat {u v l} : S.Proper l → IsConvex u → IsConvex v → S.Null ((u + v) ::ₘ l) → deg (u ::ₘ l) = 0
  bound {a} : a ∈ S.cells → ∀ (k : ℕ) (R : ℝ) (H : P → ℝ), ∃ C : E, ∀ l m, (l + m).card ≤ k → (∀ u ∈ l, 0 ≤ u) → S.Within a R l →
    (∀ u ∈ l + m, S.Dom H u) → |deg (l + m)| ≤ C

variable (n) [HasField n]

abbrev AdelicVector : Type := Fin (frank n) → Adele (Fld n)

abbrev Frame (j : ℕ) : Type := Fin j → AdelicVector n

end FormsAsCovers.Boundary
