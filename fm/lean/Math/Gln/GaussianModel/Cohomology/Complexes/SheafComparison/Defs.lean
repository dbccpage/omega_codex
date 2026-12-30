import Gln.GaussianModel.Cohomology.Complexes.Basic
import Gln.GaussianModel.Cohomology.Classes.Sheaf.Main

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function Filter RamanujanBound RamanujanBound.Variety Cx Set

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {E F G : Cx X R}
  {b b' : ℕ} {I J : Set ℤ} {j : ℤ}

variable (X) in
theorem exists_gap : ∃ c > X.width, ∀ t ≥ c, X.O.Good (t • X.pol) := by
  obtain ⟨c, h⟩ := eventually_atTop.1 (X.polarises_pol.eventually_good X.O 0)
  exact ⟨c + X.width + 1, by omega, fun t l => by simpa using h t (by omega)⟩

variable (X) in
def gap : ℕ := (exists_gap X).choose

namespace Derived

def Degrees (E : Cx X R) (b : ℕ) (J : Set ℤ) : Prop := ∀ t ≥ b, ∀ j ∉ J, E.hl (t • X.pol) j = 0

abbrev cover (E : Cx X R) (n : ℤ) (a : X.G) : X.Rep R := X.freeOn R (((H X R n).obj E).Part a) (-a)

def fromCover (E : Cx X R) {n : ℤ} {a : X.G} (h : E.hl a n ≠ ⊤) : ((Cx.of X R).obj (E.cover n a))⟦-n⟧ ⟶ E :=
  haveI := (space_H h).2
  surjInv (unit_bijective (E.cover n a) E n).2 (Rep.fromFree _ .id)

theorem unit_fromCover {n : ℤ} {a : X.G} (h : E.hl a n ≠ ⊤) :
    (show E.cover n a ⟶ _ from (unit X R n).app _) ≫ (H X R n).map (E.fromCover h) = Rep.fromFree _ .id :=
  haveI := (space_H h).2
  surjInv_eq (unit_bijective (E.cover n a) E n).2 _

inductive Cellular (b : ℕ) : Cx X R → Prop
  | zero {E : Cx X R} : IsZero E → Cellular b E
  | ext {E F G : Cx X R} : IsExt E F G → Cellular b E → Cellular b G → Cellular b F
  | free (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] [Module.Finite R V] [Module.Projective R V] {t : ℕ} (j : ℤ) :
    b ≤ t → Cellular b (((Cx.of X R).obj (X.freeOn R V (-(t • X.pol))))⟦-j⟧)

namespace Degrees

theorem mono (h : E.Degrees b I) (l : b ≤ b' := by omega) (s : ∀ j ∈ I, j ∈ J := by grind) : E.Degrees b' J :=
  fun t m j n => h t (l.trans m) j (mt (s j) n)

theorem of_iso (h : E.Degrees b J) (e : E ≅ F) : F.Degrees b J := fun t l j n => (cohomologyLength_congr e ..).symm.trans (h t l j n)

theorem zero (h : IsZero E) : E.Degrees b J := fun _ _ _ _ => Cx.isZero_iff.1 h ..

theorem shift (h : E.Degrees b I) (n : ℤ) (s : ∀ j, j + n ∈ I → j ∈ J := by grind) : Degrees (E⟦n⟧) b J :=
  fun t l j m => (cohomologyLength_shift ..).trans (h t l _ (mt (s j) m))

theorem inter (h : E.Degrees b I) (h' : E.Degrees b J) : E.Degrees b (I ∩ J) := fun t l j n => (not_and_or.1 n).elim (h t l j) (h' t l j)

theorem exactAt (h : E.Degrees b J) (n : j ∉ J) : E.ExactAt j :=
  exactAt_of_cohomologyLength_eq_zero (a := 0) X.polarises_pol ((eventually_ge_atTop b).mono fun t l => by simpa using h t l j n).frequently

variable {L : Set ℤ}

theorem ext₁ (t : IsExt E F G) (h : F.Degrees b I) (h' : G.Degrees b J) (s : ∀ j, j ∈ I ∨ j - 1 ∈ J → j ∈ L := by grind) : E.Degrees b L :=
  fun n l j m => by simpa [h n l j (by grind), h' n l (j - 1) (by grind)] using cohomologyLength_left_le_add t (n • X.pol) j

theorem ext₂ (t : IsExt E F G) (h : E.Degrees b I) (h' : G.Degrees b J) (s : ∀ j, j ∈ I ∨ j ∈ J → j ∈ L := by grind) : F.Degrees b L :=
  fun n l j m => by simpa [h n l j (by grind), h' n l j (by grind)] using cohomologyLength_middle_le_add t (n • X.pol) j

theorem ext₃ (t : IsExt E F G) (h : E.Degrees b I) (h' : F.Degrees b J) (s : ∀ j, j + 1 ∈ I ∨ j ∈ J → j ∈ L := by grind) : G.Degrees b L :=
  fun n l j m => by simpa [h n l (j + 1) (by grind), h' n l j (by grind)] using cohomologyLength_right_le_add t (n • X.pol) j

end Degrees
end Derived

theorem _root_.RamanujanBound.isFin.degrees (h : isFin _ E) : ∃ N : ℕ, E.Degrees 0 (Icc (-N) N) :=
  (exists_degrees h).imp fun _ z _ _ j n => (z j (by grind)).2 _

structure OfSheaves (K : CochainComplex (X.Rep R) ℤ) : Prop where
  sheaf (n) : (K.X n).IsSheaf
  bounded : ∃ N : ℕ, ∀ n : ℤ, N < |n| → IsZero (K.X n)

end GaussianCohomology.Cut
