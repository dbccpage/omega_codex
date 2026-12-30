import Gln.GaussianModel.ArthurParameters.Chow.Main
import Gln.GaussianModel.ArthurParameters.Satake.WordLattice
import Gln.GaussianModel.ArthurParameters.BottSamelson.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Trace
open RamanujanBound Variety Chow Satake Word Cartan Set
open scoped MatrixGroups LaurentSeries
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {X X' Y Y' : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective]

def hull (p : X.Point → Prop) : Set X.Point := {x | ∀ y ≥ x, IsMax y → p y}

theorem upper_hull (p : X.Point → Prop) : IsUpperSet (hull p) := fun _ _ l h y a => h y (l.trans a)

theorem mem_hull {p : X.Point → Prop} {x} (c : IsMax x) : x ∈ hull p ↔ p x := ⟨fun h => h x le_rfl c, fun h _ l _ => c.eq_of_le l ▸ h⟩

theorem hull_mono {p p' : X.Point → Prop} (h : ∀ x, IsMax x → p x → p' x) : hull p ⊆ hull p' := fun _ m y l c => h y c (m y l c)

theorem mapsTo_hull {S} {f : Y.Point → X.Point} {p} (m : IsMap S f) (h : ∀ y ∈ S, IsMax y → p (f y)) : MapsTo f S (hull p) := fun _ a _ l c =>
  have ⟨y, l, c, e⟩ := m.exists_closed a l c; e ▸ h y (m.upper l a) c

variable {u w w' : List C.Node}

variable (G w) in
def pt (m : Gal k) : (G.B w k).Point := ((G.model w k).coords m).pt

@[simp] theorem isMax_pt (m : Gal k) : IsMax (pt G w m) := Coords.isMax_pt _

theorem exists_pt {x : (G.B w k).Point} (c : IsMax x) : ∃ m, pt G w m = x := by
  obtain ⟨v, rfl⟩ := Point.exists_coords c
  obtain ⟨m, rfl⟩ := (G.model w k).coords_surjective v
  exact ⟨m, rfl⟩

def ch (j : ℕ) (x : (G.B w k).Point) : GL n k⸨X⸩ ⧸ G.I (Chevalley.loop k) := G.chamber w (Classical.epsilon (pt G w · = x)) j

theorem pt_eq_iff {m m' : Gal k} : pt G w m' = pt G w m ↔ G.SameChambers w m m' w.length := G.pt_eq_iff _ le_rfl

theorem chamber_point {j} (l : j ≤ w.length) (m : Gal k) : ch j (pt G w m) = G.chamber w m j :=
  (QuotientGroup.eq.2 (pt_eq_iff.1 (Classical.epsilon_spec (p := (pt G w · = pt G w m)) ⟨m, rfl⟩) j l)).symm

@[simp] theorem word_chamber_zero (x : (G.B w k).Point) : ch 0 x = (1 : GL n (LaurentSeries k)) := rfl

theorem chamber_ext {x y : (G.B w k).Point} (c : IsMax x) (d : IsMax y) (h : ∀ j ≤ w.length, ch j x = ch j y) : x = y := by
  obtain ⟨⟨m, rfl⟩, m', rfl⟩ := And.intro (exists_pt c) (exists_pt d)
  exact pt_eq_iff.2 fun j l => QuotientGroup.eq.1 (by rw [← chamber_point l, ← chamber_point l, h j l])

def Meets (j j' : ℕ) (y : ((G.B w k).prod (G.B w' k)).Point) : Prop := ch j ((Variety.fst _ _).pt y) = ch j' ((Variety.snd _ _).pt y)

abbrev Ends (y : ((G.B w k).prod (G.B w' k)).Point) : Prop := Meets w.length w'.length y

def unit {d : ℕ} (j : ℕ) : Fin d → ℤ := fun i => if i.1 = j then 1 else 0

def comb {A : Type} [AddCommGroup A] {d : ℕ} (f : ℕ → A) : (Fin d → ℤ) →+ A :=
  .mk' (fun g => ∑ j, g j • f j) (by simp [add_smul, Finset.sum_add_distrib])

theorem comb_unit {A : Type} [AddCommGroup A] {d j : ℕ} (f : ℕ → A) (l : j < d) : comb (d := d) f (unit j) = f j := by
  rw [comb, AddMonoidHom.mk'_apply, Fintype.sum_eq_single ⟨j, l⟩] <;> simp +contextual [unit, Fin.ext_iff]

theorem unit_eq {d} (j : Fin d) : unit j = Pi.single j 1 := by ext; simp [unit, Pi.single_apply, Fin.ext_iff]

theorem unit_ext {A : Type} [AddCommGroup A] {d : ℕ} {e f : (Fin d → ℤ) →+ A} (h : ∀ j < d, e (unit j) = f (unit j)) : e = f := by
  ext j; simpa [unit_eq] using h j j.2

def line : List C.Node → List Bool → ℕ → Frac ι
  | s :: _, b :: _, 0 => if b then root s.aff else 0
  | s :: w, b :: l, j + 1 => step s.aff b • line w l j
  | _, _, _ => 0

def bundle (ε : Satake.Sub w) : (Fin w.length → ℤ) →+ Frac ι := comb (line w ε.1)

def tangent (ε : Satake.Sub w) : Frac ι := (-1) ^ w.length * euler w ε.1

def Localises {I : Type} [Fintype I] (z : Chow.Cycle Y) (ev : I → Y.G →+ Frac ι) (μ : I → Frac ι) : Prop :=
  ∀ P, HasValue (MvPolynomial.aeval 0) (∑ i, μ i * Sym.lift (ev i) P) (degree z P)

def HasClass (z : Chow.Cycle (G.B w k)) (v : Satake.Sub w → Frac ι) : Prop := Localises z bundle fun ε => v ε / tangent ε

def Represents (z : Chow.Cycle ((G.B u k).prod (G.B w k))) (φ : Mat u w) : Prop :=
  Localises z (fun ε : Satake.Sub u × Satake.Sub w => (bundle ε.1).coprod (bundle ε.2)) fun ε => φ ε.2 ε.1 / tangent ε.2

end ArthurParameters.Trace
