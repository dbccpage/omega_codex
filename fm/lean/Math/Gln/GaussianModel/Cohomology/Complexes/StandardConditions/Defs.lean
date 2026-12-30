import Gln.GaussianModel.Cohomology.Complexes.Basic
import Gln.GaussianModel.Ramanujan.Module.Defs

noncomputable section
namespace GaussianCohomology.Cut.Polar
open CategoryTheory Limits RamanujanBound RamanujanBound.Variety

variable {k : Type} [Field k] {X Y : Variety k} {r : ℕ} (S : Polar X r)

def Regular (m : ℕ) : Prop := ∀ n ≥ m, ∀ i, (X.O.H (i + 1)).deg (n • S.deg) = ⊥

structure Over (T : Polar Y r) (f : Map Y X) (S : Polar X r) : Prop where
  deg : f.deg S.deg = T.deg
  val (i) : f.ring (S.val i) = T.val i

@[simps] def comap (f : Map Y X) (p : Y.Polarises (f.deg S.deg)) : Polar Y r where
  deg := f.deg S.deg
  val i := f.ring (S.val i)
  mem i := f.map_mem (S.mem i)
  irr_le := f.irr_le.trans <| Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono S.irr_le).trans <| (Ideal.map_radical_le _).trans <| by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  polarises := p

theorem over_comap (f : Map Y X) (p) : (S.comap f p).Over f S := ⟨rfl, fun _ => rfl⟩

variable [X.Projective] (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R]

variable {R} in
def size (E : Cx X R) : ℝ := (esize ((S.toLarge R).obj E)).toReal

variable [NeZero r]

def U : Cx X R ⥤ (Axes.lines r).Large R := S.toLarge R ⋙ S.axes.U R

instance : (S.U R).CommShift ℤ := inferInstanceAs ((S.toLarge R ⋙ S.axes.U R).CommShift ℤ)
instance : (S.U R).IsTriangulated := inferInstanceAs (S.toLarge R ⋙ S.axes.U R).IsTriangulated
instance : KeepsFin (S.U R) := ⟨fun h => KeepsFin.fin (F := S.axes.U R) (KeepsFin.fin h)⟩

variable {R}

structure Standard (s : Scale r) (σ : Stability (FiniteComplexes X R)) : Prop where
  Z_U (E) : (s.lines R).Z ((FinPart.map (S.U R)).obj E) = σ.Z E
  turns_U : σ.Turns (s.lines R).toSlicing (FinPart.map (S.U R)).obj (s.ε / 8)
  below_of_U {θ E} : (s.lines R).below θ ((FinPart.map (S.U R)).obj E) → σ.below (θ + s.ε / 8) E
  upper_of_U {θ E} : (s.lines R).Upper θ ((S.U R).obj E) → σ.Upper (θ - s.ε / 8) E

end GaussianCohomology.Cut.Polar
