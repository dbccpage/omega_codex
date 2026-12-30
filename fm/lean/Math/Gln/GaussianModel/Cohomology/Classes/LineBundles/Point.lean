import Gln.GaussianModel.Cohomology.Defs
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong

noncomputable section
namespace RamanujanBound.Variety

variable (k : Type) [Field k]

@[instance_reducible] def point : Variety k where
  G := Unit
  A := k
  torsionFree := ⟨fun _ _ _ _ _ => rfl⟩
  deg _ := ⊤
  graded := gradedOf ⟨{ one_mem := trivial, mul_mem := fun _ _ _ _ _ _ => trivial }, isInternal_of_proj (by simp) fun _ => ⟨.id k, by simp⟩⟩
  irr := ⊤
  irr_fg := Ideal.fg_top k
  irr_homog _ _ _ := trivial

theorem polarises_point (g : (point k).G) : (point k).Polarises g :=
  ⟨fun x _ => .of_forall fun _ => x.cone.zero_mem, fun _ _ => Ideal.le_radical trivial⟩

instance : (point k).Projective :=
  ⟨inferInstance, inferInstanceAs (Algebra.FiniteType k k), Module.Finite.fg_top (R := k) (M := k), inferInstanceAs (AddGroup.FG Unit), 0, polarises_point k 0⟩

instance : (point k).IsSmooth :=
  have : Algebra.FormallySmooth k (point k).A := inferInstanceAs (Algebra.FormallySmooth k k)
  ⟨smoothAlong_of_formallySmooth⟩

instance : Unique (point k).G := inferInstanceAs (Unique Unit)

instance : Unique (point k).Point where
  default := { ideal := ⊥, isPrime := Ideal.isPrime_bot (α := k), relevant := fun h => one_ne_zero (α := k) (h trivial) }
  uniq x := Point.ext (Ideal.eq_bot_of_prime (K := k) x.ideal (h := x.isPrime))

theorem pureDim_point : (point k).PureDim 0 := fun x _ => by
  rw [Point.dim, Order.coheight_eq_zero.2 (Subsingleton.isMax x)]; rfl

variable {k}

theorem good_point (M : (point k).Mod) (g : (point k).G) : M.Good g :=
  Mod.good_of_chart (a := 1) (Ideal.le_radical trivial) (by simp only [one_smul]; exact Function.bijective_id)

def toPoint (X : Variety k) : Map X (point k) :=
  ⟨algebraMap k X.A, 0, fun _ => SetLike.algebraMap_mem_graded X.deg _, le_top.trans ((Ideal.map_top _).ge.trans Ideal.le_radical)⟩

instance (X : Variety k) : X.toPoint.Linear := ⟨fun _ => rfl⟩

theorem Map.eq_toPoint {X : Variety k} (f : Map X (point k)) [h : f.Linear] : f = X.toPoint :=
  Map.ext (RingHom.ext h.commutes) (AddMonoidHom.ext fun _ => f.deg.map_zero)

@[simp] theorem toPoint_comp {X Y : Variety k} (f : Map Y X) [f.Linear] : X.toPoint.comp f = Y.toPoint := Map.eq_toPoint _

end RamanujanBound.Variety
