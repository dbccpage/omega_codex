import Gln.GaussianModel.Cohomology.Defs
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps

noncomputable section
namespace RamanujanBound.Variety

variable {k k' : Type} [CommRing k] [CommRing k'] (X : Variety k) {Y : Variety k'}

@[ext] structure Double (h : X.G) where
  f : X.A
  Q : X.A
  f_mem : f ∈ X.deg h
  Q_mem : Q ∈ X.deg (h + h)

namespace Double

variable {X} {h : X.G} (D : X.Double h)

def forms (g : X.G) : Submodule k (QuadraticAlgebra X.A D.Q D.f) where
  carrier := {z | z.re ∈ X.deg g ∧ z.im ∈ X.deg (g - h)}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
  smul_mem' c _ a := ⟨Submodule.smul_mem _ c a.1, Submodule.smul_mem _ c a.2⟩

theorem forms_graded : SetLike.GradedMonoid D.forms ∧ DirectSum.IsInternal D.forms := by
  refine ⟨{ one_mem := ⟨X.one_mem, zero_mem _⟩, mul_mem := fun g l x y a b => ⟨?_, ?_⟩ }, X.isInternal_of_maps (fun S e z => ?_) fun z e => ?_⟩
  · exact add_mem (X.mul_mem a.1 b.1) (X.mul_mem (X.mul_mem D.Q_mem a.2 rfl) b.2)
  · exact add_mem (add_mem (X.mul_mem a.1 b.2) (X.mul_mem a.2 b.1)) (X.mul_mem (X.mul_mem D.f_mem a.2 rfl) b.2)
  · rw [show z = ⟨z.re, 0⟩ + ⟨0, z.im⟩ by ext <;> simp]
    refine add_mem (X.O.induction (fun g a m => ?_) (fun _ _ a b => ?_) z.re) (X.O.induction (fun g a m => ?_) (fun _ _ a b => ?_) z.im)
    · exact e g _ ⟨m, zero_mem _⟩
    · convert add_mem a b using 1; ext <;> simp
    · exact e (g + h) _ ⟨zero_mem _, by simpa using m⟩
    · convert add_mem a b using 1; ext <;> simp
  · exact QuadraticAlgebra.ext (e X.O (.mk' (·.re) fun _ _ => rfl) 0 fun g x m => by simpa using m.1)
      (e X.O (.mk' (·.im) fun _ _ => rfl) (-h) fun g x m => by simpa [sub_eq_add_neg] using m.2)

@[instance_reducible] def cover : Variety k where
  G := X.G
  A := QuadraticAlgebra X.A D.Q D.f
  deg := D.forms
  graded := gradedOf D.forms_graded
  irr := X.irr.map (algebraMap _ _)
  irr_fg := X.irr_fg.map _
  irr_homog := X.isHomogeneous_map _ id fun _ _ m => ⟨m, zero_mem _⟩

instance : Algebra X.A D.cover.A := inferInstanceAs (Algebra X.A (QuadraticAlgebra X.A D.Q D.f))
instance : IsScalarTower k X.A D.cover.A := .of_algebraMap_eq fun _ => rfl
instance : Module.Finite X.A D.cover.A := inferInstanceAs (Module.Finite X.A (QuadraticAlgebra X.A D.Q D.f))
instance : Module.Free X.A D.cover.A := inferInstanceAs (Module.Free X.A (QuadraticAlgebra X.A D.Q D.f))

@[simps deg] def proj : Map D.cover X := ⟨algebraMap X.A D.cover.A, .id X.G, fun m => ⟨m, zero_mem _⟩, Ideal.le_radical⟩

instance : D.proj.Linear := ⟨fun _ => rfl⟩
instance : D.proj.Affine := ⟨Ideal.le_radical⟩

theorem finite_proj : D.proj.ring.Finite := RingHom.finite_algebraMap.2 inferInstance

theorem flat_proj : D.proj.ring.Flat := RingHom.flat_algebraMap_iff.2 inferInstance

instance [X.Projective] : D.cover.Projective := .of_finite D.proj D.finite_proj Function.bijective_id Ideal.le_radical

theorem polarises {g : X.G} (hg : X.Polarises g) : D.cover.Polarises g :=
  hg.comap D.proj D.finite_proj.to_isIntegral Function.injective_id Ideal.le_radical (hg.ample.comap D.proj Function.surjective_id)

def w : D.cover.A := (⟨0, 1⟩ : QuadraticAlgebra X.A D.Q D.f)

theorem w_mem : D.w ∈ D.cover.deg (D.proj.deg h) := ⟨zero_mem _, show (1 : X.A) ∈ X.deg (h - h) by simpa using X.one_mem⟩

theorem w_eq : D.w * (D.w - D.proj.ring D.f) = D.proj.ring D.Q :=
  show (⟨0, 1⟩ * (⟨0, 1⟩ - ⟨D.f, 0⟩) : QuadraticAlgebra X.A D.Q D.f) = ⟨D.Q, 0⟩ by ext <;> simp

theorem add_mul_w (a b : X.A) : D.proj.ring a + D.proj.ring b * D.w = (⟨a, b⟩ : QuadraticAlgebra X.A D.Q D.f) :=
  show (⟨a, 0⟩ + ⟨b, 0⟩ * ⟨0, 1⟩ : QuadraticAlgebra X.A D.Q D.f) = ⟨a, b⟩ by ext <;> simp

theorem exists_eq (z : D.cover.A) : ∃ a b, D.proj.ring a + D.proj.ring b * D.w = z := ⟨_, _, D.add_mul_w z.1 z.2⟩

variable (φ : Map Y X) (y : Y.A) (mem : y ∈ Y.deg (φ.deg h)) (eq : y * (y - φ.ring D.f) = φ.ring D.Q)

def liftRing {B : Type} [CommRing B] (φ : X.A →+* B) (y : B) (eq : y * (y - φ D.f) = φ D.Q) : QuadraticAlgebra X.A D.Q D.f →+* B where
  toFun z := φ z.re + φ z.im * y
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' _ _ := by simp; ring
  map_mul' _ _ := by simp [← eq]; ring

@[simps deg] def lift : Map Y D.cover where
  ring := D.liftRing φ.ring y eq
  deg := φ.deg
  map_mem {g _} m := add_mem (φ.map_mem m.1) (Y.mul_mem (φ.map_mem m.2) mem ((map_add ..).symm.trans (congrArg φ.deg (sub_add_cancel (G := X.G) g h))))
  irr_le := φ.irr_le.trans <| Ideal.radical_mono <| Ideal.map_le_iff_le_comap.2 fun a m =>
    Set.mem_of_eq_of_mem (show φ.ring a = φ.ring a + φ.ring 0 * y by simp) (s := (X.irr.map (algebraMap _ _)).map (D.liftRing φ.ring y eq))
      (Ideal.mem_map_of_mem (D.liftRing φ.ring y eq) (Ideal.mem_map_of_mem (algebraMap _ _) m))

@[simp] theorem lift_proj (a : X.A) : (D.lift φ y mem eq).ring (D.proj.ring a) = φ.ring a := show φ.ring a + φ.ring 0 * y = _ by simp

@[simp] theorem lift_w : (D.lift φ y mem eq).ring D.w = y := show φ.ring 0 + φ.ring 1 * y = _ by simp

@[simp] theorem proj_comp_lift : D.proj.comp (D.lift φ y mem eq) = φ := Map.ext (RingHom.ext (D.lift_proj φ y mem eq)) rfl

instance [Algebra k k'] [l : φ.Linear] : (D.lift φ y mem eq).Linear := ⟨fun c => (D.lift_proj φ y mem eq _).trans (l.commutes c)⟩

theorem map_ext {φ ψ : Map Y D.cover} (a : D.proj.comp φ = D.proj.comp ψ) (b : φ.ring D.w = ψ.ring D.w) : φ = ψ := by
  refine Map.ext (RingHom.ext fun z => ?_) (congrArg Map.deg a :)
  obtain ⟨x, y, rfl⟩ := D.exists_eq z
  have (x : X.A) : φ.ring (D.proj.ring x) = ψ.ring (D.proj.ring x) := congr(($a).ring x)
  simp only [map_add, map_mul, this, b]

def inv : Map D.cover D.cover :=
  D.lift D.proj (D.proj.ring D.f - D.w) (sub_mem (D.proj.map_mem D.f_mem) D.w_mem) (by rw [← D.w_eq]; ring)

instance : D.inv.Linear := inferInstanceAs (D.lift ..).Linear

@[simp] theorem inv_deg (g : D.cover.G) : D.inv.deg g = g := rfl
@[simp] theorem inv_proj (a : X.A) : D.inv.ring (D.proj.ring a) = D.proj.ring a := D.lift_proj ..
@[simp] theorem inv_w : D.inv.ring D.w = D.proj.ring D.f - D.w := D.lift_w ..
@[simp] theorem proj_comp_inv : D.proj.comp D.inv = D.proj := D.proj_comp_lift ..

@[simp] theorem inv_comp_inv : D.inv.comp D.inv = .id _ :=
  D.map_ext (Map.ext (RingHom.ext fun _ => by simp) rfl) (by simp)

instance : D.inv.Affine :=
  ⟨((Ideal.map_map D.proj.ring D.inv.ring).trans congr(X.irr.map ($(D.proj_comp_inv)).ring)).trans_le Ideal.le_radical⟩

@[simps] def comap : Y.Double (φ.deg h) := ⟨φ.ring D.f, φ.ring D.Q, φ.map_mem D.f_mem, map_add φ.deg h h ▸ φ.map_mem D.Q_mem⟩

abbrev map {l : Y.G} (E : Y.Double l) (e : φ.deg h = l) (ef : φ.ring D.f = E.f) (eQ : φ.ring D.Q = E.Q) : Map E.cover D.cover :=
  D.lift (φ.comp E.proj) E.w (by subst e; exact E.w_mem) (by simpa [ef, eQ] using E.w_eq)

end Double
end RamanujanBound.Variety
