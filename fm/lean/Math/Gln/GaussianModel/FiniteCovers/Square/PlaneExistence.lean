import Gln.GaussianModel.FiniteCovers.Square.Construction.LieCoverPlane

noncomputable section
namespace FiniteCoverTheory.Stage
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction GaussianFoundations.Integers

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z Z' : Flow} (S : Stage L Z) (q : Onto Z Z')

structure Realises (P : Plane L' Z') (C : FullCurve S.Θ.primes Z') : Prop where
  cover : ∃ (N : Cover S.Θ Z') (R : Realisation N L'), Restricts S.E.toCover N q ∧ P.c = R.curve ∧ P.D = R.ext.weak.primes S.Θ.primes
  good_iff (p) : p ∈ P.good ↔ ∀ u ∈ S.T.inertia p, q u = 1
  cls (p) : P.cls p = q (S.T.cls p)
  frob (x) : C.frob x = q (S.T.θ x)
  good : C.good = P.good
  energy : C.energy = P.c.energy
  sharp : C.Sharp
  inside : Inside S.E.act q C
  fixed (w ψ u) : q u = 1 → S.E.act u (C.K w ψ) = C.K w ψ

variable {S q} in
theorem exists_realises {N : Cover S.Θ Z'} (r : Restricts S.E.toCover N q) (R : Realisation N L') (lie : Z'.Lie) :
    ∃ C, ∀ ι : ℂˣ →ₜ* Z', (∀ u, Z'.pos (ι u) = Real.log (‖u.1‖ ^ 2)) →
      ∃ P : Plane L' Z', P.c = R.curve ∧ P.D = R.ext.weak.primes S.Θ.primes ∧ P.ι = ι ∧ S.Realises q P C := by
  obtain ⟨C, frob, good, energy, sharp, inside, fixed⟩ := Square.Build.exists_copy r R lie
  refine ⟨C, fun ι pos => ?_⟩
  obtain ⟨P, e, c, D⟩ := Square.Build.exists_plane r R lie ⟨{p | ∀ u ∈ S.T.inertia p, q u = 1}, Square.Build.eventually_good S q lie,
    fun p => q (S.T.cls p), fun p => (q.pos_hom _).trans (S.T.pos_cls p), ι, pos⟩ (fun _ => id) fun _ _ => .refl _
  exact ⟨P, c, D, by rw [e], ⟨N, R, r, c, D⟩, fun _ => by rw [e]; rfl, fun _ => by rw [e], frob, by rw [e, good], by rw [c, energy],
    sharp, inside, fixed⟩

theorem exists_curve (lie : Z'.Lie) : ∃ C, ∀ ι : ℂˣ →ₜ* Z', (∀ u, Z'.pos (ι u) = Real.log (‖u.1‖ ^ 2)) →
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (P : Plane L' Z'), P.ι = ι ∧ S.Realises q P C := by
  have := S.ground.large
  obtain ⟨N, r⟩ := exists_quotient S.E.toCover q
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  exact (exists_realises r R lie).imp fun C h ι pos => ⟨L', _, _, _, (h ι pos).imp fun _ h => h.2.2⟩

def curve (lie : Z'.Lie) : FullCurve S.Θ.primes Z' := (S.exists_curve q lie).choose

theorem exists_plane (lie : Z'.Lie) (ι : ℂˣ →ₜ* Z') (h : ∀ u, Z'.pos (ι u) = Real.log (‖u.1‖ ^ 2)) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (P : Plane L' Z'), P.ι = ι ∧ S.Realises q P (S.curve q lie) :=
  (S.exists_curve q lie).choose_spec ι h

def _root_.FiniteCoverTheory.flatPlace (Z : Flow) : ℂˣ →ₜ* Z where
  toMonoidHom := .mk' (fun u => Z.real (Real.log (‖u.1‖ ^ 2))) fun a b => by
    rw [← Z.real_add, ← Real.log_mul (by simp) (by simp)]; simp [mul_pow]
  continuous_toFun := Z.continuous_real.comp (.log (by fun_prop) (by simp))

theorem exists_plane' (lie : Z'.Lie) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (P : Plane L' Z'), S.Realises q P (S.curve q lie) :=
  have ⟨L', _, _, _, P, _, h⟩ := S.exists_plane q lie (flatPlace Z') fun _ => Z'.pos_real _
  ⟨L', _, _, _, P, h⟩

variable {S q} in
theorem Realises.hasClasses {P : Plane L' Z'} {C} (h : S.Realises q P C) (real : ∀ t, q (Z.real t) = Z'.real t) : S.HasClasses q P.toLocal :=
  ⟨real, fun p => (h.good_iff p).1, fun p _ => h.cls p ▸ .refl _⟩

variable (lie : Z'.Lie)

instance : (S.curve q lie).Sharp := have ⟨_, _, _, _, _, h⟩ := S.exists_plane' q lie; h.sharp

@[simp] theorem frob_curve (x) : (S.curve q lie).frob x = q (S.T.θ x) := have ⟨_, _, _, _, _, h⟩ := S.exists_plane' q lie; h.frob x

theorem good_curve (p) : p ∈ (S.curve q lie).good ↔ ∀ u ∈ S.T.inertia p, q u = 1 :=
  have ⟨_, _, _, _, _, h⟩ := S.exists_plane' q lie; h.good ▸ h.good_iff p

theorem inside_curve : Inside S.E.act q (S.curve q lie) := have ⟨_, _, _, _, _, h⟩ := S.exists_plane' q lie; h.inside

end FiniteCoverTheory.Stage
