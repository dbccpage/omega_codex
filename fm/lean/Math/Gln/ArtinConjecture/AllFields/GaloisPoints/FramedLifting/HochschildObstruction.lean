import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.LocallyConstantCochains
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
noncomputable section
namespace ArtinAllFields.Gal.Framed
open ArtinSoluble Polynomial Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R : Type} [CommRing R]
  (S T : F.Lev) (ρ : F.G → Mat n R)

structure IsHochschildObstruction (f : F.G → F.G → Mat n R) (u : S.primes → F.G → Mat n R) (e : ↥(T.primes \ S.primes) → Mat n R) : Prop where
  sm : Sm₂ T.set f
  auxiliary_property₂ : ∀ v, IsLocallyConstantOfLevel T.set (u v)
  mul : ∀ g h l, f (g * h) l + f g h * ρ l = ρ g * f h l + f g (h * l)
  frame : ∀ v : S.primes, ∀ g ∈ Dec v.1, ∀ h ∈ Dec v.1, f g h = ρ g * u v h - u v (g * h) + u v g * ρ h
  chart : ∀ w : ↥(T.primes \ S.primes), f (tau w.1) (frob w.1) - f (frob w.1) (tau w.1) = e w * ρ (frob w.1) - ρ (frob w.1) * e w

def Killed (t : ℕ) (f : F.G → F.G → Mat n R) (u : S.primes → F.G → Mat n R) (e : ↥(T.primes \ S.primes) → Mat n R) : Prop :=
  ∃ k : F.G → Mat n R, IsLocallyConstantOfLevel T.set k ∧ (∀ g h, t • f g h = ρ g * k h - k (g * h) + k g * ρ h) ∧
    (∀ v : S.primes, ∃ m, ∀ g ∈ Dec v.1, t • u v g = k g + (ρ g * m - m * ρ g)) ∧
    ∀ w : ↥(T.primes \ S.primes), ∃ η : Fin (n + 1) → R, t • e w = k (tau w.1) + ∑ a, η a • (ρ (frob w.1) - 1) ^ a.1

def Solv (t : ℕ) : Prop := ∀ f u e, IsHochschildObstruction S T ρ f u e → Killed S T ρ t f u e

variable {S T ρ} {t : ℕ}

theorem Killed.sum {f : ℕ → F.G → F.G → Mat n R} {u : ℕ → S.primes → F.G → Mat n R} {e : ℕ → ↥(T.primes \ S.primes) → Mat n R}
    (h : ∀ d : ℕ, Killed S T ρ t (f d) (u d) (e d)) (D : ℕ) :
    Killed S T ρ t (∑ d ∈ .range D, f d) (∑ d ∈ .range D, u d) (∑ d ∈ .range D, e d) := by
  induction D with
  | zero => exact ⟨0, .const 0, by simp, fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩⟩
  | succ D ih =>
    obtain ⟨k, s, h1, h2, h3⟩ := ih
    obtain ⟨k', s', h1', h2', h3'⟩ := h D
    simp only [Finset.sum_range_succ]
    refine ⟨k + k', s.comp₂ s' (· + ·), fun g h => ?_, fun v => ?_, fun w => ?_⟩
    · simp only [Pi.add_apply, smul_add, h1, h1', mul_add, add_mul]; abel
    · obtain ⟨m, a⟩ := h2 v; obtain ⟨m', b⟩ := h2' v
      exact ⟨m + m', fun g hg => by simp only [Pi.add_apply, smul_add, a g hg, b g hg, mul_add, add_mul]; abel⟩
    · obtain ⟨m, a⟩ := h3 w; obtain ⟨m', b⟩ := h3' w
      exact ⟨m + m', by simp only [Pi.add_apply, smul_add, a, b, add_smul, Finset.sum_add_distrib]; abel⟩

theorem Solv.poly (H : Solv S T ρ t) : Solv S T (fun g => (Polynomial.C : R →+* R[X]).mapMatrix (ρ g)) t := by
  obtain ⟨cf, hcf⟩ : ∃ cf : ℕ → Mat n R[X] →+ Mat n R, ∀ d y i j, cf d y i j = (y i j).coeff d :=
    ⟨fun d => (lcoeff R d).toAddMonoidHom.mapMatrix, fun _ _ _ _ => rfl⟩
  obtain ⟨mon, hmon⟩ : ∃ mon : ℕ → Mat n R →+ Mat n R[X], ∀ d y i j, mon d y i j = monomial d (y i j) :=
    ⟨fun d => (monomial d).toAddMonoidHom.mapMatrix, fun _ _ _ _ => rfl⟩
  generalize hι : (Polynomial.C : R →+* R[X]).mapMatrix (m := Fin (n + 1)) = ι
  have c1 : ∀ d a y, cf d (ι a * y) = a * cf d y := fun d a y => by ext i j; simp [← hι, hcf, Matrix.mul_apply]
  have c2 : ∀ d a y, cf d (y * ι a) = cf d y * a := fun d a y => by ext i j; simp [← hι, hcf, Matrix.mul_apply]
  have m1 : ∀ d a y, ι a * mon d y = mon d (a * y) := fun d a y => by ext1 i j; simp [← hι, hmon, Matrix.mul_apply]
  have m2 : ∀ d a y, mon d y * ι a = mon d (y * a) := fun d a y => by ext1 i j; simp [← hι, hmon, Matrix.mul_apply]
  have m3 : ∀ d (c : R) a, mon d (c • a) = monomial d c • ι a := fun d a y => by ext1 i j; simp [← hι, hmon]
  have ev : ∀ y, ∀ᶠ D in atTop, ∑ d ∈ .range D, mon d (cf d y) = y := fun y => by
    simp only [← Matrix.ext_iff, Matrix.sum_apply, hmon, hcf, eventually_all]
    exact fun i j => (eventually_gt_atTop (y i j).natDegree).mono fun D h => (as_sum_range' _ D h).symm
  intro f u e o
  have key : ∀ d, Killed S T (fun g => ι (ρ g)) t (fun g h => mon d (cf d (f g h))) (fun v g => mon d (cf d (u v g)))
      fun w => mon d (cf d (e w)) := fun d => by
    obtain ⟨k, s, h1, h2, h3⟩ := H (fun g h => cf d (f g h)) (fun v g => cf d (u v g)) (fun w => cf d (e w))
      ⟨o.sm.comp _, fun v => (o.auxiliary_property₂ v).comp _, fun g h l => by simpa only [map_add, c1, c2] using congrArg (cf d) (o.mul g h l),
        fun v g hg h hh => by simp only [o.frame v g hg h hh, map_add, map_sub, c1, c2],
        fun w => by simpa only [map_sub, c1, c2] using congrArg (cf d) (o.chart w)⟩
    refine ⟨_, s.comp (mon d), fun g h => ?_, fun v => ?_, fun w => ?_⟩
    · simpa only [map_nsmul, map_add, map_sub, m1, m2] using congrArg (mon d) (h1 g h)
    · obtain ⟨m, a⟩ := h2 v
      exact ⟨mon d m, fun g hg => by simpa only [map_nsmul, map_add, map_sub, m1, m2] using congrArg (mon d) (a g hg)⟩
    · obtain ⟨η, a⟩ := h3 w
      exact ⟨fun a => monomial d (η a), by
        simpa only [map_nsmul, map_add, map_sub, map_sum, m3, map_pow, map_one] using congrArg (mon d) a⟩
  let P (y D) := ∑ d ∈ .range D, mon d (cf d y) = y
  obtain ⟨D, a, b, c⟩ := ((o.sm.1.eventually (fun k D => ∀ h, P (k h) D) fun g =>
    (o.sm.2.comp (· g)).eventually P fun _ => ev _).and ((eventually_all.2 fun v => (o.auxiliary_property₂ v).eventually P fun _ => ev _).and
      (eventually_all.2 fun w => ev (e w)))).exists
  have := Killed.sum key D
  simp only [P] at a b
  simpa only [Finset.sum_fn, a, b, c] using this

end ArtinAllFields.Gal.Framed
