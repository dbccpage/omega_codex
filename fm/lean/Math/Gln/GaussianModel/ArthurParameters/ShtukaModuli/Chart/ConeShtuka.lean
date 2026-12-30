import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.SmoothHull
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.BirkhoffLift
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.GalleryRotation
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open Twisted

variable (G w) in
@[irreducible] def reach : ℕ := (exists_isLift G (G.stride * (10 * w.length))).choose

class Setup.Wide (𝔖 : Setup G 𝔊 w) : Prop where
  le : reach G w ≤ 𝔖.radius

theorem Setup.exists_lift (𝔖 : Setup G 𝔊 w) [h : 𝔖.Wide] (a : R →ₐ[𝔊.k] T) {p} : p ∈ G.NegativeUnipotentIwahori R → (loop R).Bounded (G.stride * (10 * w.length)) p →
    GeneralLinearGroup.map (Loop.map (a : R →+* T)) p = 1 → ∃ β, IsLift G p β ∧ Close G 𝔊 (G.stride * 𝔖.radius) β p ∧ Cong a (G.stride * 𝔖.radius) β 1 :=
  (exists_isLift G _).choose_spec a (by simpa only [reach] using h.le.trans (Nat.le_mul_of_pos_left _ G.stride_pos)) (𝔖.lt (by omega)).le

theorem Cong.map_eq {a : R →ₐ[𝔊.k] T} {c} {g h : GL n (𝔊.L R)} : Cong a c g h → 𝔊.map a g = 𝔊.map a h := fun ⟨A, B, p, q, e⟩ => by
  ext i j
  have p := congr(L.map a ($p i j)); have q := congr(L.map a ($q i j)); have e := congr($e i j)
  simp at p q e
  exact ((𝔊.τ T).isUnit.pow c).mul_left_cancel (p.symm.trans (e ▸ q))

namespace Family
variable (x : Family R 𝔖)

@[simps toShtuka] def push [IsReduced T] (a : R →ₐ[𝔊.k] T) (J : Ideal T) [IsAdicComplete J T] (radical : J.IsRadical) (le : x.J ≤ J.comap a) : Family T 𝔖 where
  toShtuka := x.map a
  J := J
  radical := radical
  frob := by
    simpa using map_eq_of_le (b := (Ideal.Quotient.mkₐ _ J).comp a) (Ideal.Quotient.mkₐ_surjective _ _)
      (fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 (le (Ideal.Quotient.eq_zero_iff_mem.1 h))) x.frob

def Follows (γ : GL n 𝔊.F.K) (β : GL n (𝔊.L R)) (g : ℕ → GL n R⸨X⸩) (u : Fin w.length → Rˣ) : Prop :=
  ∃ c g', 𝔊.incl x.h = 𝔊.σ ((c * G.chain (𝔊.disc R) w x.μ w.length)⁻¹ * β) * c ∧
    (∃ δ ∈ 𝔖.Γ, 𝔊.map (Ideal.Quotient.mkₐ _ x.J) x.frame = 𝔊.map (Ideal.Quotient.mkₐ _ x.J) (𝔊.const R (δ * γ) * (c * G.chain (𝔊.disc R) w x.μ w.length))) ∧
    (∀ j ≤ w.length, Close G 𝔊 (G.stride * (4 * 𝔖.radius)) (c * G.chain (𝔊.disc R) w x.μ j) (g' j)) ∧ Scaled G w g g' u

variable {x} {y : Family R 𝔖} {γ : GL n 𝔊.F.K} {β : GL n (𝔊.L R)} {g g' : ℕ → GL n R⸨X⸩} {u v : Fin w.length → Rˣ}

theorem Follows.scaled (s : Scaled G w g' g v) : x.Follows γ β g u → x.Follows γ β g' (v * u) := fun ⟨c, g, a, b, d, e⟩ => ⟨c, g, a, b, d, s.trans e⟩

theorem Follows.push [IsReduced T] (h : x.Follows γ β g u) (a : R →ₐ[𝔊.k] T) (J : Ideal T) [IsAdicComplete J T] (radical le) :
    (x.push a J radical le).Follows γ (𝔊.map a β) (fun j => .map (Loop.map a) (g j)) fun j => Units.map (a : R →+* T) (u j) := by
  obtain ⟨c, g, e, ⟨δ, m, f⟩, close, s⟩ := h
  have this (j) : G.chain (𝔊.disc T) w (x.map a).μ j = _ := (map_chain a x.μ j).symm
  refine ⟨𝔊.map a c, _, by simp [e, this], ⟨δ, m, ?_⟩, fun j l => by simpa [this] using (close j l).map a, s.map _⟩
  change 𝔊.map (Ideal.Quotient.mkₐ _ J) _ = 𝔊.map (Ideal.Quotient.mkₐ _ J) _
  simpa [this] using map_eq_of_le (b := (Ideal.Quotient.mkₐ _ J).comp a) (Ideal.Quotient.mkₐ_surjective _ _)
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 (le (Ideal.Quotient.eq_zero_iff_mem.1 h))) f

theorem Follows.value_eq (p : x.Follows γ β g u) (q : y.Follows γ β g 1) (J : x.J = y.J) {e f} (h : IsSection e f) : f x = (∏ j, u j ^ e j : Rˣ) * f y := by
  obtain ⟨⟨c, a, hx, ⟨δ, m, fx⟩, cx, sx⟩, d, b, hy, ⟨ε, m', fy⟩, cy, sy⟩ := And.intro p q
  obtain ⟨z, torus, succ⟩ := sy.symm.trans sx
  replace fx := map_eq_of_le (b := Ideal.Quotient.mkₐ _ y.J) (Ideal.Quotient.mkₐ_surjective _ _) (by simp [Ideal.Quotient.eq_zero_iff_mem, J]) fx
  refine (pow_q_inj (𝔊 := 𝔊)).1 ((h.iso (x := y) ⟨(d * G.chain (𝔊.disc R) w y.μ w.length)⁻¹ * (c * G.chain (𝔊.disc R) w x.μ w.length),
    by simp [Shtuka.rel, hx, hy, mul_assoc], (z · ^ 𝔊.q), fun j l => ?_, (u · ^ 𝔊.q), fun j => ?_, _, mul_mem m (inv_mem m'), ?_⟩ J).trans ?_)
  · convert ((cy j l).inv.mul (cx j l)).hasTorus (by rw [← mul_add]; exact 𝔖.lt (by omega)) (torus j l) using 2
    simp [Shtuka.rel, hx, hy, mul_assoc]
  · ext1; simp only [succ, inv_one, one_mul, Pi.pow_apply, Pi.mul_apply, Pi.one_apply, mul_pow]; group
  · simp [fx, fy, mul_assoc]
  · rw [mul_pow, ← Units.val_pow_eq_pow_val, ← Finset.prod_pow]; congr! 3; group

end Family

namespace Side
variable (S : Side G 𝔊 w)

def coords (m : Gal T) : S.F.cone.B.A →ₐ[𝔊.k] T := (value m).comp S.F.model.A.val

theorem comp_coords {U : Type} [CommRing U] [Algebra 𝔊.k U] (a : T →ₐ[𝔊.k] U) (m) : a.comp (S.coords m) = S.coords (m.map a) := AlgHom.ext fun _ => map_value ..

theorem core_iff {m : Gal T} {I : Ideal T} : S.F.cone.core ≤ I.comap (S.coords m) ↔
    GeneralLinearGroup.map (Loop.map (Ideal.Quotient.mk I)) (G.last S.word (S.F.gal m)) ∈ G.I (loop _) := by
  rw [map_chamber, Twist.map_gal, ← S.F.core_iff]
  exact Ideal.span_le.trans (Set.range_subset_iff.trans (forall_congr' fun _ =>
    (Ideal.Quotient.eq_zero_iff_mem (I := I)).symm.trans (map_value (Ideal.Quotient.mkₐ 𝔊.k I) m _).congr_left))

variable (R) in
structure Near where
  m : Gal R
  J : Ideal R
  [complete : IsAdicComplete J R]
  radical : J.IsRadical
  core : S.F.cone.core ≤ J.comap (S.coords m)

namespace Near
attribute [instance] complete
variable {S} (x : S.Near R)

theorem exists_birkhoff : ∃ p, G.Birkhoff (G.last S.word (S.F.gal x.m)) p := S.F.isUnit_θ.1 <| isUnit_of_complete x.J <| by
  rw [← Ideal.Quotient.mkₐ_eq_mk 𝔊.k, map_value]
  exact S.F.isUnit_θ.2 ⟨1, one_mem _, by simpa [map_chamber, Twist.map_gal] using! S.core_iff.1 x.core⟩

def p : GL n R⸨X⸩ := x.exists_birkhoff.choose

theorem birkhoff : G.Birkhoff (G.last S.word (S.F.gal x.m)) x.p := x.exists_birkhoff.choose_spec

theorem map_p {I : Ideal R} (h : S.F.cone.core ≤ I.comap (S.coords x.m)) : GeneralLinearGroup.map (Loop.map (Ideal.Quotient.mk I)) x.p = 1 :=
  (x.birkhoff.map _).unique ⟨one_mem _, by simpa using S.core_iff.1 h⟩

theorem bounded : (loop R).Bounded (G.stride * (10 * w.length)) x.p := by
  simpa using (((close_chamber (𝔊 := 𝔊) (G := G) (w := S.word) (S.F.gal x.m) S.word.length).within.2.mul (within_of_mem x.birkhoff.plus).inv).mono
    (Nat.mul_le_mul_left _ (by have := S.lengths; omega : _ ≤ 10 * w.length))).1

variable (𝔖) [𝔖.Wide]

def β : GL n (𝔊.L R) := (𝔖.exists_lift (Ideal.Quotient.mkₐ _ x.J) x.birkhoff.minus x.bounded (x.map_p x.core)).choose

theorem β_spec : IsLift G x.p (x.β 𝔖) ∧ Close G 𝔊 (G.stride * 𝔖.radius) (x.β 𝔖) x.p ∧ Cong (Ideal.Quotient.mkₐ _ x.J) (G.stride * 𝔖.radius) (x.β 𝔖) 1 :=
  (𝔖.exists_lift (Ideal.Quotient.mkₐ _ x.J) x.birkhoff.minus x.bounded (x.map_p x.core)).choose_spec

theorem cong_β (a : R →ₐ[𝔊.k] T) (e : GeneralLinearGroup.map (Loop.map (a : R →+* T)) x.p = 1) : Cong a (G.stride * 𝔖.radius) (x.β 𝔖) 1 :=
  have ⟨_, l, _, c⟩ := 𝔖.exists_lift a x.birkhoff.minus x.bounded e; l.unique (x.β_spec 𝔖).1 ▸ c

structure Bases where
  l : Gal R
  u : Fin w.length → Rˣ
  scaled : Scaled G w (S.ch x.m x.p) (S.ch x.m x.p 0 * G.chamber w l ·) u
  μ : Gal (𝔊.Δ R)
  close (j) : Close G 𝔊 (G.stride * j) (G.chain (𝔊.disc R) w μ j) (G.chamber w l j)

def bases : x.Bases := ⟨_, 1, (S.exists_gallery x.birkhoff).choose_spec, _, close_chamber _⟩

def back : GL n (𝔊.L R) := G.chain (𝔊.disc R) S.word (teich 𝔊 x.m) S.back.length

theorem close_back : Close G 𝔊 (G.stride * w.length) x.back (G.chamber S.word x.m S.back.length) :=
  (close_chamber ..).mono (Nat.mul_le_mul_left _ (by have := S.lengths; omega))

structure Lift where
  β : GL n (𝔊.L R)
  close : Close G 𝔊 (G.stride * 𝔖.radius + G.stride * 𝔖.radius) β x.p
  one : 𝔊.map (Ideal.Quotient.mkₐ _ x.J) β = 1

def lift : x.Lift 𝔖 := ⟨x.β 𝔖, (x.β_spec 𝔖).2.1.mono (by omega), (x.β_spec 𝔖).2.2.map_eq.trans (map_one _)⟩

namespace Bases
variable {x 𝔖} (b : x.Bases) (l : x.Lift 𝔖) (γ : G.points 𝔊.F.K)

def ch (j : ℕ) : GL n (𝔊.L R) := 𝔊.σ x.back * G.chain (𝔊.disc R) w b.μ j

theorem close_chamber₂ {j} (le : j ≤ w.length) : Close G 𝔊 (G.stride * w.length + G.stride * w.length) (b.ch j) (S.ch x.m x.p 0 * G.chamber w b.l j) := by
  rw [S.rotation_chamber_zero]; exact x.close_back.σ.mul ((b.close j).mono (Nat.mul_le_mul_left _ le))

theorem last_mem : (S.ch x.m x.p 0 * G.last w b.l)⁻¹ * x.p * G.chamber S.word x.m S.back.length ∈ G.I (loop R) := by
  have := S.lengths
  simpa [S.rotation_chamber_back (j := w.length) (by omega), show w.length - S.front.length = S.back.length by omega, mul_assoc]
    using inv_mem (mul_mem x.birkhoff.plus (b.scaled.mem le_rfl))

theorem mem : 𝔊.σ ((b.ch w.length)⁻¹ * l.β * x.back) ∈ G.I (𝔊.disc R) :=
  ((((b.close_chamber₂ le_rfl).inv.mul l.close).mul x.close_back).σ_mem_iff (by have := 𝔖.short le_rfl; have := 𝔖.ramified; omega)).2 b.last_mem

theorem within : (𝔊.disc R).Within (3 * (G.stride * 𝔖.radius)) ((𝔊.const R γ.1)⁻¹ * (𝔊.const R γ.1 * b.ch w.length)) := by
  rw [inv_mul_cancel_left]; exact (b.close_chamber₂ le_rfl).within.1.mono (by have := 𝔖.short le_rfl; omega)

@[irreducible] def h : GL n (𝔊.Δ R) := (exists_incl (b.mem l)).choose

theorem incl_eq : 𝔊.incl (b.h l) = 𝔊.σ ((b.ch w.length)⁻¹ * l.β * x.back) := by rw [h]; exact (exists_incl (b.mem l)).choose_spec

def family : Family R 𝔖 where
  h := b.h l
  mem := by rw [incl_eq]; exact b.mem l
  μ := b.μ
  frame := 𝔊.const R γ.1 * b.ch w.length
  scheme := mul_mem (const_mem γ.2) (b.close_chamber₂ le_rfl).scheme.1
  near := ⟨γ.1, γ.2, by refine Disc.Within.mono (c := 3 * (G.stride * 𝔖.radius)) ?_ (by omega); exact b.within γ⟩
  J := x.J
  radical := x.radical
  frob := by
    simp only [Shtuka.ch, Shtuka.rel, incl_eq]
    simp [ch, l.one, mul_assoc]

@[simp] theorem family_μ : (b.family l γ).μ = b.μ := rfl
@[simp] theorem family_frame : (b.family l γ).frame = 𝔊.const R γ.1 * b.ch w.length := rfl

theorem incl_h : 𝔊.incl (b.family l γ).h = 𝔊.σ ((b.ch w.length)⁻¹ * l.β * x.back) := b.incl_eq l

theorem family_chamber (j) : (b.family l γ).ch j = 𝔊.const R γ * 𝔊.σ l.β * b.ch j := by simp [Shtuka.ch, Shtuka.rel, incl_h, ch, mul_assoc]

theorem follows : (b.family l γ).Follows γ l.β (S.ch x.m x.p) b.u :=
  ⟨𝔊.σ x.back, _, (b.incl_h l γ).trans (map_mul ..), ⟨1, one_mem _, by rw [one_mul]; rfl⟩,
    fun _ le => (b.close_chamber₂ le).mono (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by have := 𝔖.roomy; omega)), b.scaled⟩

end Bases

variable (γ : G.points 𝔊.F.K)

abbrev family : Family R 𝔖 := x.bases.family (x.lift 𝔖) γ

variable {𝔖} {e : Fin w.length → ℤ} {f : Value 𝔖}

theorem value_bases (h : IsSection e f) (b : x.Bases) : f (b.family (x.lift 𝔖) γ) = (∏ j, b.u j ^ e j : Rˣ) * f (x.family 𝔖 γ) :=
  (b.follows ..).value_eq (x.bases.follows ..) rfl h

theorem value_map [IsReduced T] (h : IsSection e f) (a : R →ₐ[𝔊.k] T) (y : S.Near T) (le : x.J ≤ y.J.comap a) {χ}
    (same : S.F.tower.Same S.word.length (rescale S.F χ (x.m.map a)) y.m) : f (y.family 𝔖 γ) = χ (S.turn e) * a (f (x.family 𝔖 γ)) := by
  have b := x.birkhoff.map (a : R →+* T)
  rw [map_chamber, Twist.map_gal] at b
  have p := (S.birkhoff b same).unique y.birkhoff
  have β := (p ▸ (x.β_spec 𝔖).1.map a).unique (y.β_spec 𝔖).1
  have := (x.bases.follows (x.lift 𝔖) γ).push a y.J y.radical le
  simp only [S.map_rotation_chamber, p, show (x.lift 𝔖).β = x.β 𝔖 from rfl, β, show x.bases.u = 1 from rfl, Pi.one_apply, map_one] at this
  rw [((y.bases.follows (y.lift 𝔖) γ).scaled (S.scaled (p ▸ b) same)).value_eq this rfl h,
    h.map a (x := x.family 𝔖 γ) (y := (x.family 𝔖 γ).push a y.J y.radical le) rfl le, show y.bases.u = 1 from rfl, mul_one, S.prod_rotate]

end Near
end Side
end ArthurParameters.Carrier
