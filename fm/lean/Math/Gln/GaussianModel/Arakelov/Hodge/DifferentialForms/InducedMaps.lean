import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.Comparison
import Gln.GaussianModel.Arakelov.Currents.ProductPoints
import Gln.GaussianModel.Varieties.WeilCohomology.Morphisms
import Gln.GaussianModel.Varieties.Jets.Taylor
import Mathlib.RingTheory.Nullstellensatz

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open ComplexConjugate Filter Topology GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil Hodge.Form
open MvPolynomial (aeval eval)
open Ext (ι pair)
open scoped ContDiff
variable {S T U : Blocks} {x v : AmbientAffineSpace S}

theorem fderiv_tangent {f g : AmbientAffineSpace S → ℂ} (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) (m : x ∈ locus S) (t : v ∈ tangent S x)
    (e : ∀ᶠ y in 𝓝 x, y ∈ locus S → f y = g y) : fderiv ℝ f x v = fderiv ℝ g x v := by
  obtain ⟨c, rfl, d, h⟩ := Current.exists_curve m t
  exact (a.hasFDerivAt.comp_hasDerivAt _ d).unique ((b.hasFDerivAt.comp_hasDerivAt _ d).congr_of_eventuallyEq (h.mp (d.continuousAt.eventually e)))

def df (f : AmbientAffineSpace S → ℂ) : Form S := res fun x => ι (fderiv ℝ f x)

theorem res_ι {w w' : AmbientAffineSpace S → AmbientAffineSpace S →L[ℝ] ℂ} (h : ∀ x ∈ locus S, ∀ v ∈ tangent S x, w x v = w' x v) : res (ι <| w ·) = res (ι <| w' ·) :=
  ext_values (res_ofDegree fun _ _ => ι_degree _) (res_ofDegree fun _ _ => ι_degree _) fun x _ t => (pair_ι ..).trans ((h x t.1 _ (t.2 0)).trans (pair_ι ..).symm)

theorem Smooth.congr {f g : AmbientAffineSpace S → ℂ} (a : Smooth f) (b : Smooth g) (e : ∀ x ∈ Hodge.locus S, f x = g x) : res (fn f) = res (fn g) ∧ df f = df g :=
  ⟨res_congr (by simp +contextual [fn_apply, e]), res_ι fun _ m _ t => fderiv_tangent (a.smooth m).diff (b.smooth m).diff m t (.of_forall e)⟩

structure Induced (p : AmbientAffineSpace S → AmbientAffineSpace T) (φ : Form T →ₐ[ℂ] Form S) : Prop where
  maps : ∀ x ∈ locus S, p x ∈ locus T
  out {f} : Smooth f → ∃ g, Smooth g ∧ (∀ x ∈ locus S, g x = f (p x)) ∧ φ (res (fn f)) = res (fn g) ∧ φ (df f) = df g

theorem IsMap.induced {e} {F : AmbientAffineSpace S → AmbientAffineSpace T} (h : IsMap e F) : Induced F h.pull := ⟨fun x m => (h.maps x m).1, fun s => ⟨_, h.smooth_comp s, fun _ _ => rfl,
  congrArg res (pull_fn F), h.pull_res.trans (res_congr fun x m => by simp [pull_apply, fderiv_comp x (s.smooth (h.maps x m).1).diff (h.diff x)])⟩⟩

namespace Induced
variable {p q : AmbientAffineSpace S → AmbientAffineSpace T} {φ ψ : Form T →ₐ[ℂ] Form S} {a : Form T} (h : Induced p φ)
include h

theorem comp {q : AmbientAffineSpace U → AmbientAffineSpace S} {ψ} (k : Induced q ψ) : Induced (p ∘ q) (ψ.comp φ) := ⟨fun x m => h.1 _ (k.1 x m), fun s =>
  let ⟨_, s, a, b⟩ := h.2 s; let ⟨g, s, c, d⟩ := k.2 s; ⟨g, s, fun x m => (c x m).trans (a _ (k.1 x m)), by simp [b, d]⟩⟩

theorem unique (k : Induced q ψ) (e : ∀ f, Smooth f → ∀ x ∈ locus S, f (p x) = f (q x)) (m : a ∈ basic T) : φ a = ψ a := by
  have key {f} (s : Smooth f) : φ (res (fn f)) = ψ (res (fn f)) ∧ φ (df f) = ψ (df f) := by
    obtain ⟨⟨_, u, a, b⟩, _, v, c, d⟩ := And.intro (h.2 s) (k.2 s)
    simpa only [b, d] using u.congr v fun x m => by rw [a x m, c x m, e f s x m]
  obtain ⟨α, b : Basic α, rfl⟩ := m
  induction b with
  | fn s => exact (key s).1
  | df s => exact (key s).2
  | add _ _ a b | mul _ _ a b => simp only [map_add, map_mul, a, b]

theorem exists_basic {α} (b : Basic α) : φ (scale (-1) (res α)) = scale (-1) (φ (res α)) ∧ ∃ β, Basic β ∧ res β = φ (res α) ∧ res (d β) = φ (res (d α)) := by
  have one {S} {f : AmbientAffineSpace S → ℂ} (s : Smooth f) : res (d (fn f)) = df f := res_congr fun _ m => d_fn (s.smooth m).diff
  have two {S} {f : AmbientAffineSpace S → ℂ} (s : Smooth f) : res (d fun x => ι (fderiv ℝ f x)) = 0 := (res_congr fun _ m => d_d (s.smooth m)).trans res.map_zero
  have odd {S} (f : AmbientAffineSpace S → ℂ) : scale (-1) (df f) = -df f := (congrArg res (funext fun _ => Ext.par_ι _)).trans (map_neg res _)
  induction b with
  | fn s => exact let ⟨_, t, _, e⟩ := h.2 s; ⟨by simp [e], _, .fn t, by simp [e, one s, one t]⟩
  | df s => exact let ⟨_, t, _, e⟩ := h.2 s; ⟨by simp [← df.eq_1, odd, e], _, .df t, e.2.symm, by rw [two s, two t, map_zero]⟩
  | add p q a b => exact let ⟨u, _, a, e⟩ := a; let ⟨v, _, b, f⟩ := b; ⟨by simp [u, v], _, a.add b, by simp [a.d_add b, p.d_add q, e, f]⟩
  | mul p q a b => exact let ⟨u, _, a, e⟩ := a; let ⟨v, _, b, f⟩ := b; ⟨by simp [u, v], _, a.mul b, by simp [a.d_mul b, p.d_mul q, ← scale_res, u, e, f]⟩

theorem closed : a ∈ closed T → φ a ∈ closed S := fun ⟨_, k, e⟩ => (h.exists_basic k.1).2.imp fun _ b => ⟨⟨b.1, by rw [b.2.2, k.2, map_zero]⟩, e ▸ b.2.1⟩

end Induced

theorem Smooth.of_minors {Y : Factor} {f : AmbientAffineSpace Y.blocks → ℂ} (s : Smooth f) {x y} (m : x ∈ opens Y.blocks) (n : y ∈ opens Y.blocks) (e : ∀ i j, x i * y j = x j * y i) : f x = f y := by
  obtain ⟨i, a⟩ := m ()
  obtain ⟨j, b⟩ := n ()
  refine (s.2 (t := fun _ => y ⟨(), i⟩ / x ⟨(), i⟩) (fun _ => div_ne_zero (right_ne_zero_of_mul (e _ ⟨(), j⟩ ▸ mul_ne_zero a b)) a) x).symm.trans (congrArg f (funext fun k => ?_))
  rw [torus_apply]; field_simp; linear_combination e k ⟨(), i⟩

variable [Algebra Qbar ℂ] {X Y : Factor}

theorem exists_special {x : AmbientAffineSpace X.blocks} (m : x ∈ locus _) {p : MvPolynomial X.Var Qbar} (n : aeval (up.symm x) p ≠ 0) :
    ∃ v y, LiesOnLine₂ (P := X) v y ∧ (∃ j, v j ≠ 0) ∧ eval v p ≠ 0 ∧ ∀ q, aeval (up.symm x) q = 0 → eval v q = 0 := by
  obtain ⟨j, nj⟩ := m.1 ()
  have : .X j * p ∉ (RingHom.ker (aeval (R := Qbar) (up.symm x))).radical := by rw [(RingHom.ker_isPrime _).radical]; simpa using ⟨nj, n⟩
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Qbar), MvPolynomial.mem_vanishingIdeal_iff] at this
  obtain ⟨v, z, n⟩ := not_forall₂.1 this
  rw [map_mul, mul_eq_zero, not_or, MvPolynomial.aeval_X] at n
  exact ⟨v, (exists_on ⟨j, n.1⟩ fun f e => (MvPolynomial.aeval_map_algebraMap Qbar ..).symm.trans
    (z _ ((MvPolynomial.aeval_map_algebraMap Qbar ..).trans (((up_locus (x := up.symm x)).1 m).2 f e)))).imp fun _ o => ⟨o, ⟨j, n.1⟩, n.2, z⟩⟩

structure Local (g : Morphism X Y) where
  poly : Y.Var → MvPolynomial X.Var Qbar
  on {v y} : LiesOnLine₂ v y → LiesOnLine₂ (eval v <| poly ·) (g y)

namespace Local
variable {g : Morphism X Y} (F G : Local g) {x v : AmbientAffineSpace X.blocks}

def fn (x : AmbientAffineSpace X.blocks) : AmbientAffineSpace Y.blocks := fun s => aeval (up.symm x) (F.poly s.2)

theorem hasFDerivAt (x) : HasFDerivAt (𝕜 := ℂ) F.fn (.pi fun s => (∑ j, aeval (up.symm x) ((F.poly s.2).pderiv j) • .proj j) ∘L
    ContinuousLinearMap.pi fun j => .proj (R := ℂ) (φ := fun _ => ℂ) (⟨(), j⟩ : X.blocks.Var)) x :=
  hasFDerivAt_pi.2 fun s => (fderiv_eval (F.poly s.2) _).comp x (ContinuousLinearMap.pi fun j => .proj (R := ℂ) (φ := fun _ => ℂ) (⟨(), j⟩ : X.blocks.Var)).hasFDerivAt

theorem diff : Differentiable ℝ F.fn := fun x => ((F.hasFDerivAt x).restrictScalars ℝ).differentiableAt

theorem mem (m : x ∈ locus _) (n : F.fn x ∈ opens _) : F.fn x ∈ locus _ := (up_locus (x := up.symm (F.fn x))).2 ⟨up_opens.1 n, fun f e => by_contra fun z => by
  have key {K : Type} [Field K] {_ : Algebra ℤ K} (φ : _ →+* K) : φ (aeval F.poly f) = aeval (φ <| F.poly ·) f := (Jets.map_aeval_int ..).symm
  obtain ⟨v, y, o, -, n, -⟩ := exists_special m (p := aeval F.poly f) fun e => z ((key (aeval (R := Qbar) (up.symm x)).toRingHom).symm.trans e)
  exact n ((key (eval v)).trans ((F.on o).eqs e))⟩

theorem same {f} (s : Smooth f) (m : x ∈ locus _) (a : F.fn x ∈ opens _) (b : G.fn x ∈ opens _) : f (F.fn x) = f (G.fn x) := s.of_minors a b fun i j => by_contra fun z => by
  obtain ⟨v, y, o, -, n, -⟩ := exists_special m (p := F.poly i.2 * G.poly j.2 - F.poly j.2 * G.poly i.2) (by simpa [sub_eq_zero] using! z)
  exact n (by simpa [sub_eq_zero] using (F.on o).minor (G.on o) i.2 j.2)

theorem tangent (m : x ∈ locus _) (n : F.fn x ∈ opens _) (t : v ∈ tangent _ x) : fderiv ℝ F.fn x v ∈ tangent _ (F.fn x) := fun f k => by
  have d := ((((contDiff_eval f).differentiable (by simp)) _).hasFDerivAt.restrictScalars ℝ).comp x (F.diff x).hasFDerivAt
  simpa [d.fderiv] using fderiv_tangent d.differentiableAt (differentiableAt_const 0) m t
    (((F.diff x).continuousAt.eventually_mem (isOpen_opens.mem_nhds n)).mono fun y n m => (F.mem m n).2 f k)

def ofRat {f : Y.Var → MvPolynomial X.Var ℚ} {n} (d : ∀ j, (f j).IsHomogeneous n) (o : ∀ y, LiesOnLine₂ (aeval y.1.rep <| f ·) (g y)) : Local g :=
  ⟨fun j => (f j).map (algebraMap ℚ Qbar), fun h => by simpa only [MvPolynomial.eval_map] using! h.map d (o _)⟩

theorem ofRat_fn {f : Y.Var → MvPolynomial X.Var ℚ} {n d o} : (ofRat (g := g) (f := f) (n := n) d o).fn x = up (aeval (up.symm x) ∘ f) :=
  funext fun _ => MvPolynomial.aeval_map_algebraMap ..

variable (g) in
theorem exists_valid (m : x ∈ locus _) : ∃ F : Local g, F.fn x ∈ opens _ := by
  obtain ⟨v, y, o, nz, -, z⟩ := exists_special m (p := 1) (by simp)
  obtain ⟨n, f, d, ⟨j, n⟩, all⟩ := g.regular y
  exact ⟨ofRat d all, fun _ => ⟨j, fun e => o.ne_zero nz (d j) n ((MvPolynomial.eval_map ..).symm.trans (z _ e))⟩⟩

end Local

structure Choice (g : Morphism X Y) where
  at' : AmbientAffineSpace X.blocks → Local g
  valid : ∀ x ∈ locus _, (at' x).fn x ∈ opens _

instance (g : Morphism X Y) : Nonempty (Choice g) := by
  have : Nonempty (Local g) := ⟨0, fun _ => ⟨0, by simp⟩⟩
  choose! F h using fun x => Local.exists_valid g (x := x)
  exact ⟨F, h⟩

namespace Choice
variable {g : Morphism X Y} (c : Choice g)

def fn (x) := (c.at' x).fn x

def pull : Form Y.blocks →ₐ[ℂ] Form X.blocks := comap c.fn (fun x => fderiv ℝ (c.at' x).fn x) fun x m => ⟨Local.mem _ m (c.valid x m), fun _ => Local.tangent _ m (c.valid x m)⟩

theorem pull_res (α) : c.pull (res α) = res fun x => Hodge.pull (c.at' x).fn α x := rfl

theorem scale_pull (z a) : scale z (c.pull a) = c.pull (scale z a) := by
  induction a; exact congrArg res (funext fun x => (Ext.map_scale _ _ fun v => by simp [((c.at' x).hasFDerivAt x).differentiableAt.fderiv_restrictScalars ℝ]).symm)

theorem induced_of (h : ∀ f, Smooth f → ∃ f', Smooth f' ∧ ∀ x ∈ locus _, f' x = f (c.fn x)) : Induced c.fn c.pull := ⟨fun x m => Local.mem _ m (c.valid x m), fun {f} s =>
  (h f s).imp fun f' ⟨t, e⟩ => ⟨t, e, (c.pull_res _).trans (res_congr fun x m => by simp [fn_apply, e x m, fn]), (c.pull_res _).trans <| by
    simp only [pull_apply, Ext.map_ι]
    refine res_ι fun x m v k => ?_
    have d := (s.smooth (Local.mem _ m (c.valid x m))).diff.hasFDerivAt.comp x ((c.at' x).diff x).hasFDerivAt
    rw [← d.fderiv]
    exact fderiv_tangent d.differentiableAt (t.smooth m).diff m k ((((c.at' x).diff x).continuousAt.eventually_mem (isOpen_opens.mem_nhds (c.valid x m))).mono
      fun y n m => (Local.same _ _ s m n (c.valid y m)).trans (e y m).symm)⟩⟩

end Choice
end Arakelov.Hodge
