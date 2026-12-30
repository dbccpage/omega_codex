import Gln.GaussianModel.Arakelov.Hodge.ProductsOfClasses
import Gln.GaussianModel.Arakelov.CycleClasses.GraphAction
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.InducedMaps

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory CartesianMonoidalCategory GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate Super Module
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} [Algebra Qbar ℂ] {X Y P : Factor} {V W : Obj}
open GaussianVarieties.Statement Filter Topology
open MvPolynomial (aeval eval)
open scoped ContDiff

variable (Y) in
def row (k : P.Var) : Local (Weil.right P Y) := ⟨fun j => .X (cell (k, j)), fun o => by simpa using! o.parts.2 k⟩

theorem row_fn (k : P.Var) (x s) : (row Y k).fn x s = x ⟨(), cell (k, s.2)⟩ := MvPolynomial.aeval_X ..

theorem exists_row {x} (m : x ∈ opens (segre P Y).blocks) : ∃ k : P.Var, (row Y k).fn x ∈ opens _ :=
  let ⟨(k, j), n⟩ := cell.surjective.exists.1 (m ()); ⟨k, fun _ => ⟨j, by rwa [row_fn]⟩⟩

theorem Choice.induced_right (c : Choice (Weil.right P Y)) : Induced c.fn c.pull := c.induced_of fun f s => by
  let N : ℝ := Fintype.card (segre P Y).Var
  let u (k) (x : AmbientAffineSpace (segre P Y).blocks) := 2 * N * (entry () k k x).re - 1
  let r (k : (segre P Y).Var) := row Y (cell.symm k).1
  let w (k x) : ℂ := expNegInvGlue (u k x)
  have su {x} (m : x ∈ opens _) (k) : ContDiffAt ℝ ∞ (u k) x := (contDiffAt_const.mul (Complex.reCLM.contDiff.comp_contDiffAt x (smoothAt_entry m () k k))).sub contDiffAt_const
  have sw (k) : Smooth (w k) := ⟨fun x m => (isOpen_opens.eventually_mem m.1).mono fun x m =>
    (Complex.ofRealCLM.contDiff.comp expNegInvGlue.contDiff).comp_contDiffAt x (su m k), fun n x => by simp only [w, u, (smooth_entry ..).2 n]⟩
  have zero {x k} (m : x ∈ opens _) (n : (r k).fn x ∉ opens _) : ∀ᶠ y in 𝓝 x, w k y = 0 := by
    have : x ⟨(), k⟩ = 0 := by contrapose! n; exact fun _ => ⟨(cell.symm k).2, by simpa [r, row_fn]⟩
    exact ((su m k).continuousAt.eventually_le_const (u := 0) (by simp [u, entry, this])).mono (by simp [w])
  have pos (x) (m : x ∈ locus _) : (∑ k, w k) x ≠ 0 := by
    obtain ⟨k, -, p⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (f := 0) (g := (u · x)) (by
      have : ∑ k, entry () k k x = 1 := (Finset.sum_mul ..).symm.trans (mul_inv_cancel₀ (square_ne m.1 ()))
      have p : 0 < N := by positivity
      simp only [u, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, this]; simpa [N, two_mul] using p)
    simp only [Finset.sum_apply, w]
    exact mod_cast (Finset.sum_pos' (f := fun k => expNegInvGlue (u k x)) (fun _ _ => expNegInvGlue.nonneg _) ⟨k, Finset.mem_univ k, expNegInvGlue.pos_of_pos p⟩).ne'
  refine ⟨_, ((sum_mem (S := smooths _) fun k _ => sw k).inv pos).mul (g := ∑ k, w k * f ∘ (r k).fn)
    (sum_mem (S := smooths _) fun k _ => ⟨fun x m => ?_, fun {t} n x => congrArg₂ (· * ·) ((sw k).2 n x) (.trans (congrArg f (funext (by simp [r, row_fn]))) (s.2 n _))⟩), fun x m => ?_⟩
  · by_cases n : (r k).fn x ∈ opens _
    · exact (((sw k).1 x m).and (((r k).diff x).continuousAt.eventually (s.1 _ ((r k).mem m n)))).mono fun y h =>
        h.1.mul (h.2.comp y (contDiffAt_pi.2 fun _ => by simp only [r, row_fn]; fun_prop))
    · exact (zero m.1 n).eventually_nhds.mono fun y h => (contDiffAt_const (c := 0)).congr_of_eventuallyEq (h.mono (by simp +contextual))
  rw [Pi.mul_apply, Pi.inv_apply, inv_mul_eq_iff_eq_mul₀ (pos x m), Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases n : (r k).fn x ∈ opens _
  · exact congrArg (w k x * ·) ((r k).same _ s m n (c.valid x m))
  · simp [(zero m.1 n).self_of_nhds]

theorem exists_eval {x} (m : x ∈ locus V.S) : ∃ φ : V.var.A →ₐ[Qbar] ℂ, ∀ {P} (f : Arrow V (obj P)) j, f.fn x ⟨(), j⟩ = φ (form f.hom j) :=
  ⟨V.e.desc (aeval x) fun _ k => (MvPolynomial.eval_map ..).symm.trans (m.2 _ ((ideal_eq_map _).ge (Ideal.mem_map_of_mem _ k))), fun f j =>
    let ⟨_, _, r, v⟩ := f.lifts ⟨(), j⟩; (v x).trans ((V.e.desc_reduce ..).symm.trans (congrArg _ r))⟩

theorem Choice.seg_pull (c : Choice (Weil.right P Y)) {a} (h : a ∈ basic _) : (Arrow.of (seg P Y)).pull (c.pull a) = (Arrow.snd (obj P) (obj Y)).pull a :=
  (c.induced_right.comp (Arrow.of (seg P Y)).isMap.induced).unique (Arrow.snd (obj P) (obj Y)).isMap.induced (fun f s x m => by
    have k := ((Arrow.of (seg P Y)).isMap.maps x m).1
    obtain ⟨i, n⟩ := exists_row k.1
    obtain ⟨φ, e⟩ := exists_eval m
    have mul (j) : form (seg P Y) (cell (i, j)) = form (fst ..) i * form (snd ..) j :=
      eq_of_coords (form_mem ..) (Variety.mul_mem _ (form_mem ..) (form_mem ..) (degree_seg P Y (𝟙 _)).symm) fun v => (value_seg P Y (𝟙 _) v i j).trans (map_mul ..).symm
    exact (Local.same _ _ s k (c.valid _ k) n).trans (s.of_minors n (m.1 <| .inr ·) fun ⟨_, a⟩ ⟨_, b⟩ => by
      rw [row_fn, row_fn, e, e, e, e, Arrow.of_hom, mul, mul, map_mul, map_mul]; exact mul_right_comm ..)) h

theorem Choice.factor {g : Morphism X Y} (c : Choice g) (d : Choice (Weil.right (space (rows g)) Y)) (f) (s : Smooth f) (x) (m : x ∈ locus _) :
    f (d.fn ((Arrow.of (matrix g)).fn x)) = f (c.fn x) := by
  have k := ((Arrow.of (matrix g)).isMap.maps x m).1
  obtain ⟨i, n⟩ := exists_row k.1
  obtain ⟨φ, e⟩ := exists_eval (V := obj X) m
  obtain ⟨N, deg⟩ := SubvarietyCycleClass.exists_smul_degree (Weil.degree (matrix g))
  choose p _ _ eq using fun j => exists_poly (deg ▸ form_mem (matrix g) (cell (i, j)))
  obtain ⟨l, nz⟩ := m.1 ()
  let G : Local g := ⟨fun j => .X l * p j, fun {v y} o => by
    by_cases z : v l = 0
    · exact ⟨0, by simp [z]⟩
    obtain ⟨v, rfl⟩ := exists_pt ⟨l, z⟩ fun _ => o.eqs
    rw [← image_eq o, ← right_matrix]
    exact ((on_image (matrix g) v).parts.2 i).mul _ fun j => (map_mul ..).trans (congrArg _ ((MvPolynomial.comp_aeval_apply _ v.eval _).symm.trans (congrArg v.eval (eq j))))⟩
  have : G.fn x = torus (fun _ => x ⟨(), l⟩) ((row Y i).fn ((Arrow.of (matrix g)).fn x)) := funext fun j => by
    rw [torus_apply, row_fn, e, Arrow.of_hom, ← eq, MvPolynomial.comp_aeval_apply]
    exact (map_mul ..).trans (congrArg₂ (· * aeval · (p j.2)) (MvPolynomial.aeval_X ..) (funext (e (.id _))))
  rw [fn, Local.same _ _ s k (d.valid _ k) n, ← s.2 fun _ => nz, ← this]
  exact G.same _ s m (this ▸ (torus_mem (fun _ => nz) (Local.mem _ k n)).1) (c.valid x m)

theorem Choice.induced {g : Morphism X Y} (c : Choice g) : Induced c.fn c.pull := c.induced_of fun f s =>
  (((Classical.arbitrary (Choice _)).induced_right.comp (Arrow.of (matrix g)).isMap.induced).2 s).imp fun _ h => ⟨h.1, fun x m => (h.2.1 x m).trans (c.factor _ f s x m)⟩

theorem Choice.pull_cycles {g : Morphism X Y} (c : Choice g) {a m} (h : a ∈ cycles _ m) : c.pull a ∈ cycles _ m :=
  ⟨c.induced.closed h.1, mem_charge.2 fun z e => by rw [c.scale_pull, mem_charge.1 h.2 z e, map_smul]⟩

open Arakelov.Statement in
theorem Agrees.pull {g : Morphism X Y} (c : Choice g) {n a} {α : DiffForm Y n} {β : DiffForm X n} (h : Agrees α a) (b : a ∈ basic _)
    (e : ∀ e (f : Y.Var → MvPolynomial X.Var ℚ), (∀ j, (f j).IsHomogeneous e) → (∀ y, ∃ c, ∀ j, aeval y.1.rep (f j) = c * (g y).1.rep j) →
      ∀ x v, Tangent x v → aeval x ∘ f ≠ 0 → β x v = α (aeval x ∘ f) fun i j => along (f j) x (v i)) : Agrees β (c.pull a) := by
  classical
  refine ⟨by rw [mem_ofDegree, c.scale_pull, mem_ofDegree.1 h.1, map_smul], fun {x v} t => ?_⟩
  have s := tangent_iff.1 t
  obtain ⟨_, y, o, nz, -, z⟩ := exists_special s.1 (p := 1) (by simp)
  obtain ⟨_, f, d, ⟨j, n⟩, all⟩ := g.regular y
  let G := Local.ofRat d all
  replace n : G.fn (up x) ∈ opens _ := fun _ => ⟨j, fun e => o.ne_zero nz (d j) n ((MvPolynomial.eval_map ..).symm.trans (z _ e))⟩
  let c' : Choice g := ⟨Function.update c.at' (up x) G, fun y m => by by_cases e : y = up x <;> simp [e, n, c.valid y m]⟩
  have p : G.fn (up x) = up (aeval x ∘ f) := Local.ofRat_fn
  have q (v) : fderiv ℝ G.fn (up x) (up v) = up fun j => along (f j) x v := by
    rw [((G.hasFDerivAt _).restrictScalars ℝ).fderiv]; ext; simp [G, Local.ofRat, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap]; rfl
  have k : Tangent (aeval x ∘ f) fun i j => along (f j) x (v i) := tangent_iff.2 ⟨p ▸ G.mem s.1 n, fun i => by simpa only [p, q, Function.comp_apply] using! G.tangent s.1 n (s.2 i)⟩
  rw [e _ f d all x v t k.1, ← h.2 k, c.induced.unique c'.induced (fun f s x m => Local.same _ _ s m (c.valid x m) (c'.valid x m)) b]
  induction a
  rw [c'.pull_res, Tangents.value_res, Tangents.value_res]; simp [c', Hodge.pull_apply, p, q, Function.comp_def]

end Arakelov.Hodge
