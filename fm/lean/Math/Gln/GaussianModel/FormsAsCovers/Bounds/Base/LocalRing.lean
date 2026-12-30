import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Basic
import Gln.GaussianModel.Foundations.Laurent.RichFields.Basic

noncomputable section
namespace FormsAsCovers.Bound.Base
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub FormsAsCovers.Tuples
open GaussianFoundations.Galois (SubField turn)

variable {L M : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

section
variable [Ranked L] [Ranked M] (φ : Spec L M) {x y : Op L} {x' y' : Op M}

def Has (x : Op L) (x' : Op M) : Prop := φ x.graph = x'.graph

variable {φ}

theorem Has.of_le (h : x'.graph ≤ φ x.graph) : Has φ x x' := (eq_of_le_of_rk_le h (by simp)).symm

theorem transfer {x : ι → Op L} {x' : ι → Op M} (h : ∀ i, Has φ (x i) (x' i)) (f : Mat α ι) (g : Mat ι κ) {X : L.Sub α} {Y : L.Sub κ}
    (le : ∀ u ∈ X, g.app (fun i => x i (f.app u i)) ∈ Y) {u} (m : u ∈ φ X) : g.app (fun i => x' i (f.app u i)) ∈ φ Y := by
  let d (i : ι) : Mat (ι ⊕ ι) (Unit ⊕ Unit) := .pull (Sum.map (fun _ => i) fun _ => i)
  let H : L.Sub (ι ⊕ ι) := (X.map f).comap .fst ⊓ inter fun i => (x i).graph.comap (d i)
  have mem {w} : w ∈ H ↔ (fun i => w (.inl i)) ∈ X.map f ∧ ∀ i, x i (w (.inl i)) = w (.inr i) := by simp [H, d, mem_graph]
  have val {w} (m : w ∈ φ H) (i) : x' i (w (.inl i)) = w (.inr i) := by
    have := φ.le_comap (X := H) (f := d i) (Y := (x i).graph) (fun w m => by simpa [d, mem_graph] using (mem.1 m).2 i) m
    rw [show φ.toFun (x i).graph = _ from h i] at this
    simpa [d, mem_graph] using this
  have onto : (φ H).map .fst = φ (H.map .fst) := eq_of_le_of_rk_le (φ.map_le ..) <| by
    rw [rk_map_eq (X := φ H) fun w m z => ?_, φ.rk_eq, φ.rk_eq]
    · exact rk_map_le ..
    have z (i) : w (.inl i) = 0 := by simpa using congrFun z i
    ext (i | i) <;> simp [← val m, z]
  have all : X ≤ (H.map .fst).comap f := fun u m => ⟨Sum.elim (f.app u) fun i => x i (f.app u i), mem.2 ⟨⟨u, m, rfl⟩, by simp⟩, by simp⟩
  obtain ⟨w, n, e⟩ : f.app u ∈ (φ H).map .fst := onto ▸ φ.le_comap all m
  have := φ.le_comap (X := H) (f := g.comp .snd) (Y := Y) (fun w m => by
    obtain ⟨⟨u, m, e⟩, k⟩ := mem.1 m
    simpa [e, k] using le u m) n
  simpa [← e, val n] using this

theorem has_one : Has φ 1 1 := eq_of_le_of_rk_le (fun w m => by
  simpa [mem_graph, unit_fun_eq, sub_eq_zero] using
    φ.le_comap (X := (1 : Op L).graph) (f := .fst - .snd) (Y := ⊥) (fun w => by simp [mem_graph, unit_fun_eq, sub_eq_zero]) m) (by simp)

theorem Has.mul (h : Has φ x x') (k : Has φ y y') : Has φ (x * y) (x' * y') := .of_le fun w m => by
  have := transfer (φ := φ) (x := Sum.elim (fun _ : Unit => 1) fun _ : Unit => x) (x' := Sum.elim (fun _ => 1) fun _ => x')
    (by simp [has_one, h]) 1 1 (X := y.graph) (Y := (x * y).graph)
    (by simp +contextual [mem_graph]) (u := Sum.elim (fun _ => w (.inl ())) fun _ => y' (w (.inl ()))) (by rw [show φ y.graph = _ from k]; simp [mem_graph])
  convert this
  ext (_ | _) <;> simp [← mem_graph.1 m]

theorem Has.sub (h : Has φ x x') (k : Has φ y y') : Has φ (x - y) (x' - y') := .of_le fun w m => by
  have := transfer (φ := φ) (ι := Unit ⊕ Unit ⊕ Unit) (x := Sum.elim (fun _ => 1) (Sum.elim (fun _ => x) fun _ => y))
    (x' := Sum.elim (fun _ => 1) (Sum.elim (fun _ => x') fun _ => y')) (by simp [has_one, h, k]) (.pull fun _ => ()) (.prod 1 (.fst - .snd)) (X := ⊤)
    (Y := (x - y).graph) (by simp [mem_graph]) (u := fun _ => w (.inl ())) (by simp)
  convert this
  ext (_ | _) <;> simp [← mem_graph.1 m]

theorem has_zero : Has φ 0 0 := by simpa using (has_one (φ := φ)).sub has_one

theorem Has.neg (h : Has φ x x') : Has φ (-x) (-x') := by simpa using has_zero.sub h

theorem Has.add (h : Has φ x x') (k : Has φ y y') : Has φ (x + y) (x' + y') := by simpa using h.sub k.neg

variable (φ)

def integers : Subring (Op L) where
  carrier := {x | ∃ x', Has φ x x'}
  zero_mem' := ⟨_, has_zero⟩
  one_mem' := ⟨_, has_one⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩

def value (x : Op L) : Op M := Classical.epsilon (Has φ x)

variable {φ}

theorem has_value (h : x ∈ integers φ) : Has φ x (value φ x) := Classical.epsilon_spec h

theorem Has.value_eq (h : Has φ x x') : value φ x = x' := Op.graph_inj.1 (Eq.trans (Eq.symm (has_value ⟨_, h⟩)) h)

theorem mem_integers (h : ∀ w ∈ φ x.graph, w (.inl ()) = 0 → w (.inr ()) = 0) : x ∈ integers φ := by
  refine (Op.exists_graph.2 ⟨eq_of_le_of_rk_le le_top ?_, bot_unique fun w m => ?_⟩).imp fun _ => Eq.symm
  · rw [rk_map_eq fun w m z => ?_]
    · simp
    have z : w (.inl ()) = 0 := by simpa using congrFun z ()
    ext (_ | _) <;> simp [z, h w m z]
  · simpa [unit_fun_eq] using h _ m

theorem isUnit_of_ker (h : x.ker = ⊥) : IsUnit x := Op.isUnit_iff_bijective.2
  ⟨Op.ker_eq_bot.1 h, Op.range_eq_top.1 (eq_of_le_of_rk_le le_top (by have := congrArg rk h; simp at this ⊢; linarith))⟩

theorem inverse_mem {z : Op L} (h : Has φ y y') (e : (y - x) * z = 1) (t : φ x.graph ⊓ φ y.graph = ⊥) : z ∈ integers φ := mem_integers fun w m n => by
  have := transfer (φ := φ) (ι := Unit ⊕ Unit ⊕ Unit) (x := Sum.elim (fun _ => 1) (Sum.elim (fun _ => y) fun _ => 1))
    (x' := Sum.elim (fun _ => 1) (Sum.elim (fun _ => y') fun _ => 1)) (by simp [has_one, h]) (.pair .snd (.pair .snd .fst)) (.prod 1 (.fst - .snd))
    (X := z.graph) (Y := x.graph) (fun u m => by
      have := DFunLike.congr_fun e (u (.inl ()))
      rw [Op.mul_apply, mem_graph.1 m, Op.one_apply] at this
      simp [mem_graph, ← this]) m
  simpa using congrFun (t.le ⟨this, by rw [show φ y.graph = _ from h]; exact mem_graph.2 (by simp [n])⟩) (.inl ())

end

variable [Tensor L]

theorem Has.turn [Tensor M] {φ : Spec L M} {x : Op L} {x' : Op M} (h : Has φ x x') (u : IsUnit x) (u' : IsUnit x') (X : L.Sub ι) :
    Op.turnEmb u' (φ X) = φ (Op.turnEmb u X) := eq_of_le_of_rk_le (fun w m => by
  obtain ⟨v, n, rfl⟩ := Op.mem_turn_graph.1 m
  simpa using transfer (fun _ : ι => h) 1 1 (X := X) (Y := Op.turnEmb u X) (fun v m => by simpa [Op.apply_mem_turn u]) n) (by simp [-Op.turnEmb_apply])

structure Point (k : SubField L) where
  M : Lin
  [tensor : Tensor M]
  val : Spec L M
  val_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : val (perm g X) = perm g (val X)
  val_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : k X → val (X.map f) = (val X).map f

attribute [instance] Point.tensor

namespace Point
variable {k : SubField L} (p : Point k) {x : Op L} {S : Set Site}

variable (k) in
def generic : Point k := ⟨L, (Emb.id L).toSpec, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mem (h : k x.graph) : x ∈ integers p.val := mem_integers fun w m z => by
  have := rk_exact .fst (p.val x.graph)
  rw [← p.val_map _ h] at this
  have : p.val x.graph ⊓ ker .fst = ⊥ := rk_eq_zero.1 (by simpa using this)
  exact congrFun (this.le ⟨m, by simpa [unit_fun_eq]⟩) _

theorem has (h : k x.graph) : Has p.val x (value p.val x) := has_value (p.mem h)

theorem graph_value (h : k x.graph) : (value p.val x).graph = p.val x.graph := Eq.symm (p.has h)

theorem norm_value (h : k x.graph) : ‖value p.val x‖ = ‖x‖ := by
  rw [← Op.rk_range, Op.range, p.graph_value h, ← p.val_map _ h, p.val.rk_eq]; rfl

theorem on_val {X : L.Sub ι} (h : On S X) : On S (p.val X) := h.imp fun _ h => ⟨h.1, h.2.1, fun g e => by rw [← p.val_perm, h.2.2 g e]⟩

end Point
end FormsAsCovers.Bound.Base
