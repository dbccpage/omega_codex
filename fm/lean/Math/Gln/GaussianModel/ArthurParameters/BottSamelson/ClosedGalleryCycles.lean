import Gln.GaussianModel.ArthurParameters.Trace.SplicedGallery
import Gln.GaussianModel.ArthurParameters.BottSamelson.Paving

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word.Basis
open RamanujanBound Variety Chow Satake Trace Cartan Chevalley
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n} {u w : List C.Node} {i j : ℕ} {ε : Satake.Sub w}
open scoped LaurentSeries

abbrev LastChamberEq (j : ℕ) (x : (G.B w k).Point) : Prop := ch w.length x = ch j x

def self : Mor (G.B w k) (G.B w k) := .of (Map.id _)

@[simp] theorem self_apply (x : (G.B w k).Point) : self.toFun x = x := by simp [self, Mor.of]

theorem isClosed_hull_closedGalleries (l : j ≤ w.length) : IsClosed (hull (LastChamberEq (G := G) (k := k) (w := w) j)) := by
  simpa only [self_apply] using isClosed_hull_chamber_eq (G := G) (k := k) le_rfl l self self

theorem last_mem {m : Gal k} (r : G.Retracts w (bits ε) m) : G.last w m ∈ G.I (loop k) ↔ walk w ε.1 = 1 := by
  rw [← G.pos_eq_one _ (G.chamber_mem w m _), r _ le_rfl, path_bits le_rfl, List.take_length]

theorem mem_hull_lastChamberEq_iff_walk_eq_one {m : Gal k} (r : G.Retracts w (bits ε) m) : pt G w m ∈ hull (LastChamberEq 0) ↔ walk w ε.1 = 1 := by
  rw [mem_hull (isMax_pt m), LastChamberEq, chamber_point le_rfl, word_chamber_zero, eq_comm, QuotientGroup.eq, inv_one, one_mul, last_mem r]

variable (G) in
theorem retracts_free {c : ℕ → k} (z : ∀ j ∉ (retraction w).free ε, c j = 0) : G.Retracts w (bits ε) (chart (bits ε) c) :=
  G.retracts_chart w _ fun j _ no => z j (mt mem_free.1 no)

theorem origin_mem_core : origin k G ε ∈ hull (LastChamberEq 0) ↔ walk w ε.1 = 1 := mem_hull_lastChamberEq_iff_walk_eq_one (retracts_free G fun _ _ => rfl)

theorem cell_mem_core (h : walk w ε.1 = 1) : (retraction w).cell k G ε ∈ hull (LastChamberEq 0) :=
  face_mem (isClosed_hull_closedGalleries w.length.zero_le) fun _ z => (mem_hull_lastChamberEq_iff_walk_eq_one (retracts_free G z)).2 h

theorem mem_rat_core {z : Chow.Cycle (G.B w k)} (o : z ∈ OnHull (LastChamberEq 0)) (zero : degree z = 0) : z ∈ Trace.Rat (LastChamberEq 0) :=
  mem_rat (upper_hull _) (fun _ _ r m => cell_mem_core ((mem_hull_lastChamberEq_iff_walk_eq_one r).1 m)) o zero

variable (G k) in
theorem exists_core {v d} (m : v ∈ (H w).L d) (sub : ∀ ε, v ε ≠ 0 → walk w ε.1 = 1) :
    ∃ z ∈ OnHull (LastChamberEq (G := G) (k := k) 0), HasClass z v ∧ ∀ y ∈ z.support, y.dim + d = w.length :=
  (retraction w).exists_hasClass (upper_hull _) (fun _ m => cell_mem_core (origin_mem_core.1 m)) m fun ε ne => origin_mem_core.2 (sub ε ne)

variable (G k) in
theorem exists_core_cons (s : C.Node) {v d} (m : v ∈ (H w).L d) (sub : ∀ ε, v ε ≠ 0 → walk w ε.1 = 1) :
    ∃ z ∈ OnHull (LastChamberEq (G := G) (k := k) (w := s :: w) 1), HasClass z fun ε => Obj.up s.aff v (Sub.cons.symm ε) := by
  classical
  let F (x : Bool × Satake.Sub w) : ℕ → Prop | 0 => x.1 | j + 1 => j ∈ (retraction w).free x.2
  let O : Order (s :: w) := ⟨fun ε => {j ∈ .range (w.length + 1) | F (Sub.cons.symm ε) j}, fun _ m => Finset.mem_range.1 (Finset.mem_of_mem_filter _ m), by
    intro ε ε'
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (Sub.cons.surjective ε) (Sub.cons.surjective ε')
    rintro (_ | j) l h
    · simp [F, bits]
    · simpa [F, bits, show j < w.length by simpa using l] using (retraction w).iff (ε := x.2) (ε' := y.2) (j := j) (by simpa using l) fun i p => h (i + 1) (by omega)⟩
  have key (x) {c : ℕ → k} (z : ∀ j ∉ O.free (Sub.cons x), c j = 0) : pt G (s :: w) (chart (bits (Sub.cons (s := s) x)) c) ∈ hull (LastChamberEq 1) ↔ walk w x.2.1 = 1 := by
    rw [← last_mem (retracts_free G (ε := x.2) (c := fun j => c (j + 1)) fun j no => z _ (by simp [O, F, no])), mem_hull (isMax_pt _), LastChamberEq, chamber_point le_rfl, chamber_point (by simp),
      show chart (bits (Sub.cons (s := s) x)) c = Trace.cons (chart (bits (Sub.cons (s := s) x)) c 0) (chart (bits x.2) fun j => c (j + 1)) by ext1 (_ | _) <;> rfl,
      List.length_cons, chamber_cons, chamber_cons _ _ _ 0, eq_comm, QuotientGroup.eq]
    simp
  refine (O.exists_hasClass (d := d) (upper_hull _) (Sub.cons.surjective.forall.2 fun x m => face_mem (isClosed_hull_closedGalleries (by simp)) fun c z => (key x z).2 ((key x fun _ _ => rfl).1 m))
    ((Obj.mem_map _).2 (Obj.up_mem s.aff m)) (Sub.cons.surjective.forall.2 fun x ne => (key x fun _ _ => rfl).2 (sub _ fun z => ne ?_))).imp fun _ h => ⟨h.1, h.2.1⟩
  simp [z]

end ArthurParameters.Word.Basis
