import Gln.GaussianModel.AllRanks.ModeratePlaces.Defs
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Values

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (lin toOp Op)
open scoped GaussianFoundations.Laurent

namespace Place

variable {L Ω : Lin} [Tensor Ω] {B : SubField Ω}

def mapOf : Op L →+* L.Map Unit Unit :=
  ⟨⟨⟨fun a => ⟨fun v _ => a (v ()), a.graph, fun _ _ => by simp [Laurent.unit_fun_eq]⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

@[simp] theorem mapOf_apply (a : Op L) (v i) : mapOf a v i = a (v ()) := rfl

@[simp] theorem graph_mapOf (a : Op L) : (mapOf a).graph = a.graph := rel_ext fun _ _ => by simp [Laurent.unit_fun_eq]

theorem mapOf_injective : Function.Injective (mapOf (L := L)) := fun a b e => Op.graph_inj.1 (by rw [← graph_mapOf, e, graph_mapOf])

theorem mapOf_surjective : Function.Surjective (mapOf (L := L)) := fun f =>
  ((Op.exists_graph (Γ := f.graph)).2 (by simp)).imp fun _ e => Lin.Map.graph_injective (by simpa)

variable (B) in
def opIncl : Op B.lin →+* Ω.Map Unit Unit := (B.incl.toHom.onEnd Unit).comp mapOf

@[simp] theorem graph_opIncl (a : Op B.lin) : (opIncl B a).graph = B.incl a.graph :=
  (B.incl.toHom.map_graph (f := mapOf a)).symm.trans (by rw [graph_mapOf])

theorem opIncl_injective : Function.Injective (opIncl B) := fun a b e =>
  Op.graph_inj.1 (B.incl.toEmb.eq_iff.1 (by simpa using congrArg Lin.Map.graph e))

theorem exists_opIncl {f : Ω.Map Unit Unit} (m : B f.graph) : ∃ a, opIncl B a = f := by
  obtain ⟨G, e⟩ := B.exists_incl m
  obtain ⟨a, rfl⟩ := (Op.exists_graph (Γ := G)).2 ⟨B.incl.toEmb.eq_iff.1 (by simp [e]), B.incl.toEmb.eq_iff.1 (by simp [e])⟩
  exact ⟨a, Lin.Map.graph_injective (by simpa)⟩

end Place

namespace ValuedPoint

open Place

variable {Ω : Lin} [Tensor Ω] {B : SubField Ω} (x : ValuedPoint B) {f f' : Ω.Map Unit Unit}

def Takes (f : Ω.Map Unit Unit) (b : x.Field) : Prop := B f.graph ∧ x.point f.graph = (toOp x.Field b).graph

def total : Point B.lin (lin x.Field) := x.point.after B.incl fun _ _ => B.incl_mem

variable {x} {b b' : x.Field}

theorem takes_opIncl {a : Op B.lin} : x.Takes (opIncl B a) b ↔ QuaternionForms.HasValue x.total.toSpec a (toOp _ b) := by
  simp only [Takes, graph_opIncl, SubField.incl_mem, true_and]; rfl

theorem Finite.takes (h : x.Finite f) : x.Takes f (x.val f) := ⟨h.1, h.eq⟩

theorem val_of_not (h : ¬x.Finite f) : x.val f = 0 := by simp [val, h]

namespace Takes

theorem finite (h : x.Takes f b) : x.Finite f := ⟨h.1, b, h.2⟩

theorem val_eq (h : x.Takes f b) : x.val f = b := (toOp _).injective (Op.graph_inj.1 (h.finite.eq.symm.trans h.2))

protected theorem one : x.Takes 1 1 := by rw [← map_one (opIncl B), takes_opIncl, _root_.map_one]; exact .one

protected theorem zero : x.Takes 0 0 := by rw [← map_zero (opIncl B), takes_opIncl, map_zero]; exact .zero

protected theorem add (h : x.Takes f b) (k : x.Takes f' b') : x.Takes (f + f') (b + b') := by
  obtain ⟨a, rfl⟩ := exists_opIncl h.1
  obtain ⟨a', rfl⟩ := exists_opIncl k.1
  rw [← map_add, takes_opIncl, map_add]; exact (takes_opIncl.1 h).add (takes_opIncl.1 k)

protected theorem sub (h : x.Takes f b) (k : x.Takes f' b') : x.Takes (f - f') (b - b') := by
  obtain ⟨a, rfl⟩ := exists_opIncl h.1
  obtain ⟨a', rfl⟩ := exists_opIncl k.1
  rw [← map_sub, takes_opIncl, map_sub]; exact (takes_opIncl.1 h).sub (takes_opIncl.1 k)

protected theorem mul (h : x.Takes f b) (k : x.Takes f' b') : x.Takes (f * f') (b * b') := by
  obtain ⟨a, rfl⟩ := exists_opIncl h.1
  obtain ⟨a', rfl⟩ := exists_opIncl k.1
  rw [← map_mul, takes_opIncl, map_mul]; exact (takes_opIncl.1 h).mul (takes_opIncl.1 k)

protected theorem neg (h : x.Takes f b) : x.Takes (-f) (-b) := by simpa using Takes.zero.sub h

theorem copy {g} (h : x.Takes f b) (e : perm g f.graph = f'.graph) : x.Takes f' (g • b) := by
  rw [Takes, ← e, x.point.map_perm g h.1, h.2, map_smul, Op.graph_smul]
  exact ⟨B.perm_mem g h.1, rfl⟩

end Takes

@[simp] theorem val_one : x.val 1 = 1 := Takes.one.val_eq

@[simp] theorem val_zero : x.val 0 = 0 := Takes.zero.val_eq

theorem val_add (h : x.Finite f) (k : x.Finite f') : x.val (f + f') = x.val f + x.val f' := (h.takes.add k.takes).val_eq

theorem val_sub (h : x.Finite f) (k : x.Finite f') : x.val (f - f') = x.val f - x.val f' := (h.takes.sub k.takes).val_eq

theorem val_mul (h : x.Finite f) (k : x.Finite f') : x.val (f * f') = x.val f * x.val f' := (h.takes.mul k.takes).val_eq

theorem val_copy {g} (e : perm g f.graph = f'.graph) : x.val f' = g • x.val f := by
  by_cases h : x.Finite f
  · exact (h.takes.copy e).val_eq
  · rw [val_of_not h, smul_zero]
    exact val_of_not fun k => h (k.takes.copy (g := g⁻¹) (by rw [← e, perm_inv_perm])).finite

theorem lies_val {S} (o : On S f.graph) : Laurent.Lies S (x.val f) :=
  let ⟨T, l, c, e⟩ := o; ⟨T, l, c, fun g h => (val_copy (e g h)).symm⟩

theorem val_apart (i : Indep f.graph f'.graph) : x.val f ⫫ x.val f' := i.imp fun _ h => ⟨lies_val h.1, lies_val h.2⟩

end ValuedPoint

end Grand
