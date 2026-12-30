import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part25

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Classical
section
variable {F A : Type} [Group F] [AddCommGroup A] {H M : Subgroup F} (nm : ∀ a ∈ H, ∀ x ∈ M, a * x * a⁻¹ ∈ M) {l : F → A} (ad : ∀ x ∈ M, ∀ x' ∈ M, l (x * x') = l x + l x')
include ad in
theorem additive_form_conj_eq {a w : F} (ha : a ∈ M) (hw : w ∈ M) : l (a * w * a⁻¹) = l w := by
  have l1 : l 1 = 0 := by simpa using ad 1 M.one_mem 1 M.one_mem
  have := ad a ha a⁻¹ (M.inv_mem ha)
  rw [mul_inv_cancel, l1] at this
  rw [ad _ (M.mul_mem ha hw) _ (M.inv_mem ha), ad a ha w hw]
  calc l a + l w + l a⁻¹ = l w + (l a + l a⁻¹) := by abel
    _ = l w := by rw [← this, add_zero]
include nm in
theorem inv_pow_mul_pow_mem₂ {a b : F} (ha : a ∈ H) (hab : a⁻¹ * b ∈ M) (j : ℕ) : (a ^ j)⁻¹ * b ^ j ∈ M := by
  induction j with
  | zero => simp
  | succ j h =>
    have := M.mul_mem (nm _ (H.inv_mem (H.pow_mem ha j)) _ hab) h
    rwa [show (a ^ j)⁻¹ * (a⁻¹ * b) * (a ^ j)⁻¹⁻¹ * ((a ^ j)⁻¹ * b ^ j) = (a ^ (j + 1))⁻¹ * b ^ (j + 1) by rw [pow_succ' a, pow_succ' b]; group] at this
include nm ad in
theorem form_conj_pow_eq_of_same_class {a b : F} (ha : a ∈ H) (hab : a⁻¹ * b ∈ M) (j : ℕ) {w : F} (hw : w ∈ M) : l (b ^ j * w * (b ^ j)⁻¹) = l (a ^ j * w * (a ^ j)⁻¹) := by
  have h := inv_pow_mul_pow_mem₂ nm ha hab j
  have e : b ^ j * w * (b ^ j)⁻¹ = (a ^ j * ((a ^ j)⁻¹ * b ^ j) * (a ^ j)⁻¹) * (a ^ j * w * (a ^ j)⁻¹) * (a ^ j * ((a ^ j)⁻¹ * b ^ j) * (a ^ j)⁻¹)⁻¹ := by group
  rw [e, additive_form_conj_eq ad (nm _ (H.pow_mem ha j) _ h) (nm _ (H.pow_mem ha j) _ hw)]
theorem inf_conj_vertex_group_eq_map_conj {O D₀ : Subgroup F} {g g' d : F} (hd : d ∈ D₀) (hq : g' * d * g⁻¹ ∈ O) :
    O ⊓ D₀.map (MulAut.conj g').toMonoidHom = (O ⊓ D₀.map (MulAut.conj g).toMonoidHom).map (MulAut.conj (g' * d * g⁻¹)).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_inf, V.xz_mem]
  have hO : (g' * d * g⁻¹)⁻¹ * x * (g' * d * g⁻¹) ∈ O ↔ x ∈ O := by rw [O.mul_mem_cancel_right hq, O.mul_mem_cancel_left (O.inv_mem hq)]
  have hD : g⁻¹ * ((g' * d * g⁻¹)⁻¹ * x * (g' * d * g⁻¹)) * g ∈ D₀ ↔ g'⁻¹ * x * g' ∈ D₀ := by
    rw [show g⁻¹ * ((g' * d * g⁻¹)⁻¹ * x * (g' * d * g⁻¹)) * g = d⁻¹ * (g'⁻¹ * x * g') * d by group, D₀.mul_mem_cancel_right hd, D₀.mul_mem_cancel_left (D₀.inv_mem hd)]
  exact and_congr hO.symm hD.symm
end
section
variable {F : Type} [Group F] [TopologicalSpace F]
theorem continuous_extend_zero_of_isClopen_subgroup {T : Type} [TopologicalSpace T] [Zero T] (N : Subgroup F) (o : IsOpen (N : Set F)) (c : IsClosed (N : Set F)) (φ : N → T) (h : Continuous φ) : Continuous fun x => if m : x ∈ N then φ ⟨x, m⟩ else 0 := by
  have e : IsOpenEmbedding (Subtype.val : N → F) := o.isOpenEmbedding_subtypeVal
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases m : x ∈ N
  · exact (e.continuousAt_iff (x := ⟨x, m⟩)).1 (h.congr fun y => show φ y = if m : y.1 ∈ N then φ ⟨y.1, m⟩ else 0 by rw [dif_pos y.2]).continuousAt
  · exact (continuousAt_const (y := (0 : T))).congr (mem_of_superset (c.isOpen_compl.mem_nhds m) fun y hy => show (0 : T) = if m : y ∈ N then φ ⟨y, m⟩ else 0 by rw [dif_neg (show y ∉ N from hy)])
variable [IsTopologicalGroup F]
theorem mul_comm_of_mem_procyclic₅ [T2Space F] {c a b : F} (ha : a ∈ Cyc c) (hb : b ∈ Cyc c) : a * b = b * a :=
  congrArg Subtype.val ((Subgroup.commGroupTopologicalClosure (Subgroup.zpowers c) fun x y => by
    obtain ⟨x, n, rfl⟩ := x
    obtain ⟨y, m, rfl⟩ := y
    exact Subtype.ext ((Commute.refl c).zpow_zpow n m)).mul_comm ⟨a, ha⟩ ⟨b, hb⟩)
variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : CuspidalGraphOfGroups F k 0} {y : Fin 0 → F}
theorem edge_group_mem_vertex_group_of_meet (s : G.Str p y) (rg : G.Rig) {i v} {h g x c : F} (x1 : x ≠ 1) (hx : h * x * h⁻¹ ∈ Cyc (G.c i)) (xv : g⁻¹ * x * g ∈ G.D v) (hc : h * c * h⁻¹ ∈ Cyc (G.c i)) : g⁻¹ * c * g ∈ G.D v := by
  obtain ⟨c1, c0⟩ := edge_group_mem_both_vertex_groups s i hc
  obtain ⟨rfl, m⟩ | ⟨rfl, m⟩ := rg.2.1 i v (h * g) (h * x * h⁻¹) (fun e => x1 (by simpa using e)) hx (by rw [show (h * g)⁻¹ * (h * x * h⁻¹) * (h * g) = g⁻¹ * x * g by group]; exact xv)
  · have := (G.D _).mul_mem ((G.D _).mul_mem ((G.D _).inv_mem m) c1) m
    rwa [show (h * g)⁻¹ * (h * c * h⁻¹) * (h * g) = g⁻¹ * c * g by group] at this
  · have := (G.D _).mul_mem ((G.D _).mul_mem ((G.D _).inv_mem m) c0) m
    rwa [show ((G.t i)⁻¹ * (h * g))⁻¹ * ((G.t i)⁻¹ * (h * c * h⁻¹) * G.t i) * ((G.t i)⁻¹ * (h * g)) = g⁻¹ * c * g by group] at this
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
