import Gln.GaussianModel.AllRanks.ModeratePlaces.MatrixValues
import Gln.GaussianModel.AllRanks.Volume.SystemsNearUnits

noncomputable section

namespace Grand.Place

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass
open Lower (Cost rels tiltedCostHeight Spans)
open Volume (Rep sp)
open scoped Pointwise Grand.Volume

variable {Ω Λ : Lin} [Tensor Ω] {k : SubField Ω} {β : Type} [Fintype β] {h : Cost k} {S T : Set (Op Ω)} {s t : ℝ}

omit [Tensor Ω] in
theorem map_rels (e : Hom Ω Λ) (g : β → Op Ω) : e (rels fun b => mapOf (g b)) = rels fun b => mapOf (Op.mapHom e (g b)) := by
  have (x : Op Ω) : mapOf (x.map e) = e.onMap (mapOf x) := Lin.Map.graph_injective (by rw [← e.map_graph]; simp)
  simp [rels, this]

def RowsBounded (h : Cost k) (S : Set (Op Ω)) (s : ℝ) : Prop := ∀ ⦃β : Type⦄ [Fintype β] ⦃g : β → Op Ω⦄, (∀ b, g b ∈ S) → h (rels fun b => mapOf (g b)) ≤ s

variable (k) in
def combs (S : Set (Op Ω)) : Set (Op Ω) := {x | ∃ (γ : Type) (_ : Fintype γ) (w c : γ → Op Ω), (∀ j, w j ∈ S ∧ k (c j).graph) ∧ ∑ j, w j * c j = x}

theorem operatorSizeLe_range (h : Cost k) (g : β → Op Ω) : RowsBounded h (.range g) (h (rels fun b => mapOf (g b))) := fun _ _ g' m => by
  choose π e using m
  simpa only [e] using h.rels_sub (g := fun b => mapOf (g b)) π

namespace RowsBounded

theorem mono (c : RowsBounded h S s) (l : T ⊆ S) (l' : s ≤ t := by exact le_rfl) : RowsBounded h T t := fun _ _ _ m => (c fun b => l (m b)).trans l'

protected theorem one : RowsBounded h 1 0 := (operatorSizeLe_range h fun _ : Unit => 1).mono (by simp)
  (h.const (by rw [Lower.rels_unit, _root_.map_one]; exact Class.HasMap.one.preimage (Class.bot _))).le

theorem twist (c : RowsBounded h S s) {g : β → Op Ω} (m : ∀ b, g b ∈ S) (e : β → Op Ω) : RowsBounded h (.range fun b => g b * e b) (s + ∑ b, h (e b).graph) :=
  (operatorSizeLe_range h _).mono le_rfl (by grw [← c m]; simpa using h.rels_comp (g := fun b => mapOf (g b)) id fun b => mapOf (e b))

protected theorem combs (c : RowsBounded h S s) : RowsBounded h (combs k S) s := fun β _ g m => by
  classical
  choose γ _ w x m e using m
  refine (Lower.Generates.cost_rels_le_of_generates ⟨fun b j => if j.1 = b then mapOf (x j.1 j.2) else 0, fun b j => ?_, fun b => ?_⟩ h).trans
    (c (g := fun j : Sigma γ => w j.1 j.2) fun _ => (m ..).1)
  · dsimp only; split; exacts [graph_mapOf (L := Ω) _ ▸ (m ..).2, Class.HasMap.zero]
  · simp [← e, Fintype.sum_sigma]

private theorem neg_one (o : 1 ∈ S) : -1 ∈ combs k S :=
  ⟨Unit, inferInstance, 1, -1, fun _ => ⟨o, by rw [← graph_mapOf]; exact Class.HasMap.one.neg⟩, by simp⟩

theorem graph (c : RowsBounded h S s) (o : 1 ∈ S) {x} (m : x ∈ combs k S) : h x.graph ≤ s := by
  convert c.combs (g := Sum.elim (fun _ : Unit => x) fun _ : Unit => -1) (by simp [m, neg_one o])
  ext; simp [Lin.Sub.mem_iff_rel, unit_fun_eq, add_neg_eq_zero]

theorem row (c : RowsBounded h S s) (o : 1 ∈ S) {g : β → Op Ω} (m : ∀ b, g b ∈ combs k S) : h (Lin.Map.cotuple fun b => mapOf (g b)).graph ≤ s := by
  convert c.combs (g := Sum.elim (fun b : β × Unit => g b.1) fun _ : Unit => -1) (by simp [m, neg_one o])
  ext; simp [Lin.Map.mem_graph, unit_fun_eq, add_neg_eq_zero, Fintype.sum_prod_type]

protected theorem mul [Complete Ω] {h : Height k ⊤} {p : ℝ} (r : k.Rich) (z : 0 ≤ p) (c : RowsBounded (tiltedCostHeight h p rfl) S s) (d : RowsBounded (tiltedCostHeight h p rfl) T t)
    (o : 1 ∈ S) (o' : 1 ∈ T) (a : ∀ x ∈ S, ∀ y ∈ T, x ⫫ y) : RowsBounded (tiltedCostHeight h p rfl) (S * T) (s + 2 * t) := fun β _ g mem => by
  obtain ⟨x, y, m, one, rfl⟩ : ∃ x y : Option β → Op Ω, (∀ b, x b ∈ S ∧ y b ∈ T) ∧ (x none = 1 ∧ y none = 1) ∧ (fun b => x (some b) * y (some b)) = g := by
    choose x p y q e using mem
    exact ⟨(·.elim 1 x), (·.elim 1 y), by rintro (_ | _) <;> simp [o, o', p, q], ⟨rfl, rfl⟩, funext e⟩
  obtain ⟨X, u⟩ := Lower.exists_spans r fun b => mapOf (x b)
  obtain ⟨Y, v⟩ := Lower.exists_spans r fun b => mapOf (y b)
  obtain ⟨σ, i, w⟩ := u.mul v
  replace u := u.cost_over_top_and_sys_eq_rels r (b := none) (by simp [one])
  replace v := v.cost_over_top_and_sys_eq_rels r (b := none) (by simp [one])
  have l := h.tilt_mul_le_two u.1 v.1 z
  simp only [← Lower.sys_tiltedCostHeight h z rfl, u.2, v.2, (w.cost_over_top_and_sys_eq_rels r (b := (none, none)) (by simp [one])).2] at l
  grw [← c fun b => (m b).1, ← d fun b => (m b).2, ← l]
  obtain ⟨π, p, q⟩ := Apart.exists_glue (x := x) (y := y) (g := 1) (h := σ) (pi_apart.2 fun b => .symm (pi_apart.2 fun c => (a _ (m b).1 _ (m c).2).symm))
    (pi_apart.2 fun b => .symm (pi_apart.2 fun c => Op.apart_iff.2 (by simpa using (i b c).symm)))
  refine le_of_eq_of_le ?_ (Cost.rels_sub _ fun b : β => (some b, some b))
  rw [← Cost.perm_eq _ π, map_rels]
  congr 2 with b : 1
  rw [map_mul, map_mul, show Op.mapHom _ (x b) = _ from congrFun p _, show Op.mapHom _ (y b) = _ from congrFun q _, one_smul]
  exact congrArg _ (Lin.Map.graph_injective (by rw [← Hom.map_graph]; simp))

end RowsBounded

theorem operatorSizeLe_insert_one_range (h : Cost k) (e : β → Op Ω) : RowsBounded h (insert 1 (.range e)) (∑ b, h (e b).graph) :=
  (RowsBounded.one.twist (g := fun _ : Option β => 1) (fun _ => rfl) (·.elim 1 e)).mono (by simp [Option.range_eq, Function.comp_def])
    (by simp [h.const (Op.graph_one (L := Ω) ▸ Class.relOfMat _)])

variable [Complete Ω] [Products Ω] [Volume.Exact k]

local notation "K" => Op k.lin

theorem exists_coeffs {g : β → Op Ω} {S : Finset (Op Ω)} {x} (m : x ∈ sp K S) (l : ↑S ⊆ Set.range g) :
    ∃ c : β → Op Ω, (∀ b, k (c b).graph) ∧ ∑ b, g b * c b = x :=
  let ⟨_, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (Submodule.span_mono l m); ⟨_, fun _ => (Volume.const_iff k).2 ⟨_, rfl⟩, e⟩

theorem mem_combs {S : Finset (Op Ω)} {x} (m : x ∈ sp K S) : x ∈ combs k S :=
  let ⟨c, p, e⟩ := exists_coeffs (g := fun s : S => s.1) m (by simp); ⟨_, _, _, c, fun s => ⟨s.2, p s⟩, e⟩

theorem operatorSizeLe_of_rep {X : Sys Ω} {S : Finset (Op Ω)} (r : Rep k X S) (o : 1 ∈ S) (h : Cost k) : RowsBounded h S (h.sys X) := by
  obtain ⟨z, p, p0, ⟨x, c, rfl, ker⟩, sep, e⟩ := r
  have con (c : K) : k (mapOf (Variety.emb K (Op Ω) c)).graph := by rw [graph_mapOf, Volume.const_iff]; simp
  have km (x : Op Ω) : (mapOf x).ker = x.ker := by ext; simp [unit_fun_eq]
  obtain ⟨a, ka, ea⟩ := exists_coeffs (g := fun s : S => s.1 * Variety.emb K _ p) (x := z) (e.le (Submodule.subset_span (by simp)))
    (by simp [Set.range, Set.subset_def])
  choose b eb using fun s : S => (Volume.mem_finsetSpan_singleton k).1 (e.ge (Submodule.subset_span (Finset.mul_mem_mul s.2 (Finset.mem_singleton_self _))))
  have s : Spans k (sys ⊤ (mapOf z).ker) fun s : S => mapOf s.1 := ⟨_, _, (mapOf <| a ·), _, con p,
    fun e => p0 (by simpa [km] using congrArg rk e), rfl, by simp [← ea], fun s =>
      ⟨by simpa using Op.apart_iff.1 (sep _ s.2 _ (Finset.mem_singleton_self _)), by simpa using ka s, con (b s), by simp only [← map_mul, eb]⟩⟩
  refine (operatorSizeLe_range h fun s : S => s.1).mono (by simp) ?_
  rw [← (s.cost_over_top_and_sys_eq_rels (Volume.Exact.rich k) (b := ⟨1, o⟩) (by simp)).2, h.sys_sys, h.sys_sys, km, ker, Volume.exc_range_ker_eq_norm_mul, top_inf_eq,
    ← Op.range_one, Volume.exc_range_ker_eq_norm_mul, mul_one]
  gcongr
  convert h.relPreimage_le (mapOf (Variety.emb K _ c)).graph ((Variety.emb K (Op Ω) c).range ⊓ x.ker) using 1
  · congr 1; ext; simp [exists_unit_fun]
  · rw [h.const (con c), zero_add]

end Grand.Place
