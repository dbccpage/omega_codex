import Gln.GaussianModel.Cohomology.Complexes.Limit.Defs

noncomputable section
namespace GaussianCohomology.ClassSpace
open Filter Topology Function RamanujanBound Variety

variable {k ι L L' Λ : Type} [Field k] {R R' : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
  [∀ i, Ring (R' i)] [∀ i, Algebra k (R' i)] [∀ i, Norm (R' i)] [∀ i, Neumann (R' i)]
  [Ring L] [Algebra k L] [Norm L] [Neumann L] [Ring L'] [Algebra k L'] [Norm L'] [Neumann L']
  [Ring Λ] [Algebra k Λ] [Norm Λ] [Neumann Λ] {U : Ultrafilter ι} {π : (∀ i, R i) →ₐ[k] L} {π' : (∀ i, R' i) →ₐ[k] L'}
  {X Y : Variety k} [X.Projective] [Y.Projective] {x x' : ∀ i, ClassSpace X (R i)} {y y' : ClassSpace X L} {M : X.Rep (∀ i, R i)}

namespace Lim

theorem of_mem {p} (h : p ∈ limits π X) : Lim U π p.1 p.2 := fun _ e => ⟨p, h, by simp [e.le]⟩

theorem of_sheaf (s : M.IsSheaf) (a : ∀ i, (M.map (Pi.evalAlgHom k R i)).cl = x i) (b : (M.map π).cl = y) : Lim U π x y :=
  of_mem (p := (x, y)) (Submodule.subset_span ⟨M, s, Prod.ext (funext a) b⟩)

theorem closed (C : ℝ) (h : ∀ ε > (0 : ℝ), ∃ x' y', Lim U π x' y' ∧ ‖y - y'‖ ≤ C * ε ∧ ∀ᶠ i in U, ‖x i - x' i‖ ≤ C * ε) : Lim U π x y := fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (C + 1)
  obtain ⟨x', y', h, a, b⟩ := h δ d
  obtain ⟨p, m, a', b'⟩ := h δ d
  refine ⟨p, m, by linarith [norm_sub_le_norm_sub_add_norm_sub y y' p.2], ?_⟩
  filter_upwards [b, b'] with i b b' using by linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (x' i) (p.1 i)]

protected theorem zero : Lim U π (fun i => (0 : ClassSpace X (R i))) 0 := of_mem (zero_mem _)

protected theorem add (h : Lim U π x y) (h' : Lim U π x' y') : Lim U π (fun i => x i + x' i) (y + y') := closed 2 fun ε e => by
  obtain ⟨p, m, a, b⟩ := h ε e
  obtain ⟨q, n, c, d⟩ := h' ε e
  refine ⟨fun i => p.1 i + q.1 i, p.2 + q.2, of_mem (add_mem m n), ?_⟩
  simp only [add_sub_add_comm, two_mul]
  exact ⟨norm_add_le_of_le a c, (b.and d).mono fun _ h => norm_add_le_of_le h.1 h.2⟩

protected theorem smul (h : Lim U π x y) (c : ℝ) : Lim U π (fun i => c • x i) (c • y) := closed ‖c‖ fun ε e => by
  obtain ⟨p, m, a, b⟩ := h ε e
  refine ⟨fun i => c • p.1 i, c • p.2, of_mem (Submodule.smul_mem _ c m), ?_⟩
  simp only [← smul_sub, norm_smul]
  exact ⟨by gcongr, b.mono fun _ _ => by gcongr⟩

protected theorem neg (h : Lim U π x y) : Lim U π (fun i => -x i) (-y) := by simpa using h.smul (-1)

protected theorem sub (h : Lim U π x y) (h' : Lim U π x' y') : Lim U π (fun i => x i - x' i) (y - y') := by simpa only [sub_eq_add_neg] using h.add h'.neg

variable (U π X) in
def graph : Submodule ℝ ((∀ i, ClassSpace X (R i)) × ClassSpace X L) := ⟨⟨⟨{p | Lim U π p.1 p.2}, Lim.add⟩, Lim.zero⟩, fun c _ h => Lim.smul h c⟩

theorem mem_graph {p} : p ∈ graph U π X ↔ Lim U π p.1 p.2 := .rfl

protected theorem sum {α : Type*} {s : Finset α} {x : α → ∀ i, ClassSpace X (R i)} {y : α → ClassSpace X L} (h : ∀ a ∈ s, Lim U π (x a) (y a)) :
    Lim U π (fun i => ∑ a ∈ s, x a i) (∑ a ∈ s, y a) := by
  simpa only [Prod.fst_sum, Prod.snd_sum, Finset.sum_fn] using mem_graph.1 ((graph U π X).sum_mem (f := fun a => (x a, y a)) h)

theorem of_tendsto (h : Lim U π x y) (t : Tendsto (fun i => ‖x i - x' i‖) U (𝓝 0)) : Lim U π x' y :=
  closed 1 fun ε e => ⟨x, y, h, by simp [e.le], by simpa only [norm_sub_rev, one_mul] using t.eventually (ge_mem_nhds e)⟩

theorem apply (h : Lim U π x y) (T : ∀ i, ClassSpace X (R i) →L[ℝ] ClassSpace Y (R' i)) (T' : ClassSpace X L →L[ℝ] ClassSpace Y L') {C : ℝ} (b : ∀ᶠ i in U, ∀ x, ‖T i x‖ ≤ C * ‖x‖)
    (s : ∀ M : X.Rep (∀ i, R i), M.IsSheaf → Lim U π' (fun i => T i (M.map (Pi.evalAlgHom k R i)).cl) (T' (M.map π).cl)) :
    Lim U π' (fun i => T i (x i)) (T' y) := closed (max C ‖T'‖) fun ε e => by
  obtain ⟨p, m, a, c⟩ := h ε e
  refine ⟨fun i => T i (p.1 i), T' p.2, ?_, ?_, (b.and c).mono fun i h => ?_⟩
  · clear a c
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨M, m, rfl⟩ := m; exact s M m
    | zero => simpa using Lim.zero
    | add _ _ _ _ a b => simpa using a.add b
    | smul c _ _ a => simpa using a.smul c
  · grw [← map_sub, T'.le_opNorm]; gcongr; simp
  · grw [← map_sub, h.1]; gcongr; exacts [le_max_left .., h.2]

theorem tendsto (h : Lim U π x y) (T : ∀ i, ClassSpace X (R i) →L[ℝ] ℝ) (T' : ClassSpace X L →L[ℝ] ℝ) (b : ∀ i x, ‖T i x‖ ≤ ‖x‖)
    (s : ∀ M : X.Rep (∀ i, R i), M.IsSheaf → Tendsto (fun i => T i (M.map (Pi.evalAlgHom k R i)).cl) U (𝓝 (T' (M.map π).cl))) :
    Tendsto (fun i => T i (x i)) U (𝓝 (T' y)) := Metric.tendsto_nhds.2 fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (‖T'‖ + 2)
  obtain ⟨p, m, a, c⟩ := h δ d
  have t : Tendsto (fun i => T i (p.1 i)) U (𝓝 (T' p.2)) := by
    clear a c
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨M, m, rfl⟩ := m; exact s M m
    | zero => simp
    | add _ _ _ _ a b => simpa using a.add b
    | smul c _ _ a => simpa using a.const_mul c
  filter_upwards [c, Metric.tendsto_nhds.1 t δ d] with i c t
  have u : dist (T i (x i)) (T i (p.1 i)) ≤ δ := by rw [dist_eq_norm, ← map_sub]; exact (b ..).trans c
  have v : dist (T' p.2) (T' y) ≤ ‖T'‖ * δ := by rw [dist_eq_norm', ← map_sub]; exact T'.le_opNorm_of_le a
  linarith [dist_triangle4 (T i (x i)) (T i (p.1 i)) (T' p.2) (T' y)]

variable (U π) in
theorem tendsto_dimH [IsUltra U π] (s : M.IsSheaf) (j g) : Tendsto (fun i => (M.map (Pi.evalAlgHom k R i)).dimH j g) U (𝓝 ((M.map π).dimH j g)) :=
  Cut.Limit.tendsto_realModuleDim U π (s.space j g) (fun i => (((M.isMap (Pi.evalAlgHom k R i)).H j).induced g).induces) (((M.isMap π).H j).induced g).induces

protected theorem chi [IsUltra U π] (h : Lim U π x y) : Tendsto (fun i => chi (x i)) U (𝓝 (chi y)) := h.tendsto (fun _ => chi) chi (fun _ => abs_chi_le) fun M s => by
  simp only [fun i => chi_cl (s.map (Pi.evalAlgHom k R i)), chi_cl (s.map π)]
  exact tendsto_finsetSum _ fun _ _ => (tendsto_dimH U π s ..).const_mul _

variable (U π) in
theorem tendsto_size [IsUltra U π] (s : M.IsSheaf) : Tendsto (fun i => (M.map (Pi.evalAlgHom k R i)).size) U (𝓝 (M.map π).size) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => tendsto_dimH U π s ..

theorem bounded (h : Lim U π x y) : ∃ c, ∀ᶠ i in U, ‖x i‖ ≤ c := by
  obtain ⟨p, m, -, b⟩ := h 1 one_pos
  suffices ∃ c, ∀ᶠ i in U, ‖p.1 i‖ ≤ c from this.elim fun c a => ⟨c + 1, (a.and b).mono fun i h => by linarith [norm_sub_norm_le (x i) (p.1 i), h.1, h.2]⟩
  clear b
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨M, s, rfl⟩ := m
    have ⟨_, g, a, r⟩ := s
    obtain ⟨C, _, b⟩ := exists_norm_cl_le a g
    obtain ⟨c, l⟩ := ((tendsto_size U (Neumann.Ultra.alg U k) s).const_mul C).isBoundedUnder_le
    exact ⟨c, (eventually_map.1 l).mono fun i => (b _ _ (r.map _)).trans⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => exact ⟨_, (a.choose_spec.and b.choose_spec).mono fun _ h => norm_add_le_of_le h.1 h.2⟩
  | smul c _ _ a => exact ⟨_, a.choose_spec.mono fun _ h => (norm_smul_le c _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg c))⟩

theorem const (φ : ∀ i, Λ →ₐ[k] R i) (ψ : Λ →ₐ[k] L) (e : ∀ r, π (φ · r) = ψ r) (z : ClassSpace X Λ) : Lim U π (fun i => map (φ i) z) (map ψ z) := closed 1 fun ε p => by
  let T : ClassSpace X Λ →ₗ[ℝ] _ := .prod (.pi fun i => (map (X := X) (φ i)).toLinearMap) (map (X := X) ψ).toLinearMap
  suffices z ∈ ((graph U π X).comap T).topologicalClosure by
    obtain ⟨w, h, l⟩ := Metric.mem_closure_iff.1 this ε p
    rw [dist_eq_norm] at l
    exact ⟨fun i => map (φ i) w, map ψ w, h, by grw [← map_sub, norm_map_le, l, one_mul], .of_forall fun i => by grw [← map_sub, norm_map_le, l, one_mul]⟩
  refine mem_of_twist isClosed_closure X.ample_pol 0 (fun E s => .of_forall fun n => subset_closure (Submodule.mem_comap.2 (mem_graph.2 ?_))) z
  replace s := s.isSheaf.twist (n • X.pol)
  obtain rfl : π.comp (AlgHom.pi φ) = ψ := AlgHom.ext e
  exact of_sheaf (s.map (AlgHom.pi φ)) (fun i => (Rep.like_map_map ..).cl.trans (map_cl (φ i) s).symm) ((Rep.like_map_map ..).cl.trans (map_cl _ s).symm)

protected theorem ord {V : X.Mod} (c : X.Coherent V) : Lim U π (fun i => ord (R i) V) (ord L V) :=
  of_sheaf (Rep.isSheaf_times (R := ∀ i, R i) (∀ i, R i) c) (fun _ => (Rep.like_map_times _ V (.self _)).cl) (Rep.like_map_times _ V (.self _)).cl

protected theorem one : Lim U π (fun i => (1 : ClassSpace X (R i))) 1 := .ord .of_finite

protected theorem twist (h : Lim U π x y) (g : X.G) : Lim U π (fun i => twist g (x i)) (twist g y) :=
  have ⟨_, _, b⟩ := exists_norm_twist_le g
  h.apply (fun _ => twist g) (twist g) (.of_forall fun _ => b _) fun M s =>
    of_sheaf (s.twist g) (fun _ => ((M.isMap _).twist g).like.cl.trans (twist_cl ..).symm) (((M.isMap _).twist g).like.cl.trans (twist_cl ..).symm)

protected theorem map (h : Lim U π x y) (φ : ∀ i, R i →ₐ[k] R' i) (ψ : L →ₐ[k] L') (e : ∀ r, π' (fun i => φ i (r i)) = ψ (π r)) :
    Lim U π' (fun i => map (φ i) (x i)) (map ψ y) := h.apply (fun i => map (φ i)) (map ψ) (C := 1) (by simp [norm_map_le]) fun M s => by
  refine of_sheaf (s.map (AlgHom.pi fun i => (φ i).comp (Pi.evalAlgHom k R i))) (fun i => ?_) ?_ <;>
    rw [map_cl _ (s.map _), (Rep.like_map_map ..).cl, (Rep.like_map_map ..).cl]
  exacts [rfl, congr((M.map $(AlgHom.ext e)).cl)]

end Lim
end GaussianCohomology.ClassSpace
