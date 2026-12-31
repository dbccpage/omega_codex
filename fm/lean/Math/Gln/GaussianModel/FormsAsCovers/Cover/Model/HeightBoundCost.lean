import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Factor
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.FarCycle.SmallSystemAbsorption

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology FormsAsCovers.Powers
open Grand.Volume (Exact Rep ofMap const_iff sp)
open Grand.Lower (Cost rels)
open Grand.Variety (emb)
open scoped Pointwise Grand.Volume
noncomputable section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {X Y : Sys Ω} {S N M : Finset (Op Ω)} {x z : Op Ω} {ε : ℝ}

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

def toMap : Op Ω ≃+* Ω.Map Unit Unit :=
  (RingEquiv.ofBijective ofMap ⟨fun f g e => Lin.Map.graph_injective (by simpa using congrArg Op.graph e), Volume.ofMap_surjective⟩).symm

omit [Complete Ω] [Products Ω] in
@[simp] theorem ofMap_toMap (x : Op Ω) : ofMap (toMap x) = x := toMap.symm_apply_apply x

omit [Complete Ω] [Products Ω] in
@[simp] theorem graph_toMap (x : Op Ω) : (toMap x).graph = x.graph := by rw [← Volume.graph_ofMap, ofMap_toMap]

theorem const_toMap (a : K) : k (toMap (ι a)).graph := by rw [graph_toMap]; exact (const_iff k).2 ⟨a, rfl⟩

open Classical in
theorem exists_sum {f : Op Ω → Op Ω} (m : x ∈ Submodule.span Kᵐᵒᵖ (f '' S)) : ∃ c : S → K, x = ∑ s : S, f s * ι (c s) := by
  rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at m
  obtain ⟨c, rfl⟩ := m
  exact ⟨(c · |>.unop), rfl⟩

theorem cost_sys_eq_of_realises (r : Volume.Realises k X z) (h : Cost k) : h.sys X = h.sys (sys ⊤ z.ker) := by
  have rank := r.rank.trans (Volume.realises_ker k z).rank.symm
  obtain ⟨x, c, rfl, e⟩ := r
  simp only [Sys.rank_sys] at rank
  have zero := h.const ((const_iff k).2 ⟨c, rfl⟩)
  rw [h.sys_sys, h.sys_sys, rank, e, top_inf_eq]
  congr 1
  refine le_antisymm (le_of_eq_of_le ?_ ((h.relImage_le (ι c).graph (x * ι c).ker).trans (by simp [zero])))
    (le_of_eq_of_le ?_ ((h.relPreimage_le (ι c).graph ((ι c).range ⊓ x.ker)).trans (by simp [zero])))
  all_goals congr 1; ext; simp [exists_unit_fun]
  grind

theorem cost_sys_eq_rels_of_rep (r : Rep k X S) (one : 1 ∈ S) (h : Cost k) : h.sys X = h (rels fun s : S => toMap s.1) := by
  obtain ⟨z, p, ne, r, sep, e⟩ := r
  obtain ⟨c, sum⟩ := exists_sum (k := k) (x := z) (S := S) (f := (· * ι p)) (by simpa [sp] using e.le (Submodule.subset_span (Finset.mem_singleton_self z)))
  choose c' eq using fun s : S => (Volume.mem_finsetSpan_singleton k).1 (e.ge (Submodule.subset_span (Finset.mul_mem_mul s.2 (Finset.mem_singleton_self _))))
  have ker (x : Op Ω) : (toMap x).ker = x.ker := by nth_rw 2 [← ofMap_toMap x]; ext; simp [unit_fun_eq, -ofMap_toMap]
  refine (cost_sys_eq_of_realises r h).trans ((Lower.Spans.cost_over_top_and_sys_eq_rels ⟨toMap z, toMap (ι p), (toMap <| ι <| c ·), (toMap <| ι <| c' ·), const_toMap p, ?_, by rw [ker], by simp [sum],
    fun s => ⟨by simpa [Op.apart_iff] using sep _ s.2 _ (Finset.mem_singleton_self _), const_toMap _, const_toMap _, by simp only [← map_mul, eq]⟩⟩
    (Exact.rich k) (b := ⟨1, one⟩) (by simp)).2 h)
  exact fun top => ne (by simpa [ker] using congrArg rk top)

omit [Products Ω] in
theorem excess_rels_le_rank_range {β : Type} [Fintype β] {g g' t : β → Ω.Map Unit Unit} {y} (e : ∀ b, g b = g' b + y * t b) : exc (rels g) (rels g') ≤ rk y.range := by
  let T : Ω.Map β Unit := y.comp (∑ b, (t b).comp (.ofMat (.pull fun _ => b)))
  have l : rels g ⊓ T.ker ≤ rels g' := fun v ⟨a, b⟩ => by
    replace a : v ∈ rels g := a
    replace b : v ∈ T.ker := b
    simp_all [T, Finset.sum_add_distrib]
  grw [← l]
  refine le_of_eq_of_le (b := exc (rels g) T.ker) (by simp [excess_eq_rank_sub_rank_inf₂]) ?_
  rw [← T.rk_image]
  exact rk_mono fun v m => let ⟨_, _, e⟩ := Lin.Map.mem_image.1 m; Lin.Map.mem_image.2 ⟨_, by simp, e⟩

theorem tilt_le_of_frac (f : Frac K ε N M) (x : Rep k X N) (y : Rep k Y M) (a : 1 ∈ N) (b : 1 ∈ M) (h : Height k ⊤) : h.tilt X 1 ≤ h.tilt Y 1 + 2 * ε := by
  obtain ⟨g, σ, q, -, small, unit, sep, mem⟩ := f
  simp only [← Lower.sys_tiltedCostHeight h zero_le_one rfl]
  rw [cost_sys_eq_rels_of_rep x a, cost_sys_eq_rels_of_rep (y.copy g) (Finset.mem_smul_finset.2 ⟨1, b, smul_one g⟩), ← Lower.rels_unit_mul (unit.map toMap).unit]
  choose w span t e using fun s : N => mem s s.2
  choose c sum using fun s => exists_sum (k := k) (x := w s) (S := g • M) (f := id) (by rw [Set.image_id]; exact span s)
  have le := Lower.Generates.cost_rels_le_of_generates (g := fun s : ↥(g • M) => toMap s.1) (g' := (toMap <| w ·)) ⟨_, fun s r => const_toMap (c s r), fun s => by simp [sum]⟩
    (Lower.tiltedCostHeight h 1 rfl)
  replace e (s : N) : toMap σ * toMap s.1 = toMap (w s) + toMap q * toMap (t s) := by
    rw [← map_mul, ← map_mul, ← map_add, ← e, add_sub_cancel, (sep _ s.2 _ (Finset.mem_singleton_self _)).commute.eq]
  have rank (q : Op Ω) : rk (toMap q).range = ‖q‖ := by rw [← Op.rk_range]; nth_rw 2 [← ofMap_toMap q]; congr 1; ext; simp [unit_fun_eq, exists_unit_fun, -ofMap_toMap]
  have u := excess_rels_le_rank_range e
  have v := excess_rels_le_rank_range (g := (toMap <| w ·)) (g' := fun s : N => toMap σ * toMap s.1) (y := toMap (-q)) (t := (toMap <| t ·)) (by simp [e])
  rw [rank] at u v
  rw [norm_neg] at v
  have := Lower.lip_tiltedCostHeight h zero_le_one rfl (rels fun s : N => toMap σ * toMap s.1) (rels (toMap <| w ·))
  rw [dist_eq_excess_add_excess] at this
  simp only [IsUnit.unit_spec]; linarith

theorem tilt_le_of_finite {H H' : Count.Sizes k} {d 𝒯} {δ : ℝ} (u : H'.UpLow d 𝒯) (h : ∀ X s, H'.Size X s → H.tilt X 1 < δ → H'.tilt X 1 ≤ ε) (o : X.Over k ⊤)
    (l : H.tilt X 1 < δ) : H'.tilt X 1 ≤ ε := by
  obtain ⟨⟨c, a⟩, x, b⟩ := Volume.exists_range k o.source, Volume.exists_ker X.kernel
  have r : Volume.Realises k X (x * ι c) := ⟨x, c, by rw [a, b, X.sys_source], rfl⟩
  have e (H : Count.Sizes k) : H.tilt X 1 = H.tilt (sys ⊤ (x * ι c).ker) 1 :=
    Finset.sum_congr rfl fun h _ => by simp only [← Lower.sys_tiltedCostHeight h zero_le_one rfl, cost_sys_eq_of_realises r]
  have pos := o.pos.trans_eq (r.rank.trans (Volume.realises_ker k _).rank.symm)
  generalize (x * ι c).ker = A at e pos
  rw [Sys.rank_sys] at pos
  have cont (H : Count.Sizes k) : Tendsto (fun A => H.tilt (sys ⊤ A) 1) (𝓝 A) (𝓝 (H.tilt X 1)) := e H ▸ tendsto_finsetSum _ fun h _ => by
    simp only [← Lower.sys_tiltedCostHeight h zero_le_one rfl, Cost.sys_sys, top_inf_eq]
    exact ((LipschitzWith.of_le_add fun A B : Ω.Sub Unit => by simpa only [one_mul] using Lower.lip_tiltedCostHeight h zero_le_one rfl A B).continuous.tendsto A).div
      (Continuous.tendsto (by fun_prop) A) pos.ne'
  by_contra! big
  obtain ⟨η, p, near⟩ := Metric.eventually_nhds_iff.1 (((cont H).eventually_lt_const l).and ((cont H').eventually_const_lt big))
  obtain ⟨A', s, close, -, size⟩ := u.dense (A := A) (by rintro rfl; simp at pos) p
  exact (near close).2.not_ge (h _ s size (near close).1)

end
end FormsAsCovers.Cover.Model
