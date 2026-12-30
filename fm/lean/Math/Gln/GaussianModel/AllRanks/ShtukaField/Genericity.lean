import Gln.GaussianModel.AllRanks.ShtukaField.GenericDirections
import Gln.GaussianModel.AllRanks.ShtukaField.FlowAtFarPoint
import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Main

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] {ε : ℝ}

namespace Far

theorem tendsto_leastCount (t : FarTest L n) : Tendsto (leastCount W t) (stableRecedingFilter n) (𝓝 (genericCount W t)) :=
  tendsto_nhds_limUnder (exists_tendsto_leastCount W t)

theorem eventually_le_count (t : FarTest L n) (p : 0 < ε) :
    ∀ᶠ g in recedingFilter n, ∀ α, FarPoint.IsLinear ⟨g, α⟩ → genericCount W t - ε ≤ FarPoint.count W ⟨g, α⟩ t :=
  (eventually_stableRecedingFilter.1 ((tendsto_leastCount W t).eventually_const_le (sub_lt_self _ p))).mono fun g h α l => (h l.1).trans (FarPoint.leastCount_le W ⟨g, α⟩ t l.2)

theorem tendsto_generic_iff {I : Type*} {l : Filter I} {x : I → FarPoint n} : Tendsto x l (generic W n) ↔ Tendsto (fun i => (x i).g) l (recedingFilter n) ∧
    (∀ᶠ i in l, (x i).IsLinear) ∧ (∀ K, IsCompact K → ∀ᶠ i in l, Set.InjOn (x i).site (address (x i).g ⁻¹' K)) ∧
    ∀ t, ∀ ε > 0, ∀ᶠ i in l, (x i).count W t ≤ leastCount W t (x i).g + ε := by
  simp only [generic, tendsto_inf, tendsto_iInf, tendsto_comap_iff, tendsto_principal, and_assoc]
  refine and_congr_right fun r => and_congr_right fun lin => and_congr_right' (forall_congr' fun t => ?_)
  have k := (tendsto_leastCount W t).comp (tendsto_stableRecedingFilter.2 ⟨r, lin.mono fun _ h => h.1⟩)
  refine ⟨fun h ε p => (h.eventually_lt (k.add_const ε) (lt_add_of_pos_right _ p)).mono fun _ => le_of_lt,
    fun h => k.congr_dist (Metric.tendsto_nhds.2 fun ε p => ((h _ (half_pos p)).and lin).mono fun i ⟨a, lin⟩ => ?_)⟩
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_abs, abs_lt]; constructor <;> linarith [(x i).leastCount_le W t lin.2]

theorem eventually_most {P : FarPoint n → Prop} (h : ∀ᶠ x in generic W n, P x) : ∀ᶠ g in stableRecedingFilter n, ∀ᶠ α in directions g, P ⟨g, α⟩ := by
  have : Tendsto id ((stableRecedingFilter n).bind fun g => (directions g).map (FarPoint.mk g)) (generic W n) := by
    simp only [tendsto_generic_iff, tendsto_iff_eventually (l₂ := recedingFilter n), eventually_bind, eventually_map, id]
    exact ⟨fun _ e => (e.filter_mono stableRecedingFilter_le).mono fun _ h => .of_forall fun _ => h, eventually_isStable.mono fun _ => directions_isLinear,
      fun K c => .of_forall fun g => directions_injOn g (finite_address g c), fun t ε p => .of_forall fun g => (directions_count_lt W t g p).mono fun _ => le_of_lt⟩
  exact eventually_bind.1 (this.eventually h)

theorem eventually_exists_int {P : FarPoint n → Prop} (h : ∀ᶠ x in generic W n, P x) : ∀ᶠ g in stableRecedingFilter n, ∃ α, P ⟨g, intDir α⟩ :=
  (eventually_most W h).mono fun _ => exists_int

instance : (generic W n).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h => let ⟨_, _, m⟩ := (eventually_exists_int W h).exists; ⟨_, m⟩

theorem tendsto_generic_mul {h : GL (Fin n) 𝔸} (m : h ∈ linearGL n) : Tendsto (fun x => ⟨h * x.g, x.α⟩) (generic W n) (generic W n) := by
  refine (tendsto_generic_iff W).2 ⟨(tendsto_mul_recedingFilter h).comp (tendsto_lattice W), (eventually_isLinear W).mono fun _ l => l.mul_left m,
    fun K c => ?_, fun t ε p => ?_⟩
  · exact (eventually_injOn W (c.image (f := (h⁻¹.1 *ᵥ ·)) (by fun_prop))).mono fun x i s a t b =>
      i ⟨address (h * x.g) s, a, by simp [address_mul]⟩ ⟨address (h * x.g) t, b, by simp [address_mul]⟩
  · simpa only [leastCount_act W t (inv_mem m), count_act, inv_inv, id] using ((tendsto_generic_iff W).1 tendsto_id).2.2.2 (t.act h⁻¹) ε p

theorem tendsto_generic_near {I : Type*} {l : Filter I} {h : I → GL (Fin n) 𝔸} {x : I → FarPoint n} (one : Tendsto h l (𝓝 1)) (gen : Tendsto x l (generic W n))
    (lin : ∀ᶠ i in l, FarPoint.IsLinear ⟨h i * (x i).g, (x i).α⟩) : Tendsto (fun i => ⟨h i * (x i).g, (x i).α⟩) l (generic W n) := by
  obtain ⟨C, k, m⟩ := exists_compact_mem_nhds (1 : GL (Fin n) 𝔸)
  replace m := one.eventually_mem m
  have r := (tendsto_lattice W).comp gen
  simp only [generic, tendsto_inf, tendsto_iInf, tendsto_comap_iff, tendsto_principal]
  refine ⟨⟨⟨tendsto_iff_eventually.2 fun _ e => ?_, lin⟩, fun K c => ?_⟩, fun t => ((tendsto_count W t).comp gen).congr_dist (Metric.tendsto_nhds.2 fun ε p => ?_)⟩
  · exact (m.and (r.eventually (e.recedingFilter_compact k))).mono fun _ h => h.2 _ h.1
  · exact (m.and (gen.eventually (eventually_injOn W ((k.prod c).image (f := fun q => q.1⁻¹.1 *ᵥ q.2) (by fun_prop))))).mono fun i o s a t b =>
      o.2 ⟨(h i, address (h i * (x i).g) s), ⟨o.1, a⟩, by simp [address_mul]⟩ ⟨(h i, address (h i * (x i).g) t), ⟨o.1, b⟩, by simp [address_mul]⟩
  · exact ((one.prodMk r).eventually (eventually_count_near W t p)).mono fun i h => by simpa [Real.dist_eq, abs_sub_comm] using h (x i).α

theorem tendsto_generic_rat {I : Type*} {l : Filter I} {x : I → FarPoint n} (γ : I → GL (Fin n) ℚ) (gen : Tendsto x l (generic W n)) :
    Tendsto (fun i => ⟨(x i).g * ratGL (γ i), (x i).α ᵥ* (γ i).1.map (↑)⟩) l (generic W n) := by
  obtain ⟨r, lin, inj, least⟩ := (tendsto_generic_iff W).1 gen
  refine (tendsto_generic_iff W).2 ⟨tendsto_iff_eventually.2 fun _ e => (r.eventually e.recedingFilter_rat).mono fun _ h => h _, lin.mono fun _ h => h.mul_rat _,
    fun K c => (inj K c).mono fun i h s a t b e => ?_, fun t ε p => ((least t ε p).and lin).mono fun i h => ?_⟩
  · simp only [FarPoint.site_mul_rat, Set.mem_preimage, address_mul_rat] at a b e
    exact mulVec_injective_of_isUnit (γ i).isUnit (h a b e)
  · rw [FarPoint.count_mul_rat, h.2.1.leastCount_mul_rat]; exact h.1

theorem genericCount_scale (t : FarTest L n) (ξ : ℝ) : genericCount W (t.scale ξ) = genericCount W t := by
  refine tendsto_nhds_unique ((tendsto_count W (t.scale ξ)).congr fun x => ?_) (tendsto_count W t)
  rw [FarPoint.count, t.value_scale, x.sameCounts_scale W ξ t, FarPoint.count]

theorem genericCount_act (t : FarTest L n) {h : GL (Fin n) 𝔸} (m : h ∈ linearGL n) : genericCount W (t.act h) = genericCount W t := by
  refine tendsto_nhds_unique ((tendsto_count W (t.act h)).congr fun x => ?_) ((tendsto_count W t).comp (tendsto_generic_mul W (inv_mem m)))
  rw [FarPoint.count, t.value_act, x.model_act, Function.comp_apply, FarPoint.count]

end Far
end Grand
