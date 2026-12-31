import Gln.GaussianModel.AllRanks.ShtukaField.Defs
import Gln.GaussianModel.AllRanks.AmbientModel.MixtureInvarianceVote

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {Z : L.Sub ι}

theorem Formula.exists_invariant {k Ω : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor Ω] [Complete Ω] {B Λ : Type} (e : Formula k B Λ ι) (j : SitedFieldEmbedding k Ω)
    (T : B → Λ → Ω.Sub Unit) : ∃ X, invariants j T X ∧ e.gap j T X ≤ 2 * e.apart e j T := by
  obtain ⟨S, c, o⟩ := exists_on e.rel
  obtain ⟨u, R, b, -⟩ := exists_isUniformDisjointLabel (IsRich.out (k := k)).packings c
  obtain ⟨g, v, d, a, placed⟩ := ((vote_eventually_mixture_eq_eval c o j u T).and ((e.eventually_gap j T (e.formulaMixtureVote u S j T)).and
    ((e.eventually_apart e j T).fresh_curry.and (eventually_placed c e.frame (e.kernels T))))).exists
  refine ⟨_, vote_invariants_mixture b o j T, ?_⟩
  rw [← d, v, dist_comm]
  refine ((b.image j).vote_dist_self_mixture_le _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  obtain ⟨U, k, l, x⟩ := Site.exists_large ((Site.eventually_subset c).and (eventually_on (e.eval j T g)))
  obtain ⟨g', a, ⟨π, f, s⟩, off, -⟩ := (a.and (((tendsto_fresh_mul 1 g⁻¹).eventually (placed.conj c)).and (eventually_placed k e.frame (e.kernels T)))).exists
  have y : On (S ∪ Uᶜ) (e.eval j T g') := Class.relImage _ (On.inl (j.on o)) (On.inr (Class.directSumSub_mem _ off))
  have : e.eval j T g' = perm π (e.eval j T g) := by simp [eval, spread, Layout.input, ← s, perm_mul, On.fixed (j.on o) f]
  rw [← a, distOver_eq c f ⟨U, On.inr x, this ▸ y⟩, ← this]; rfl

theorem Far.exists_stopped {I E : Type*} [MetricSpace E] [CompleteSpace E] {l : Filter I} (V : ℕ → I → E) {C : ℝ} (z : 0 ≤ C)
    (h : ∀ m, ∀ᶠ x in l, dist (V m x) (V (m + 1) x) ≤ C / 2 / 2 ^ m) :
    ∃ Y : I → E, (∀ x, Y x ∈ closure (.range (V · x))) ∧ ∀ m, ∀ᶠ x in l, dist (V m x) (Y x) ≤ C / 2 ^ m := by
  let U (x : I) (m : ℕ) : E := m.rec (V 0 x) fun m u => if dist u (V (m + 1) x) ≤ C / 2 / 2 ^ m then V (m + 1) x else u
  have s (x m) : U x (m + 1) = if dist (U x m) (V (m + 1) x) ≤ C / 2 / 2 ^ m then V (m + 1) x else U x m := rfl
  have d (x m) : dist (U x m) (U x (m + 1)) ≤ C / 2 / 2 ^ m := by rw [s]; split; exacts [‹_›, by rw [dist_self]; positivity]
  choose Y t using fun x => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (d x))
  refine ⟨Y, fun x => mem_closure_of_tendsto (t x) (.of_forall fun m => ?_), fun m => ?_⟩
  · induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m a => rw [s]; split; exacts [⟨_, rfl⟩, a]
  have : ∀ᶠ x in l, U x m = V m x := m.rec (.of_forall fun _ => rfl) fun m a => (a.and (h m)).mono fun x a => by simp only [s, a.1, a.2, ite_true]
  exact this.mono fun x e => e ▸ dist_le_of_le_geometric_two_of_tendsto (d x) (t x) m

theorem FarPoint.gap_frob_of_mem (x : FarPoint n) (h : intField L Z) (e : FarFormula L n ι) (ξ : ℝ) :
    e.gap (constants L).incl ((x.model (matrices L)).scale ξ) (frob L ξ Z) = e.gap (constants L).incl (x.model (matrices L)) Z := by
  have z := intField_le_closure L h
  obtain ⟨S, c, o, r⟩ := Site.exists_large ((eventually_on Z).and (eventually_on e.rel))
  obtain ⟨g, f⟩ := (eventually_isFresh (A := e.Frames) (c.union (countable_levels (matrices L)))).exists
  have a (ξ : ℝ) {X} (o : On S X) := Formula.gap_eq_of_placed (j := (constants L).incl) (T := (x.model (matrices L)).scale ξ) (f.placed _ fun _ => x.on_model ..) c o r
  have b (ξ : ℝ) : rk (frob L ξ Z ⊓ e.eval (constants L).incl ((x.model (matrices L)).scale ξ) g) =
      (rk Z + e.gap (constants L).incl (x.model (matrices L)) ⊥ - e.gap (constants L).incl ((x.model (matrices L)).scale ξ) (frob L ξ Z)) / 2 := by
    rw [rk_inf_eq_dist, ← (x.sameCounts_scale _ ξ).gap_emb (Class.bot _), PHom.map_bot, a ξ (Class.bot _), bot_dist, (frob L ξ).rk_eq z,
      a ξ (X := frob L ξ Z) ((frob L ξ).toPPoint.on z o)]
  have := ((precode_frob h).inf (.relImage (.const ((constants L).incl_mem e.rel)) (x.precode_input _ (fun _ => x.precode_model ..) g))).rk_eq
    (hasPositivePrimeWeight_splitPrimes _ (Set.finite_range _)) (Metric.uniformContinuous_iff.2 fun ε p => ?_) ξ 0
  · rw [← Formula.eval, ← Formula.eval, b, b, FarModel.scale_zero, (closedFlow L).zero z] at this; linarith
  obtain ⟨δ, d, small⟩ := Metric.eventually_nhds_iff.1 <| ContinuousAt.eventually_lt (x₀ := 0) (f := fun t => dist (frob L t Z) Z + 6 * (2 * |t|) * e.weight)
    (by have := (closedFlow L).continuous z; fun_prop) (continuousAt_const (y := ε)) (by simpa [(closedFlow L).zero z])
  have key {ξ η} (l : dist ξ η < δ) : e.gap (constants L).incl ((x.model (matrices L)).scale ξ) (frob L ξ Z) <
      e.gap (constants L).incl ((x.model (matrices L)).scale η) (frob L η Z) + ε := by
    have := small (y := ξ - η) (by simpa [Real.dist_eq] using l)
    rw [← (frob L η).dist_eq ((closedFlow L).mem _ z) z, ← (closedFlow L).add _ _ z, add_sub_cancel] at this
    linarith [e.gap_le_dist (constants L).incl ((x.model (matrices L)).scale ξ) (frob L ξ Z) (frob L η Z),
      le_of_abs_le (e.abs_gap_sub_le (constants L).incl (T := (x.model (matrices L)).scale ξ) (T' := (x.model (matrices L)).scale η) (by positivity)
        (fun _ => (x.akin_model_scale _ ξ η _).comp _) (frob L η Z))]
  refine ⟨δ, d, fun {ξ η} l => ?_⟩
  rw [← Formula.eval, ← Formula.eval, b, b]; have := key l; have := key ((dist_comm η ξ).trans_lt l)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

structure Sht.HasValues (X : (Sht (matrices L) n).Sub ι) (Y : FarPoint n → L.Sub ι) : Prop where
  mem (x) : intClosure L (Y x)
  gap_frob (x : FarPoint n) (e : FarFormula L n ι) (ξ : ℝ) :
    e.gap (constants L).incl ((x.model (matrices L)).scale ξ) (frob L ξ (Y x)) = e.gap (constants L).incl (x.model (matrices L)) (Y x)
  tendsto (e : FarFormula L n ι) : Tendsto (fun x => e.gap (constants L).incl (x.model (matrices L)) (Y x)) (generic (matrices L) n) (𝓝 (gap X e))

theorem GenericPoint.tendsto_gap (x : GenericPoint (matrices L) n) (e : FarFormula L n ι) (Y : ℕ → L.Sub ι) :
    Tendsto (fun i => e.gap (constants L).incl ((x.pt i).model (matrices L)) (Y i)) x.𝒰 (𝓝 (e.gap x.const x.model (ulim x.𝒰 Y))) := by
  rw [const, ← SitedFieldEmbedding.ulim_const_eq_udiag_comp]; exact e.tendsto_gap ..

namespace Sht

theorem tendsto_gap {X : (Sht (matrices L) n).Sub ι} {Y : FarPoint n → L.Sub ι} (h : ∀ x : GenericPoint _ n, x.emb X = ulim x.𝒰 (Y <| x.pt ·)) (e : FarFormula L n ι) :
    Tendsto (fun x => e.gap (constants L).incl (x.model (matrices L)) (Y x)) (generic (matrices L) n) (𝓝 (gap X e)) :=
  GenericPoint.tendsto_of_forall fun x => by rw [← x.isGeneric.gap_emb, h]; exact x.tendsto_gap ..

theorem exists_values (X : (Sht (matrices L) n).Sub ι) : ∃ Y, HasValues X Y ∧ ∀ x : FarPoint n, invariants (constants L).incl (x.model (matrices L)) (Y x) := by
  choose e small using fun m : ℕ => exists_gap_lt X (ε := 1 / 2 ^ m) (by positivity)
  choose V inv near using fun m (x : FarPoint n) => (e m).exists_invariant (constants L).incl (x.model (matrices L))
  have close (x : GenericPoint (matrices L) n) (m) : dist (x.emb X) (ulim x.𝒰 (V m <| x.pt ·)) < 5 / 2 ^ m := by
    have r (e : FarFormula L n ι) : Tendsto (fun i => e.rank (constants L).incl ((x.pt i).model (matrices L))) x.𝒰 (𝓝 (e.rank x.const x.model)) := by
      simp only [Formula.rank, x.isGeneric _]; exact (((tendsto_count _ _).sub (tendsto_count _ _)).add_const _).comp x.tendsto
    have : _ ≤ 2 * (e m).apart (e m) x.const x.model :=
      le_of_tendsto_of_tendsto' (x.tendsto_gap (e m) (V m <| x.pt ·)) ((((r _).add (r _)).sub ((r _).const_mul 2)).const_mul 2) fun _ => near ..
    rw [← mul_one_div]
    linarith [(e m).dist_le_gap x.const x.model (x.emb X) (ulim x.𝒰 (V m <| x.pt ·)), (e m).apart_le_gap (e m) x.const x.model (x.emb X),
      x.isGeneric.gap_emb X (e m), small m]
  obtain ⟨Y, mem, lim⟩ := exists_stopped (l := generic (matrices L) n) V (C := 15) (by simp) fun m => by_contra fun h => by
    obtain ⟨x, a⟩ := GenericPoint.exists_of_frequently (not_eventually.1 h)
    exact (ge_of_tendsto' (tendsto_dist_ultralimit x.𝒰 _ _) (le_of_not_ge <| a ·)).not_gt
      ((dist_triangle_left ..).trans_lt ((add_lt_add (close x m) (close x (m + 1))).trans_eq (by ring)))
  have i (x : FarPoint n) : invariants (constants L).incl (x.model (matrices L)) (Y x) :=
    (invariants _ _).closed.of_dist fun ε p => let ⟨m, d⟩ := Metric.mem_closure_range_iff.1 (mem x) ε p; ⟨_, inv m x, d⟩
  refine ⟨Y, ⟨fun x => FarPoint.intClosure_invariant (i x), fun x => FarPoint.gap_frob (i x), tendsto_gap fun x => dist_le_zero.1 ?_⟩, i⟩
  exact ge_of_tendsto' ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop (20 : ℝ)) fun m => (dist_triangle ..).trans
    ((add_le_add (close x m).le (le_of_tendsto (tendsto_dist_ultralimit x.𝒰 _ _) (x.tendsto.eventually (lim m)))).trans_eq (by ring))

namespace HasValues
variable {X : (Sht (matrices L) n).Sub ι} {Y : FarPoint n → L.Sub ι} (v : HasValues X Y)
include v

theorem emb_ultralimit {I : Type} [Countable I] {𝒰 : Ultrafilter I} {x : I → FarPoint n} (t : Tendsto x 𝒰 (generic (matrices L) n)) {ξ : I → ℝ}
    (h : IsGeneric (matrices L) ((udiag 𝒰 L).comp (constants L).incl) fun w l => ulim 𝒰 fun i => ((x i).model (matrices L)).scale (ξ i) w l) :
    h.emb X = ulim 𝒰 fun i => frob L (ξ i) (Y (x i)) := h.emb_eq_of_le fun e => by
  have := e.tendsto_gap 𝒰 (fun _ => (constants L).incl) (fun i => ((x i).model (matrices L)).scale (ξ i)) fun i => frob L (ξ i) (Y (x i))
  simp only [v.gap_frob, SitedFieldEmbedding.ulim_const_eq_udiag_comp] at this
  exact (tendsto_nhds_unique this ((v.tendsto e).comp t)).le

theorem emb_flow (x : GenericPoint (matrices L) n) (ξ : ℝ) : x.emb (flow _ n ξ X) = ulim x.𝒰 fun i => frob L ξ (Y (x.pt i)) :=
  (x.isGeneric.emb_flow X ξ).trans (v.emb_ultralimit x.tendsto (ξ := fun _ => ξ) (x.isGeneric.scale ξ))

theorem emb_eq (x : GenericPoint (matrices L) n) : x.emb X = ulim x.𝒰 fun i => Y (x.pt i) := by
  simpa only [flow_zero, (closedFlow L).zero (v.mem _)] using v.emb_flow x 0

theorem emb_act (x : GenericPoint (matrices L) n) {g} (m : g ∈ linearGL n) : x.emb (act _ g X) = ulim x.𝒰 fun i => Y ⟨g⁻¹ * (x.pt i).g, (x.pt i).α⟩ := by
  let y : GenericPoint (matrices L) n := ⟨x.𝒰, x.le_atTop, _, (tendsto_generic_mul _ (inv_mem m)).comp x.tendsto⟩
  refine (x.isGeneric.emb_act X m).trans (.trans (IsGeneric.emb_congr _ _ y.isGeneric (funext₂ fun w l => ?_)) (v.emb_eq y))
  exact congrArg (ulim x.𝒰) (funext fun i => congrFun₂ ((x.pt i).model_act _ g) w l)

end HasValues

end Sht
end Grand
