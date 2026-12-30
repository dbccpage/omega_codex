import Gln.GaussianModel.AllRanks.MirrorAutomorphism.SiteResidues
import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.Count
import Gln.GaussianModel.AllRanks.ShtukaField.FarValues

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far
open GaussianFoundations.Integers (constants)

variable {ι : Type} [Finite ι]

theorem Formula.gap_point_le {k Ω Ω' : Lin} [Sited k] [Tensor Ω] [Tensor Ω'] {B Λ : Type} {j : SitedFieldEmbedding k Ω} {j' : SitedFieldEmbedding k Ω'} {y : Point Ω Ω'} (o : y.Over j j')
    (e : Formula k B Λ ι) (T X) : e.gap j' (fun b l => y (T b l)) (y X) ≤ e.gap j T X +
      ((e.domain.value j' (fun b l => y (T b l)) - e.domain.value j T) + (e.kernel.value j' (fun b l => y (T b l)) - e.kernel.value j T)) := by
  have i (g) : y (e.input T g) = e.input (fun b l => y (T b l)) g := by simp [spread]
  have loss (C) : ∀ᶠ g in fresh e.Frames, y.loss (e.input T g) (j C) =
      (RankTest.value ⟨e.toLayout, C⟩ j' fun b l => y (T b l)) - RankTest.value ⟨e.toLayout, C⟩ j T := by
    filter_upwards [RankTest.eventually_value ⟨e.toLayout, C⟩ j T, RankTest.eventually_value ⟨e.toLayout, C⟩ j' fun b l => y (T b l)] with g a b
    rw [Spec.loss, i, o.eq, ← a, ← b]
  obtain ⟨g, a, b, c, d⟩ := ((e.eventually_gap j T X).and ((e.eventually_gap j' (fun b l => y (T b l)) (y X)).and
    ((loss (e.rel.map .fst)).and (loss (e.rel.comap .inl))))).exists
  have z {κ : Type} [Finite κ] (f : Mat _ κ) : y.mapLoss f (j e.rel) = 0 := by rw [Spec.mapLoss, o.eq, ← Hom.map_map, ← Hom.map_map, Emb.rk_eq, Emb.rk_eq, sub_self]
  rw [← a, ← b, ← c, ← d]
  exact (dist_triangle ..).trans (add_le_add (y.dist_le ..) (by
    simpa only [z, Spec.relLoss, i, o.eq, add_zero, Hom.map_map, Hom.map_comap, eval] using y.relLoss_le (j e.rel) (e.input T g)))

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {p : Nat.Primes} {X : (Sht (matrices L) n).Sub ι} {Y : FarPoint n → L.Sub ι} {Z : L.Sub ι}

namespace Residue
variable (𝕜 : Residue (matrices L) p) (x : FarPoint n) (s : ℝ)

def pointModel : FarModel 𝕜.k n := fun w l => 𝕜.lim fun k => (x.model (matrices L)).scale ((p : ℕ) ^ k * s).log w l

def codeValue (Z : L.Sub ι) : 𝕜.k.Sub ι := 𝕜.lim fun k => frob L ((p : ℕ) ^ k * s).log Z

theorem has_of_hasResidue {N : ℕ} {q : ℚ} {j : ZMod p} (unit : (N : ZMod p) ≠ 0) (h : Mirror.HasResidue N q j) : 𝕜.Has q j := by
  obtain ⟨a, e, r⟩ := h
  have small (a : ℤ) : ‖𝕜.num a‖ < 1 ↔ (a : ZMod p) = 0 := by rw [𝕜.norm_intCast, Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have : ((N * j.val - a : ℤ) : Motives.Qbar) = N * (j.val - q) := by push_cast; rw [mul_sub, ← Rat.cast_intCast a, ← e]; simp
  have k := (small (N * j.val - a)).2 (by simp [r])
  rwa [this, map_mul, norm_mul, (𝕜.norm_natCast_le N).antisymm (by simpa [unit] using small N), one_mul] at k

theorem count_le_pointModel (t : FarTest L n) : x.count (matrices L) t ≤ t.value 𝕜.neutral (𝕜.pointModel x s) :=
  𝕜.le_value t _ fun _ => (x.sameCounts_scale _ _ t).ge

theorem gap_codeValue_le (v : Sht.HasValues X Y) (e : FarFormula L n ι) : e.gap 𝕜.neutral (𝕜.pointModel x s) (𝕜.codeValue s (Y x)) ≤
    e.gap (constants L).incl (x.model (matrices L)) (Y x) + ((e.domain.value 𝕜.neutral (𝕜.pointModel x s) - x.count (matrices L) e.domain) +
      (e.kernel.value 𝕜.neutral (𝕜.pointModel x s) - x.count (matrices L) e.kernel)) := by
  let T (k : ℕ) := (x.model (matrices L)).scale ((p : ℕ) ^ k * s).log
  have a (t : FarTest L n) := t.tendsto_value (hyperfilter ℕ) (fun _ => (constants L).incl) T
  have b := e.tendsto_gap (hyperfilter ℕ) (fun _ => (constants L).incl) T fun k => frob L ((p : ℕ) ^ k * s).log (Y x)
  simp only [T, v.gap_frob, x.sameCounts_scale _ _ _, tendsto_const_nhds_iff, SitedFieldEmbedding.ulim_const_eq_udiag_comp] at a b
  rw [FarPoint.count, FarPoint.count, a, a, b]; exact e.gap_point_le (j := (udiag _ L).comp (constants L).incl) (j' := 𝕜.neutral) (y := 𝕜.point) ⟨fun _ => 𝕜.point_udiag _⟩ ..

end Residue

namespace Mirror
variable (m : Mirror (matrices L) n)

def farPoint (i : m.I) : FarPoint n := (m.lifts i).1.choose

theorem lifts_farPoint (i) : (m.𝕜 i).Lifts (m.c i).g (m.c i).α (m.farPoint i) := (m.lifts i).1.choose_spec

@[simp] theorem density_farPoint (i) : density (m.farPoint i).g = density (m.c i).g := (m.lifts_farPoint i).agree.density_eq.symm

theorem eventually_has {K} (k : IsCompact K) :
    ∀ᶠ i in m.𝒰, ∀ t, address (m.farPoint i).g t ∈ K → (m.𝕜 i).Has ((m.farPoint i).site t) (res (m.p i) (m.c i).α t) :=
  (m.tendsto_cofinite.eventually (eventually_isLow_of_compact k)).mono fun i h t a => has_site (m.lifts_farPoint i).has (h _ t (m.lifts_farPoint i).agree.2 a)

theorem eventually_akin_lift (P : Layout Pos (Cond n)) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ i in m.𝒰, ∀ a,
    Akin ε (fun s => (m.𝕜 i).farModel (m.c i).g (m.c i).α (m.scale i) (P.kind a) (P.label s))
      fun s => (m.𝕜 i).pointModel (m.farPoint i) (m.scale i) (P.kind a) (P.label s) := eventually_all.2 fun a => by
  filter_upwards [m.eventually_has (isCompact_iUnion fun s => (P.label s).1.hasCompactSupport), (m.tendsto_cofinite.prodMk m.tendsto_g).eventually
    (eventually_all.2 fun s => eventually_dist_farModel (matrices L) (P.kind a) (P.label s) pos)] with i has near
  refine ((Akin.of_dist fun s => near s _ (m.lifts_farPoint i).agree (m.𝕜 i) (m.c i).α (m.scale i)).trans ?_).mono (add_zero ε).le
  have z := mul_pos (m.scale_pos i) (mul_pos (P.kind a).2 (density_pos (m.farPoint i).g))
  have e (k : ℕ) : ((m.farPoint i).model (matrices L)).scale ((m.p i : ℕ) ^ k * m.scale i).log (P.kind a) =
      (m.farPoint i).frame ((levels (matrices L)).frame ((m.p i : ℕ) ^ k * (m.scale i * (P.kind a * density (m.farPoint i).g)))).toActs (P.kind a) := by
    rw [FarPoint.model_scale, Real.exp_log (mul_pos (pow_pos (Nat.cast_pos.2 (m.p i).2.pos) _) (m.scale_pos i)), mul_assoc]
  simp only [Residue.pointModel, e, FarPoint.frame, Residue.farModel]
  exact ((m.𝕜 i).alike_lim _ _ z (by rw [mul_left_comm, Ordinary.Levels.scale_width _ z]) _ _ _ fun s t k =>
    ⟨(m.𝕜 i).norm_natCast_le _, has t (Set.mem_iUnion_of_mem s (subset_tsupport _ (mem_vectors.1 k)))⟩).akin

theorem tendsto_zero_of_le {I : Type} {l : Filter I} {f : I → ℝ} {b : ℝ → ℝ} (h : ∀ ε, 0 < ε → ∀ᶠ i in l, |f i| ≤ b ε) (c : Continuous b) (z : b 0 = 0) :
    Tendsto f l (𝓝 0) := Metric.tendsto_nhds.2 fun _ p =>
  let ⟨δ, d, lt⟩ := ((c.tendsto' 0 0 z).eventually_lt_const p).exists_gt
  (h δ d).mono fun _ h => by simpa using h.trans_lt lt

theorem tendsto_pointModel (t : FarTest L n) :
    Tendsto (fun i => t.value (m.𝕜 i).neutral ((m.𝕜 i).pointModel (m.farPoint i) (m.scale i))) m.𝒰 (𝓝 (genericCount (matrices L) t)) := by
  simpa using (m.first t).sub (tendsto_zero_of_le (b := (· * t.weight))
    (fun _ p => (m.eventually_akin_lift t.toLayout p).mono fun i => t.abs_value_sub_le (m.𝕜 i).neutral) (by fun_prop) (by simp))

theorem tendsto_farPoint : Tendsto m.farPoint m.𝒰 (generic (matrices L) n) := by
  have far : Tendsto (fun i => (m.farPoint i).g) m.𝒰 (recedingFilter n) := fun _ s =>
    (m.tendsto_g.eventually (eventually_of_agree s)).mono fun i h => h _ _ (m.lifts_farPoint i).agree
  refine (tendsto_generic_iff _).2 ⟨far, .of_forall fun i => (m.lifts_farPoint i).linear, fun K c => ?_, fun t ε p => ?_⟩
  · obtain ⟨K', c', sub⟩ := exists_address_agree c
    obtain ⟨B, h⟩ := (Crossing.eventually_injOn c').exists
    filter_upwards [m.apart B, m.eventually_has c] with i a has s x t y e
    exact h _ _ a.1 (sub (m.lifts_farPoint i).agree x) (sub (m.lifts_farPoint i).agree y) (has_unique (e ▸ has s x) (has t y))
  · exact ((m.tendsto_pointModel t).eventually_lt (((tendsto_leastCount _ t).comp (tendsto_stableRecedingFilter.2
      ⟨far, .of_forall fun i => (m.lifts_farPoint i).linear.stable⟩)).add_const ε) (lt_add_of_pos_right _ p)).mono
        fun i l => ((m.𝕜 i).count_le_pointModel ..).trans l.le

theorem emb_values (v : Sht.HasValues X Y) {S : Set Site} (c : S.Countable) (o : ∀ x, On S (Y x)) :
    m.isGeneric.emb X = ulim m.𝒰 fun i => (m.𝕜 i).codeValue (m.scale i) (Y (m.farPoint i)) := m.isGeneric.emb_eq_of_le fun e => by
  obtain ⟨T, k, l, r⟩ := Site.exists_large ((Site.eventually_subset c).and (eventually_on e.rel))
  replace o (i) : On T ((m.𝕜 i).codeValue (m.scale i) (Y (m.farPoint i))) :=
    ((m.𝕜 i).point.toPPoint ⊤).on trivial (on_ultralimit <| .of_forall fun _ => (frob L _).toPPoint.on (v.mem _) (On.mono (o _) l))
  have := HasLim.of_on k o
  obtain ⟨g, f⟩ := (eventually_isFresh (A := e.Frames) (k.union (Residue.exists_frames (matrices L)).choose_spec.1)).exists
  have t : Tendsto (fun i => e.gap (m.𝕜 i).neutral ((m.𝕜 i).farModel (m.c i).g (m.c i).α (m.scale i)) ((m.𝕜 i).codeValue (m.scale i) (Y (m.farPoint i)))) m.𝒰
      (𝓝 (e.gap m.const m.model (ulim m.𝒰 fun i => (m.𝕜 i).codeValue (m.scale i) (Y (m.farPoint i))))) := by
    rw [Formula.gap_eq_of_placed (T := m.model) (f.placed _ fun _ => on_ultralimit <| .of_forall fun _ => Residue.on_farModel ..) k (on_ultralimit (.of_forall o)) r]
    refine .congr (fun i => (Formula.gap_eq_of_placed (f.placed _ fun _ => Residue.on_farModel ..) k (o i) r).symm) ?_
    have : HasLim fun i => e.eval (m.𝕜 i).neutral ((m.𝕜 i).farModel (m.c i).g (m.c i).α (m.scale i)) g := by
      simp only [Formula.eval, spread, directSumSub₂, Lin.Sub.relImage]; infer_instance
    simpa [Formula.eval, spread, directSumSub₂, Layout.input, Lin.Sub.relImage, Layout.kernels, Crossings.model] using tendsto_dist_ultralimit m.𝒰
      (fun i => (m.𝕜 i).codeValue (m.scale i) (Y (m.farPoint i))) fun i => e.eval (m.𝕜 i).neutral ((m.𝕜 i).farModel (m.c i).g (m.c i).α (m.scale i)) g
  have loss (t) := (m.tendsto_pointModel t).sub ((tendsto_count _ t).comp m.tendsto_farPoint)
  have near := tendsto_zero_of_le (fun _ p => (m.eventually_akin_lift e.toLayout p).mono fun i a =>
    e.abs_gap_sub_le (m.𝕜 i).neutral p.le a ((m.𝕜 i).codeValue (m.scale i) (Y (m.farPoint i)))) (by fun_prop) (by simp)
  refine (sub_zero _).ge.trans ((le_of_tendsto_of_tendsto' (t.sub near) (((v.tendsto e).comp m.tendsto_farPoint).add ((loss e.domain).add (loss e.kernel)))
    fun i => ?_).trans (by simp))
  exact (sub_sub_cancel ..).trans_le ((m.𝕜 i).gap_codeValue_le (m.farPoint i) (m.scale i) v e)

end Mirror
end Grand
