import Gln.GaussianModel.FiniteCovers.Converse.Tubes.InfinitePlace
import Gln.GaussianModel.FiniteCovers.Converse.Tubes.QuotientFlags
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Weights

noncomputable section
namespace FiniteCoverTheory.Converse.Tubes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Topology
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Scene L Z) (v : L.Place) (a : ℝ) (β φ : Z → ℝ)

def down : Flag.Map (L.Sub Unit) (Jets (kernelReduction S v a β)) := (jet _).comp (redMap v a)

structure Meets (η M : ℝ) (V : L.SubspaceFlag) (Ξ : Z → L.SubspaceFlag) : Prop where
  profile : IsOpenProfile φ
  small : mass φ ≤ 1 / 2
  le : kernelReduction S v a φ ≤ kernelReduction S v a β
  share : (1 - η ^ 2) * mass φ ≤ mass β
  norm_le : ‖V.map (jet (S.c.kernel 1 φ))‖ ≤ M
  mean_le : (V.map (jet (S.c.kernel 1 φ))).mean ≤ V.mean + η
  le_pair : 1 - η ≤ pair (V.map (jet (S.c.kernel 1 φ))) (cellFlag (S.c.kernel 1) φ Ξ)

theorem on_kernel : On S.G.sitesᶜ (S.c.kernel 1 φ) :=
  (S.c.factor 1).on_K' ((subset_iUnion (fun w => (S.c.factor w).sites) 1).trans S.off.subset_compl_left)

variable {S v a β φ} {X : L.Sub Unit} {y z V : L.SubspaceFlag} {Ξ : Z → L.SubspaceFlag} {η M : ℝ}

theorem fibred (o : IsOpenProfile φ) (m : mass φ ≤ 1 / 2) : Fibred (S.c.kernel 1) φ 1 S.InGaussianSubspaces := by
  have le {U} (u : IsOpen U) : mass (U.indicator φ) ≤ 1 / 2 :=
    (integral_mono (o.onOpen u).profile.integrable o.profile.integrable (indicator_le_self' fun z _ => o.nonneg z)).trans m
  refine ⟨o, one_pos, by simp, fun u => by rw [rk_kernel (o.onOpen u) (le u), div_one],
    fun u v s => (S.c.factor 1).K_anti (o.onOpen u).profile (o.onOpen v).profile (indicator_le_indicator_of_subset s o.nonneg),
    fun {U V} u v d => ?_, isLat_class _, fun φ x => (On.indep x (on_kernel S φ) disjoint_compl_right).rk_inf⟩
  rw [← (S.c.factor 1).K_inf (o.onOpen u).profile (o.onOpen v).profile (mass_sup_le (o.onOpen u) (o.onOpen v) (le u) (le v)),
    ← (S.c.factor 1).K_zero]
  congr 1; ext z
  by_cases a : z ∈ U
  · simpa [disjoint_left.1 d a] using (o.onOpen u).nonneg z
  · simpa [a] using (o.onOpen v).nonneg z

theorem corank_redK_eq_mass (o : IsOpenProfile φ) (m : mass φ ≤ 1 / 2) : FiniteCoverTheory.cork (kernelReduction S v a φ) = mass φ := by
  simp [FiniteCoverTheory.cork, kernelReduction, rk_kernel o m]

theorem val_down : (down S v a β X).1 = redAt v a X ⊔ kernelReduction S v a β := rfl

theorem rk_down_sub {Y} (l : X ≤ Y) : FiniteCoverTheory.cork (kernelReduction S v a β) * (rk (down S v a β Y) - rk (down S v a β X)) ≤ rk Y - rk X := by
  have := excess_triangle₄ (redAt v a Y) (redAt v a X) (kernelReduction S v a β)
  rw [excess_of_ge₂ ((redAt v a).mono l), Spec.rk_eq, Spec.rk_eq] at this
  simp only [down, Map.comp_apply, rk_jet, mul_sub, corank_mul_share, redMap_apply]; linarith

section
variable (o : IsOpenProfile β) (m : mass β ∈ Ioc 0 (1 / 2))
include o m

theorem rk_down (x : S.InGaussianSubspaces X) : rk (down S v a β X) = rk X := by
  have e := rk_sup_add_inf (redAt v a X) (kernelReduction S v a β)
  rw [kernelReduction, rk_inf_redAt (on_redAt x) (on_kernel S β)] at e
  rw [down, Map.comp_apply, rk_jet, sh, corank_redK_eq_mass o m.2, div_eq_iff m.1.ne']
  simp only [exc, kernelReduction, redMap_apply, Spec.rk_eq, rk_kernel o m.2] at e ⊢; linarith

theorem rk_top_down : rk (⊤ : Jets (kernelReduction S v a β)) = 1 := by simpa using rk_down (S := S) (v := v) (a := a) o m (Class.top _)

theorem law_down (x : y.In S.InGaussianSubspaces) : (y.map (down S v a β)).law = y.law := law_eq _ fun t => by rw [map_apply, rk_down o m (x t), law_Ici]

theorem mean_down (x : y.In S.InGaussianSubspaces) : (y.map (down S v a β)).mean = y.mean := by rw [Flag.mean, law_down o m x]; rfl

theorem norm_down (x : y.In S.InGaussianSubspaces) : ‖y.map (down S v a β)‖ = ‖y‖ := congrArg (fun μ => √(∫ x : ℝ, x ^ 2 ∂μ)) (law_down o m x)

theorem d2_down (h : y.In S.InGaussianSubspaces) (k : z.In S.InGaussianSubspaces) : d2 (y.map (down S v a β)) (z.map (down S v a β)) ^ 2 ≤ d2 y z ^ 2 :=
  have {X Y} (x : S.InGaussianSubspaces X) (y : S.InGaussianSubspaces Y) : 1 * exc (down S v a β X) (down S v a β Y) ≤ exc X Y := by
    grw [one_mul, excess_map_le_rank_sub, rk_down o m y, rk_down o m ((isLat_class _).sup x y), exc]
  (one_mul _).ge.trans (mul_l2Dist_sq_le_of_excess_le (fun _ _ => this (h _) (k _)) fun _ _ => this (k _) (h _))

theorem down_add (h : y.In S.ConstW) (k : z.In S.ConstW) : y.map (down S v a β) + z.map (down S v a β) = (y + z).map (down S v a β) := by
  have h' : y.In S.InGaussianSubspaces := fun t => (h t).2
  have k' : z.In S.InGaussianSubspaces := fun t => (k t).2
  refine add_eq (fun s t => le_trans (Jets.le_def.2 (le_of_eq ?_)) ((down S v a β).mono (inf_le_add y z (le_refl (s + t))))) ?_
  · simp only [Jets.val_inf, map_apply, val_down, redAt_inf (S.c.C.neutral (h s).1) (S.c.C.neutral (k t).1)]
    exact (inf_sup_redAt (on_redAt (h' s)) (on_redAt (k' t)) (on_kernel S β)).symm
  · rw [mean_down o m h', mean_down o m k', mean_down o m (h'.add k' (isLat_class _) (On.closed _ _)), mean_add]

theorem Meets.exists_flags (h : Meets S v a β φ η M V Ξ) {b τ : ℝ} (e : η ∈ Ioc 0 (1 / 2)) (p : 0 < b) (q : 0 < M) (c : CellIn S.InGaussianSubspaces Ξ)
    (near : ∀ z, d2 (cut b (Ξ z)) (Ξ z) ≤ τ) (norm : ∀ z, ‖Ξ z‖ ^ 2 ≤ 1 + η) : ∃ X V' : GaussianFoundations.Flag (Jets (kernelReduction S v a β)),
      X.LawSupportedIn (Icc (-b) b) ∧ ‖X‖ ^ 2 ≤ 1 + 2 * η ∧ V.map (down S v a β) ≤ V' ∧ V'.mean ≤ V.mean + η + 2 * η * M ∧
      1 - η - (τ + 2 * η * b) * M ≤ pair X V' ∧ ∀ (y : L.SubspaceFlag) (c : ℝ), y.In S.InGaussianSubspaces → ‖y‖ ≤ M → (∀ z, φ z ≠ 0 → c ≤ pair (Ξ z) y) →
        c - (τ + 2 * η * b) * M ≤ pair X (y.map (down S v a β)) := by
  have F := fibred (S := S) h.profile h.small
  have pos : 0 < mass φ := m.1.trans_le (by simpa only [corank_redK_eq_mass o m.2, corank_redK_eq_mass h.profile h.small] using jetCorank_anti h.le)
  have n : 0 < 1 - η ^ 2 := by nlinarith [e.1, e.2]
  have key (X Y : Jets (S.c.kernel 1 φ)) (l : X ≤ Y) : (1 - η ^ 2) * (rk (down S v a β Y.1) - rk (down S v a β X.1)) ≤ rk Y - rk X := by
    have A := rk_down_sub (S := S) (v := v) (a := a) (β := β) (Jets.le_def.1 l)
    have B := Jets.corank_mul_rank (K := S.c.kernel 1 φ)
    rw [corank_redK_eq_mass o m.2] at A
    rw [F.jetCorank_eq_mass_div₂, div_one] at B
    exact le_of_mul_le_mul_left (by
      linarith [B X, B Y, mul_le_mul_of_nonneg_right h.share (sub_nonneg.2 (rk_mono ((down S v a β).mono (Jets.le_def.1 l))))]) pos
  let f : Flag.Map (Jets (S.c.kernel 1 φ)) (Jets (kernelReduction S v a β)) := ⟨fun X => down S v a β X.1, fun _ _ l => (down S v a β).mono l,
    Jets.ext (sup_eq_right.2 h.le), Map.top _, (1 - η ^ 2)⁻¹, fun X Y l => (le_inv_mul_iff₀ n).2 (key X Y l)⟩
  have s : Shrinks (1 - η ^ 2) f := key
  let C := cellFlag (S.c.kernel 1) φ Ξ
  have t : 0 ≤ τ := (d2_nonneg ..).trans (near 1)
  have close : d2 (cut b C) C ≤ τ := by
    rw [cut, ← F.cellFlag_comp c]
    exact F.d2_cellFlag_le ⟨c.stepwise.comp (cut b), fun z => (c.isIn z).comp F.lat _⟩ c t (.of_forall fun z _ => near z)
  have main {Y} (l : ‖Y‖ ≤ M) : pair C Y - (τ + 2 * η * b) * M ≤ pair ((cut b C).map f) (Y.map f) := by
    linarith [s.pair_le (F.rk_jets_top pos) (rk_top_down o m) e p (lawSupportedIn_cut p.le C) q l,
      neg_le_of_abs_le ((abs_pair_sub_le (cut b C) C Y).trans (mul_le_mul close l Y.norm_nonneg t))]
  refine ⟨(cut b C).map f, (V.map (jet _)).map f, (lawSupportedIn_cut p.le C).map f, ?_, fun t => (down S v a β).mono le_sup_left, ?_,
    by linarith [main h.norm_le, h.le_pair, C.pair_comm (V.map (jet _))], fun y r w l k => ?_⟩
  · have := (s.norm_sq n.le _).trans ((norm_cut_le p.le C).trans ((F.norm_cellFlag c).trans_le
      (meanOver_le h.profile pos (c.stepwise.comp (‖·‖ ^ 2)) (.of_forall fun z _ => norm z))))
    exact le_of_mul_le_mul_left (by nlinarith [mul_nonneg e.1.le (sub_nonneg.2 e.2), mul_nonneg (sq_nonneg η) (sub_nonneg.2 e.2)]) n
  · have := s.pair_le (y := .const (-1)) (F.rk_jets_top pos) (rk_top_down o m) e one_pos
      (lawSupportedIn_comp _ _ measurableSet_Icc fun _ => by simp) q h.norm_le
    simp only [Flag.map_const, pair_const_left] at this; linarith [h.mean_le]
  have A := F.norm_cellFlag (.const w)
  have B := (le_meanOver h.profile pos (c.stepwise.comp (pair · y)) (.of_forall k)).trans_eq (F.pair_cellFlag c (.const w)).symm
  rw [F.cellFlag_const] at A B
  rw [meanOver_const pos] at A
  have := main ((le_of_sq_le_sq A.le y.norm_nonneg).trans l)
  rw [show (y.map (jet _)).map f = y.map (down S v a β) from GaussianFoundations.Flag.ext fun t => Jets.ext <| show redAt v a (y t ⊔ _) ⊔ _ = redAt v a (y t) ⊔ _ by
    rw [redAt_sup_indep (On.indep (w t) (on_kernel S φ) disjoint_compl_right), sup_assoc]; exact congrArg _ (sup_eq_right.2 h.le)] at this
  linarith

end

structure Reads (S : Scene L Z) (B ε : ℝ) (Λ : Fin 2 → L.SubspaceFlag) (Ξ : Z → L.SubspaceFlag) {I : Type} (U : I → Set Z) (f : L.SubspaceFlag → ℝ) : Prop where
  zero : f 0 = 0
  applyLeNegHalfNoise (i : Fin 2) : f (Λ i) ≤ -1 / 2
  laws (y y' : L.SubspaceFlag) : y.In S.ConstW → y'.In S.ConstW → f y - f y' ≤ 2 * d2 y y' ∧ f y + f y' ≤ f (y + y')
  le (i : I) (y : L.SubspaceFlag) (c : ℝ) : y.In S.ConstW → y.MomentLE B → (∀ z ∈ U i, c ≤ pair (Ξ z) y) → c - ε ≤ f y

theorem exists_reads (S : Scene L Z) {B ε : ℝ} (q : 0 < M) (big : max B 0 + 1 ≤ M ^ 2) (pos : 0 < ε) : ∃ η ∈ Ioc (0 : ℝ) (1 / 2),
    ∀ {x δ V Λ Ξ label v a β σ} {I : Type} [Inhabited I] {φ : I → Z → ℝ}, S.Picture x B δ V Λ Ξ label → δ ≤ η → IsOpenProfile β →
      mass β ∈ Ioc 0 (1 / 2) → (∀ i, Meets S v a β (φ i) η M V Ξ) → (∀ j, rise 0 (V.map (down S v a β) + (Λ j).map (down S v a β)) ≤ η ^ 2) →
      (∀ i z, φ i z ≠ 0 → label (S.T.galois z) = label σ) → ∃ f, Reads S B ε Λ Ξ (fun i => (φ i).support) f := by
  have bound {y : L.SubspaceFlag} (h : y.MomentLE B) : ‖y‖ ≤ M := le_of_sq_le_sq ((SlidingFunctions.Averages.sq_norm_le h).trans big) q.le
  have small {f : ℝ → ℝ} {r} (c : Continuous f) (h : f 0 < r) : ∀ᶠ t in 𝓝[>] 0, f t < r :=
    ((c.tendsto 0).eventually_lt_const h).filter_mono nhdsWithin_le_nhds
  obtain ⟨d, fit, d0, d1⟩ := ((small (f := fun d => √(32 * d) * M + d) (by fun_prop) (by simpa using pos)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  obtain ⟨b, p, l⟩ : ∃ b > 0, B ≤ (b * (d / 2 / M)) ^ 2 :=
    ⟨(1 + √B) / (d / 2 / M), by positivity, (Real.sqrt_le_left (by positivity)).1 (by field_simp; linarith)⟩
  obtain ⟨η, tiny, e⟩ := ((small (f := fun η => 2 * η + 4 * η * b * (1 + M)) (r := d / 2) (by fun_prop) (by simpa using d0)).and
    (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨η, e, fun {x δ V Λ Ξ label v a β σ I _ φ} P le o m h neg same => ?_⟩
  choose X V' scores norm above mean box read using fun i => (h i).exists_flags o m e p q P.cells
    (fun z => d2_cut_le (P.moment_cell z) p (by positivity) l) fun z => by linarith [P.norm_le z]
  simp only [add_mul, div_mul_cancel₀ _ q.ne'] at box read
  have n₁ := mul_pos e.1 p
  have n₂ := mul_pos n₁ q
  have on (j) : (Λ j).In S.InGaussianSubspaces := fun t => (P.const j t).2
  have low (j) : V.mean + (Λ j).mean ≤ η :=
    (le_of_sq_le_sq (by simpa using mean_sq_le (V + Λ j)) (Flag.norm_nonneg _)).trans ((P.opposite j).trans le)
  have near (j) := dist_zero_le (rk_top_down o m) e.1 (neg j)
  simp only [mean_add, mean_down o m (on _)] at near
  have opp (j) : b * dist (V.map (down S v a β) + (Λ j).map (down S v a β)) 0 ≤ d := by
    grw [show dist (V.map (down S v a β) + (Λ j).map (down S v a β)) 0 ≤ 4 * η + 2 * η * M by
      linarith [near j, low j, mean default, mean_mono (above default)]]
    linarith [e.1]
  have K (i) : Labelled b d (V.map (down S v a β)) ((label σ).map (down S v a β)) (X i) := by
    refine ⟨scores i, by linarith [norm i], ?_, by
      linarith [read i _ (-δ) (P.on_label σ) (bound (P.moment_label σ)) fun z n => same i z n ▸ P.blind z, e.1]⟩
    have := Probes.abs_pair_sub (scores i) (V.map (down S v a β)) (V' i)
    grw [show dist (V.map (down S v a β)) (V' i) ≤ 4 * η + 2 * η * M by
      linarith [Flag.dist_of_le (above i), dist_nonneg.trans (near 0), low 0, mean i]] at this
    linarith [neg_le_of_abs_le this, box i, e.1]
  refine ⟨fun y => pair (X default) (y.map (down S v a β)), by simp, fun j => by linarith [(K default).pair_le (opp j)],
    fun y y' c c' => ⟨?_, down_add o m c c' ▸ le_pair_add_right ..⟩, fun i y c w k r => ?_⟩
  · simp only [(X default).pair_comm, mul_comm (2 : ℝ)]
    exact (le_of_abs_le (abs_pair_sub_le ..)).trans (mul_le_mul (le_of_sq_le_sq (d2_down o m (fun t => (c t).2) fun t => (c' t).2) (d2_nonneg ..))
      (le_of_sq_le_sq (by linarith [norm default, e.2]) zero_le_two) (Flag.norm_nonneg _) (d2_nonneg ..))
  have w : y.In S.InGaussianSubspaces := fun t => (w t).2
  have := abs_pair_sub_le (X i) (X default) (y.map (down S v a β))
  grw [norm_down o m w, Real.le_sqrt_of_sq_le ((K i).d2_sq_le (opp 0) (K default)
    ((d2_down o m (P.on_label σ) (on 0)).trans (by linarith [P.near σ, e.1]))), bound k] at this
  · linarith [le_of_abs_le this, read i y c w (bound k) r, e.1]
  · exact y.norm_nonneg

end FiniteCoverTheory.Converse.Tubes
