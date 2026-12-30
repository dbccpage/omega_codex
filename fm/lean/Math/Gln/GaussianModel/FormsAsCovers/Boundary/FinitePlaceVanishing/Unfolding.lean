import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.ProductCycle
import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.AdelicFrames
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.FrameMeasures
import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.ShrinkingWidth

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.Limit Set Filter Topology Half NumberField FormsAsCovers.Tests Boundary.Whittaker
open FormsAsCovers.Tests.Global (frames)
open Grand.𝔸 (divisible divisible_ne_zero)
open RamanujanBound.Cusp (GA global)
open scoped Matrix Matrix.Norms.Operator
variable {n j N : ℕ} {P : Type} [HasField n] [Divisors P] {S : Support P n} {E : Type*} [Values E] [Values.IsComplete E] (I : Degree S E) {w : ℝ}
  (e : j + 1 = frank n) {Λ : Frame n (j + 1)} {K : Set (Frame n (j + 1))} {γ : GL (Fin (frank n)) (Fld n)} {W : GA (frank n) (Fld n) → ℝ}
  {V : Frame n (j + 1) → ℝ} {early : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {t : AdelicVector n}

def act (γ : GL (Fin (frank n)) (Fld n)) (Λ : Frame n (j + 1)) : Frame n (j + 1) := fun i => ((global γ).1 * mat e Λ) (i.cast e)

theorem mat_act : mat e (act e γ Λ) = (global γ).1 * mat e Λ := rfl

theorem act_rows (g) : act e γ (rows e g) = rows e (global γ * g) := rfl

theorem inv_act : act e γ⁻¹ (act e γ Λ) = Λ := funext fun i => by rw [act, mat_act, map_inv, Units.inv_mul_cancel_left]; rfl

theorem continuous_act : Continuous (act e γ) :=
  continuous_pi fun _ => (continuous_apply _).comp (continuous_const.matrix_mul (continuous_pi fun _ => continuous_apply _))

theorem indep_act (h : Indep Λ) : Indep (act e γ Λ) := (indep_iff e).2 <| by
  rw [mat_act, Matrix.map_mul]; exact ((indep_iff e).1 (indep_rows (e := e) (global γ))).mul ((indep_iff e).1 h)

theorem rows_injective : Function.Injective (rows e) := fun _ _ h => Units.ext (funext fun i => congrFun h (i.cast e.symm))

theorem vertical_act {late} (h : Horocycle S early late t) (i : Indep Λ) (v : Near late S.Vertical 0 (act e γ Λ)) : Near late S.Vertical 0 Λ :=
  h.near_of_span (e := e) i v fun i => ⟨γ.1 (i.cast e), rfl⟩

theorem represents_act (leg : Leg S (fun p => (S.chain p).fieldMirror) w) (h : Horocycle S early (mirrorHalf S.chain w) t)
    (r : Represents S (mirrorHalf S.chain w) e W V) (γ) :
    Represents S (mirrorHalf S.chain w) e (fun g => W (global γ * g)) (V ∘ act e γ) ∧ (I.measures leg).ν 0 (V ∘ act e γ) = (I.measures leg).ν 0 V := by
  obtain ⟨K, F, wt⟩ := r.weight
  have c := F.compact.image (continuous_act e (γ := γ⁻¹))
  have gen : Horocycle S.generic early (mirrorHalf S.chain w) t := ⟨{ h.halves with }, h.spans, h.cell⟩
  refine ⟨⟨⟨_, ⟨c, forall_mem_image.2 (indep_act e <| F.indep · ·), F.div, forall_mem_image.2 fun Λ m =>
    vertical_act (γ := γ⁻¹⁻¹) e h (indep_act e (F.indep _ m)) (by rw [inv_act]; exact F.near _ m)⟩,
    .of_zero (wt.1.comp (continuous_act e)) fun Λ o => wt.eq_zero fun m => o ⟨_, m, inv_act e⟩⟩, fun g far => r.eq (global γ * g) fun z => far ?_⟩, ?_⟩
  · rw [← S.generic_vertical] at z ⊢; exact vertical_act (γ := γ) e gen (indep_rows g) z
  refine .trans (congrArg _ (funext fun Λ => congrArg V ?_))
    (I.measures_mul leg F wt (γ := γ.1.submatrix (finCongr e) (finCongr e)) (by rw [Matrix.det_submatrix_equiv_self]; exact γ.det_ne_zero))
  funext i k
  simp only [Finset.sum_apply, Pi.smul_apply, Algebra.smul_def (A := GaussianFoundations.Ideles.Adele (Fld n))]
  exact ((finCongr e).sum_comp _).symm

theorem represents_sum {late} {ι : Type*} {W : ι → _} {V : ι → _} (s : Finset ι) (h : ∀ i ∈ s, Represents S late e (W i) (V i)) :
    Represents S late e (∑ i ∈ s, W i) (∑ i ∈ s, V i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⟨∅, ⟨isCompact_empty, by simp, by simp, by simp⟩, .of_zero continuous_const fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | cons i s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons, one_smul] using h.1.add (ih h.2) 1

variable [IsPrincipalIdealRing (𝓞 (Fld n))] {U : Set (GL (Fin n) ℝ)} {h : Global.Frame n} {π : Patch (allPlaces P) (frank n) (Flat.Label n)}
  {τ : P → ℝ → ℝ} {δ ε : ℝ}

theorem coords_coframe (y : frames n) : Half.coords (rows e (coframe y)) = dual y.1 ∘ finCongr e := funext fun _ => acoord_coframe ..

variable (N w h π) in
def charted : Set (Frame n (j + 1)) := {Λ | Half.coords Λ ∈ domain S (fun p => (S.chain p).fieldMirror) w 0 ∧ ∀ᶠ g in shrinking (Half.coords Λ), ∀ᶠ M in divisible,
  InCore N S h π (atPlace S h π (finCongr e) M (tensor g)) ∧ I.deg (factors (fun p => (S.chain p).fieldMirror) w .univ g + 0) =
    (-1 : ℝ) ^ (frank n - 1) • cycle I π (onPatch h π density ^ frank n * atPlace S h π (finCongr e) M (tensor g))}

variable (N h π) in
def CycleLE (B : E) : Prop := ∀ g ∈ addressed S π, InCore N S h π g → ∀ s > 0, (∀ᶠ p in deep S π.e, |g p| ≤ s) → |cycle I π g| ≤ s • B

section
set_option backward.isDefEq.respectTransparency true
variable {Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {π : Patch (allPlaces P) k Λ} (pr : S.Proper {π.e}) {f g : P → ℝ}
omit [HasField n] [Values.IsComplete E] [IsPrincipalIdealRing (𝓞 (Fld n))]
include pr

theorem cycle_add (a : f ∈ addressed S π) (b : g ∈ addressed S π) : cycle I π (f + g) = cycle I π f + cycle I π g := by
  simp only [cycle, add_mul, theta_add I pr (tame_of_addressed a _) (tame_of_addressed b _), Finset.sum_add_distrib]

theorem cycle_sub (a : f ∈ addressed S π) (b : g ∈ addressed S π) : cycle I π (f - g) = cycle I π f - cycle I π g := by
  rw [eq_sub_iff_add_eq, ← cycle_add I pr (sub_mem a b) b, sub_add_cancel]

theorem cycle_smul (a : f ∈ addressed S π) (r : ℝ) : cycle I π (r • f) = r • cycle I π f := by
  simp [cycle, theta, I.smul r ((tame_of_addressed a _).proper pr div_monomial), Finset.smul_sum, smul_comm r]

end

variable (N h) in
def agree (pr : S.Proper {π.e}) {X : Type*} [AddCommGroup X] [Module ℝ X] (Φ : ℕ → X →ₗ[ℝ] P → ℝ) (ν : X →ₗ[ℝ] E) : Submodule ℝ X where
  carrier := {G | ∀ᶠ M in divisible, InCore N S h π (Φ M G) ∧ Φ M G ∈ addressed S π ∧ ν G = cycle I π (Φ M G)}
  zero_mem' := by simp [InCore, show cycle I π 0 = 0 by simpa using cycle_smul I pr (one_mem _) 0]
  add_mem' x y := by
    rw [mem_ofPred_eq] at x y ⊢
    filter_upwards [x, y] with M ⟨c, m, x⟩ ⟨c', m', y⟩
    rw [map_add, map_add, x, y]
    exact ⟨(Eventually.and c c').mono fun _ _ => by rw [Pi.add_apply]; grind, add_mem m m', (cycle_add I pr m m').symm⟩
  smul_mem' r _ x := by
    rw [mem_ofPred_eq] at x ⊢
    filter_upwards [x] with M ⟨c, m, x⟩
    rw [map_smul, map_smul, x]
    exact ⟨Eventually.mono c fun _ k => k ∘ right_ne_zero_of_mul, Subalgebra.smul_mem _ m r, (cycle_smul I pr m r).symm⟩

theorem mem_agree {pr : S.Proper {π.e}} {X : Type*} [AddCommGroup X] [Module ℝ X] {Φ : ℕ → X →ₗ[ℝ] P → ℝ} {ν : X →ₗ[ℝ] E} {G : X} :
    G ∈ agree N I h pr Φ ν ↔ ∀ᶠ M in divisible, InCore N S h π (Φ M G) ∧ Φ M G ∈ addressed S π ∧ ν G = cycle I π (Φ M G) := .rfl

namespace Chart
variable (C : Chart N S U h π τ δ ε w) (pr : S.Proper {π.e})
include C pr

theorem measure_le {B g s} (bound : CycleLE N I h π B) (k : IsCompact K) (wt : IsWeight K V) (sub : K ⊆ charted N I w e h π) (a : g ∈ FinitePlaceVanishing.addressed S π)
    (core : InCore N S h π g) (pos : 0 < s)
    (near : ∀ᶠ M in divisible, ∀ᶠ p in deep S π.e, ∀ m, |density (basis h π p) ^ frank n * V (rows e (coframe ⟨frameAt S h π M p, m⟩)) - g p| ≤ s) :
    |(-1 : ℝ) ^ (frank n - 1) • (I.measures C.leg).ν 0 V - cycle I π g| ≤ (2 * s) • B := by
  have k := k.image Half.coords.continuous
  obtain ⟨L, cL, int, dom⟩ := exists_compact_between k (isOpen_domain (S := S) (c := fun p => (S.chain p).fieldMirror) (w := w) (l := 0)) (image_subset_iff.2 fun _ m => (sub m).1)
  obtain ⟨A, le⟩ := (isMeasure I C.leg 0).bounded L dom cL
  obtain ⟨D, pD, dens⟩ := C.nearlyFixesDualBasis₂.density h
  have lab : onPatch h π density ^ frank n ∈ FinitePlaceVanishing.addressed S π := pow_mem (addressed_of_labelled (C.labelled_density fun _ _ => contDiffAt_id)) _
  let Φ (M) : ((Fin (j + 1) → Fin n → 𝔸) → ℝ) →ₗ[ℝ] P → ℝ := .mulLeft ℝ (onPatch h π density ^ frank n) ∘ₗ .funLeft ℝ ℝ fun p => dual (frameAt S h π M p) ∘ finCongr e
  let R := agree N I h pr Φ ((-1 : ℝ) ^ (frank n - 1) • measure I C.leg 0)
  refine sub_nonpos.1 (Values.archimedean (y := A) fun η p => ?_)
  obtain ⟨G, ⟨mem, on⟩, close⟩ := exists_near (R := R ⊓ onSet L) (G := fun O => O ⊆ L ∧ ∀ g, (∀ v, tensor g v ≠ 0 → v ∈ O) → tensor g ∈ R) k (isWeight_coords wt)
    (forall_mem_image.2 fun Λ m => by
      obtain ⟨O, nhd, eq⟩ := eventually_shrinking.1 (sub m).2
      refine ⟨_, inter_mem nhd (mem_interior_iff_mem_nhds.1 (int ⟨Λ, m, rfl⟩)), inter_subset_right, fun g supp => ?_⟩
      rw [mem_agree]
      filter_upwards [eq g (supp · · |>.1), eventually_all.2 fun i => C.addressed (g i) (finCongr e i)] with M x y
      refine ⟨Eventually.mono x.1 fun _ k => k ∘ right_ne_zero_of_mul, mul_mem lab (by simpa only [Finset.prod_fn] using! prod_mem (t := .univ) fun i _ => y i), ?_⟩
      rw [LinearMap.smul_apply]
      rw [show measure I C.leg 0 (tensor g) = I.deg _ from (isMeasure I C.leg 0).eq (by simp) cL dom _ (Submodule.subset_span ⟨g, (supp · · |>.2), rfl⟩), x.2,
        smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]; rfl)
    (ε := min η (s / D ^ frank n)) (by positivity) fun O g x supp => ⟨x.2 g supp, tensor_mem (x.1 <| supp · ·)⟩
  obtain ⟨M, ne, near, core', m, eq⟩ := (divisible_ne_zero.and (near.and ((mem_agree I).1 mem))).exists
  have x := le (η⁻¹ • (V ∘ Half.coords.symm - G)) ((onSet L).smul_mem _ (sub_mem (show _ ∈ onSet L from
    .of_zero (isWeight_coords wt).1 fun _ o => (isWeight_coords wt).eq_zero (o <| interior_subset <| int ·)) on)) fun v => by
      simpa [abs_of_pos p, inv_mul_le_one₀ p] using (close v).trans (min_le_left ..)
  have y := bound _ (sub_mem m a) ((core.and core').mono fun _ _ => by rw [Pi.sub_apply]; grind) (2 * s) (by positivity) <| by
    filter_upwards [near, C.frameAt_spec ne, deep_gt .zero] with q near f (z : 0 < π.e q)
    have := density_pos (basis h π q)
    have b := norm_mul_le_of_le (α := ℝ) (a₁ := density (basis h π q) ^ frank n) (r₁ := D ^ frank n)
      (by rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact (dens _ (C.basis_mem z)).1) ((close (Half.coords (rows e (coframe ⟨_, f.1⟩)))).trans (min_le_right ..))
    rw [mul_div_cancel₀ _ (by positivity), Function.comp, Homeomorph.symm_apply_apply, coords_coframe, mul_sub, Real.norm_eq_abs, abs_sub_comm] at b
    simpa [Φ, onPatch, z, two_mul] using (abs_sub_le ..).trans (add_le_add b (near f.1))
  rw [cycle_sub I pr m a, ← eq, LinearMap.smul_apply] at y
  have z := (Values.abs_smul_le ((-1) ^ (frank n - 1) * η) _).trans (smul_le_smul_of_nonneg_left x (abs_nonneg _))
  rw [map_smul, mul_smul, smul_inv_smul₀ p.ne', map_sub, smul_sub, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos p] at z
  exact sub_le_iff_le_add.2 (le_of_eq_of_le (congrArg _ (sub_add_sub_cancel ..).symm) ((abs_add_le ..).trans (add_le_add z y)))

theorem exists_extension {f : frames n → ℝ} (c : Continuous f) (inn : ∀ y ∈ tsupport f, h.1⁻¹ * y.1.1 ∈ U → Inner N S U h π y.1) :
    ∃ V K, Fits S (mirrorHalf S.chain w) 0 K ∧ IsWeight K V ∧ K ⊆ charted N I w e h π ∧ (∀ y, h.1⁻¹ * y.1.1 ∈ U → V (rows e (coframe y)) = f y) ∧
    ∀ g, V (rows e g) ≠ 0 → ¬Near (mirrorHalf S.chain w) S.Null 0 (rows e g) → ∃ y, h.1⁻¹ * y.1.1 ∈ U ∧ coframe y = g := by
  have k := isCompact_frames (C.nearlyFixesDualBasis₂.about h)
  have cr := (continuous_rows e).comp continuous_coframe
  have := isCompact_iff_compactSpace.1 k
  obtain ⟨F, ext⟩ := ContinuousMap.exists_extension' ((cr.comp (continuous_subtype_val (p := (· ∈ {y : frames n | y.1.1 ∈ {g | h.1⁻¹ * g ∈ U}})))).isClosedEmbedding
    ((rows_injective e).comp (coframe_injective.comp Subtype.val_injective))) ⟨_, c.comp continuous_subtype_val⟩
  let O := {Λ | Indep Λ ∧ Λ ∈ charted N I w e h π ∧ (¬Near (mirrorHalf S.chain w) S.Null 0 Λ → ∃ y, h.1⁻¹ * y.1.1 ∈ U ∧ rows e (coframe y) = Λ)}
  obtain ⟨b, one, cb, sub, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen ((k.inter_right (isClosed_tsupport f)).image cr) (isOpen_interior (s := O)) <|
    image_subset_iff.2 fun y m => mem_interior_iff_mem_nhds.2 <| by
      have lim := Half.coords.continuous.tendsto' _ _ (coords_coframe e y)
      obtain ⟨dom, eq⟩ := C.product (inn y m.2 m.1) I pr (finCongr e)
      obtain ⟨N, nhd, eq⟩ := eventually_shrinking.1 eq
      filter_upwards [isOpen_indep.mem_nhds (indep_rows (e := e) (coframe y)), lim (isOpen_domain.mem_nhds dom), lim (eventually_mem_nhds_iff.2 nhd),
        lim (C.eventually_null (inn y m.2 m.1) (finCongr e) (k.image (Half.coords.continuous.comp cr)).isClosed fun p q x m b =>
          ⟨⟨x, m⟩, show h.1⁻¹ * x.1 ∈ U from b ▸ C.basis_mem q, coords_coframe e _⟩)] with Λ ind dom nhd null
      exact ⟨ind, ⟨dom, eventually_shrinking.2 ⟨N, nhd, eq⟩⟩, fun far => (not_imp_comm.1 null (mt near_iff.2 far)).imp fun _ => .imp_right (Half.coords.injective ·)⟩
  replace sub := sub.trans interior_subset
  refine ⟨fun Λ => b Λ * F Λ, _, ⟨cb, fun _ m => (sub m).1, by simp, fun _ m => (mem_domain_iff.1 (sub m).2.1.1).imp fun _ => .imp_right (·.2)⟩,
    .of_zero (b.2.mul F.2) fun _ o => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport o) _, fun _ m => (sub m).2.1, fun y m => ?_,
    fun g ne far => ((sub (subset_tsupport _ (left_ne_zero_of_mul ne))).2.2 far).imp fun _ => .imp_right (rows_injective e ·)⟩
  have eq : F (rows e (coframe y)) = f y := congrFun ext ⟨y, m⟩
  by_cases z : f y = 0
  exacts [by simp [eq, z], by simp [eq, show b (rows e (coframe y)) = 1 from one ⟨y, ⟨m, subset_tsupport _ z⟩, rfl⟩]]

theorem exists_part [NeZero n] {B g s} {κ : GA (frank n) (Fld n) → ℝ} (horo : Horocycle S early (mirrorHalf S.chain w) t) (bound : CycleLE N I h π B)
    (small : ∀ a ∈ U, ‖a.1 - 1‖ ≤ 5⁻¹) (cW : Continuous W) (sW : HasCompactSupport W) (left : ∀ γ g, κ (global γ * g) = κ g) (c : Continuous (κ ∘ coframe))
    (inn : ∀ y ∈ tsupport (κ ∘ coframe), h.1⁻¹ * y.1.1 ∈ U → Inner N S U h π y.1) (reach : ∀ g, κ g ≠ 0 → ∃ γ y, h.1⁻¹ * y.1.1 ∈ U ∧ coframe y = global γ * g)
    (a : g ∈ FinitePlaceVanishing.addressed S π) (core : InCore N S h π g) (pos : 0 < s) (near : ∀ᶠ M in divisible, ∀ᶠ p in deep S π.e, ∀ m,
      |density (basis h π p) ^ frank n * (κ (coframe ⟨frameAt S h π M p, m⟩) * ∑' γ, W (global γ * coframe ⟨frameAt S h π M p, m⟩)) - g p| ≤ s) :
    ∃ V, Represents S (mirrorHalf S.chain w) e (κ * W) V ∧ |(-1 : ℝ) ^ (frank n - 1) • (I.measures C.leg).ν 0 V - cycle I π g| ≤ (2 * s) • B := by
  choose V K fits wt sub val out using fun γ => C.exists_extension (f := κ ∘ coframe * fun y => W (global γ * coframe y)) I e pr
    (c.mul (cW.comp (continuous_const.mul continuous_coframe))) fun y m => inn y (tsupport_mul_subset_left m)
  obtain ⟨T, mem⟩ := (RamanujanBound.Change.finite_moves ((isCompact_frames (C.nearlyFixesDualBasis₂.about h)).image continuous_coframe) sW).exists_finset
  have zero {y γ} (m : h.1⁻¹ * y.1.1 ∈ U) (o : γ ∉ T) : W (global γ * coframe y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun x => o ((mem γ).2 ⟨_, ⟨y, m, rfl⟩, x⟩)
  have r (γ) := represents_act I e C.leg horo (W := V γ ∘ rows e) ⟨⟨_, fits γ, wt γ⟩, fun _ _ => rfl⟩ γ⁻¹
  refine ⟨_, ⟨(represents_sum e T fun γ _ => (r γ).1).1, fun x far => ?_⟩, ?_⟩
  · have live (γ) (ne : V γ (rows e (global γ⁻¹ * x)) ≠ 0) := out γ _ ne fun z => far <| by
      rw [← S.generic_vertical] at z ⊢
      exact vertical_act (γ := γ⁻¹) (S := S.generic) e ⟨{ horo.halves with }, horo.spans, horo.cell⟩ (indep_rows x) z
    simp only [Finset.sum_apply, Function.comp, act_rows, Pi.mul_apply] at val ⊢
    by_cases z : κ x = 0
    · rw [z, zero_mul]
      exact Finset.sum_eq_zero fun γ _ => by_contra fun ne => have ⟨y, m, eq⟩ := live γ ne; ne (by rw [← eq, val γ y m, eq, left, z, zero_mul])
    obtain ⟨γ, y, m, eq⟩ := reach x z
    rw [Finset.sum_eq_single γ⁻¹ _ fun o => by rw [inv_inv, ← eq, val _ y m, zero m o, mul_zero], inv_inv, ← eq, val _ y m, eq, left, map_inv, inv_mul_cancel_left]
    refine fun β _ ne => by_contra fun nz => have ⟨y', m', eq'⟩ := live β nz; ne (inv_mul_eq_one.1 ?_)
    exact coframe_unique (small _ m) (small _ m') (by rw [eq, eq', map_mul, map_inv _ γ]; group)
  rw [map_sum, Finset.sum_congr rfl fun γ _ => (r γ).2, ← map_sum]
  refine C.measure_le I e pr bound (T.isCompact_biUnion fun γ _ => (fits γ).1) (.of_zero (Finset.sum_fn T V ▸ continuous_finsetSum _ fun γ _ => (wt γ).1)
    fun Λ o => (Finset.sum_apply ..).trans (Finset.sum_eq_zero fun γ m => (wt γ).eq_zero fun x => o (mem_iUnion₂.2 ⟨γ, m, x⟩)))
    (iUnion₂_subset fun γ _ => sub γ) a core pos (near.mono fun M near => (near.and (deep_gt .zero)).mono fun p x m => ?_)
  have := x.1 m
  rwa [tsum_eq_sum fun _ => zero (y := ⟨_, m⟩) (C.basis_mem x.2), Finset.mul_sum, ← Finset.sum_congr rfl fun γ _ =>
    show V γ _ = κ _ * W _ from val γ ⟨_, m⟩ (C.basis_mem x.2), ← Finset.sum_apply] at this

end Chart

theorem exists_trim {late} (M : Measures S late E) (horo : Horocycle S early late t) (r : Represents S late e W V) :
    ∃ B, ∀ η > 0, ∀ {W' V'}, Represents S late e W' V' → (∀ g, |W g - W' g| ≤ min η |W g|) → |M.ν 0 V - M.ν 0 V'| ≤ η • B := by
  obtain ⟨K, F, wt⟩ := r.weight
  obtain ⟨B, le⟩ := M.bound F
  refine ⟨B, fun η p W' V' r' near => ?_⟩
  let X (Λ) := η⁻¹ * max (-min η |V Λ|) (min (min η |V Λ|) (V Λ - V' Λ))
  have x : IsWeight K X := .of_zero (by have := wt.1; have := r'.1.choose_spec.2.1; fun_prop) fun _ o => by simp [X, wt.eq_zero o, p.le]
  have sum := r'.add (⟨⟨K, F, x⟩, fun _ _ => rfl⟩ : Represents S late e (X ∘ rows e) X) η
  rw [← horo.group_eq M r, horo.group_eq M ⟨sum.1, fun g far => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, X, mul_inv_cancel_left₀ p.ne', r.eq g far, r'.eq g far]; have := near g; grind⟩,
    map_add, add_sub_cancel_left, map_smul]
  refine (Values.abs_smul_le ..).trans ?_
  rw [abs_of_pos p]; gcongr
  exact le X x fun Λ => by rw [abs_mul, abs_inv, abs_of_pos p, inv_mul_le_one₀ p]; grind

variable (N w W U h π τ δ ε) in
structure Term (κ : GA (frank n) (Fld n) → ℝ) (g : P → ℝ) (s : ℝ) (B : E) : Prop where
  chart : Chart N S U h π τ δ ε w
  proper : S.Proper {π.e}
  bound : CycleLE N I h π B
  nonneg : 0 ≤ κ
  left (γ x) : κ (global γ * x) = κ x
  continuous : Continuous (κ ∘ coframe)
  inner (y) : κ (coframe y) ≠ 0 → h.1⁻¹ * y.1.1 ∈ U → Inner N S U h π y.1
  reach (x) : κ x ≠ 0 → ∃ γ y, h.1⁻¹ * y.1.1 ∈ U ∧ coframe y = global γ * x
  addressed : g ∈ addressed S π
  core : InCore N S h π g
  pos : 0 < s
  near : ∀ᶠ M in divisible, ∀ᶠ p in deep S π.e, ∀ m,
    |density (basis h π p) ^ frank n * (κ (coframe ⟨frameAt S h π M p, m⟩) * ∑' γ, W (global γ * coframe ⟨frameAt S h π M p, m⟩)) - g p| ≤ s

theorem fold [NeZero n] {T : Finset ℕ} {h : ℕ → _} {π : ℕ → _} {κ : ℕ → _} {g : ℕ → _} {s : ℕ → _} {B : ℕ → _} (leg : Leg S (fun p => (S.chain p).fieldMirror) w)
    (horo : Horocycle S early (mirrorHalf S.chain w) t) (small : ∀ a ∈ U, ‖a.1 - 1‖ ≤ 5⁻¹) (cW : Continuous W) (sW : HasCompactSupport W)
    (term : ∀ l ∈ T, Term N I w W U (h l) (π l) τ δ ε (κ l) (g l) (s l) (B l)) (one : ∀ x ∈ tsupport W, ∑ l ∈ T, κ l x = 1) :
    |(-1 : ℝ) ^ (frank n - 1) • (I.measures leg).group e W - ∑ l ∈ T, cycle I (π l) (g l)| ≤ ∑ l ∈ T, (2 * (2 * s l)) • B l := by
  obtain ⟨V, r⟩ := horo.exists_represents (e := e) cW sW fun x m => by
    obtain ⟨l, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((one x m).trans_ne one_ne_zero)
    have k := term l m
    obtain ⟨γ, y, m, eq⟩ := k.reach x ne
    have dom := (k.chart.product (k.inner y (by rwa [eq, k.left]) m) I k.proper (finCongr e)).1
    rw [← coords_coframe, eq] at dom
    exact vertical_act (γ := γ) e horo (indep_rows x) ((mem_domain_iff.1 dom).imp fun _ => .imp_right (·.2))
  obtain ⟨A, trim⟩ := exists_trim e (I.measures leg) horo r
  obtain ⟨D, bd⟩ := cW.bounded_above_of_compact_support sW
  refine sub_nonpos.1 (Values.archimedean (y := A) fun a pa => ?_)
  have tiny (c) {b : ℝ} (p : 0 < b) : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * c < b :=
    nhdsWithin_le_nhds ((continuous_mul_const c).continuousAt.eventually_lt continuousAt_const (by simpa))
  have parts (l) (m : l ∈ T) : ∀ᶠ η in 𝓝[>] 0, ∃ V, Represents S (mirrorHalf S.chain w) e ((fun x => max (κ l x - η) 0) * W) V ∧
      |(-1 : ℝ) ^ (frank n - 1) • (I.measures leg).ν 0 V - cycle I (π l) (g l)| ≤ (2 * (2 * s l)) • B l := by
    have k := term l m
    obtain ⟨c, le⟩ := ((isCompact_frames (k.chart.nearlyFixesDualBasis₂.about (h l))).image continuous_coframe).exists_bound_of_continuousOn (continuous_per (m := frank n) cW sW).continuousOn
    obtain ⟨d, pd, dens⟩ := k.chart.nearlyFixesDualBasis₂.density (h l)
    filter_upwards [tiny (c * d ^ frank n) k.pos, self_mem_nhdsWithin] with η lt (p : 0 < η)
    refine k.chart.exists_part I e k.proper horo k.bound small cW sW (by simp [k.left]) ((k.continuous.sub continuous_const).max continuous_const)
      (fun y m => k.inner y (p.trans_le (closure_minimal (fun y (ne : max (κ l (coframe y) - η) 0 ≠ 0) => show η ≤ κ l (coframe y) by grind)
        (isClosed_le continuous_const k.continuous) m)).ne') (fun x ne => k.reach x (by grind)) k.addressed k.core (by linarith [k.pos])
      (k.near.mono fun M near => (near.and (deep_gt .zero)).mono fun q x m => ?_)
    have mem := k.chart.basis_mem x.2
    rw [two_mul]
    refine (abs_sub_le ..).trans (add_le_add (le_trans ?_ lt.le) (x.1 m))
    rw [← mul_sub, ← sub_mul, mul_comm, ← mul_assoc, per_top]
    have := density_pos (basis (h l) (π l) q)
    have : 0 ≤ κ l (coframe ⟨_, m⟩) := k.nonneg _
    exact norm_mul_le_of_le (α := ℝ) (norm_mul_le_of_le (by rw [Real.norm_eq_abs]; grind) (le _ ⟨⟨_, m⟩, mem, rfl⟩))
      (by rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact (dens _ mem).1)
  obtain ⟨η, parts, lt, p : 0 < η⟩ := ((T.eventually_all.2 parts).and ((tiny (T.card * D) pa).and self_mem_nhdsWithin)).exists
  choose! V' rep le using parts
  have x := trim a pa (represents_sum e T rep) fun x => by
    simp only [Finset.sum_apply, Pi.mul_apply, ← Finset.sum_mul, ← one_sub_mul]
    by_cases z : W x = 0
    · simp [z, pa.le]
    have up := Finset.sum_le_sum (s := T) fun l m => max_le (sub_le_self (κ l x) p.le) (show 0 ≤ κ l x from (term l m).nonneg x)
    have lo := Finset.sum_le_sum (s := T) fun l _ => le_max_left (κ l x - η) 0
    simp only [Finset.sum_sub_distrib, one x (subset_tsupport _ z), Finset.sum_const, nsmul_eq_mul] at up lo
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 up)]
    refine le_min (le_trans ?_ lt.le) (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity)))
    rw [← mul_assoc]; gcongr; exacts [by linarith, bd x]
  rw [sub_le_iff_le_add, horo.group_eq _ r, ← sub_add_sub_cancel _ ((-1 : ℝ) ^ (frank n - 1) • (I.measures leg).ν 0 (∑ l ∈ T, V' l)), ← smul_sub]
  refine (abs_add_le ..).trans (add_le_add ((Values.abs_smul_le ..).trans (by simpa using x)) ?_)
  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.le_sum_of_subadditive abs abs_zero.le abs_add_le ..).trans (Finset.sum_le_sum le)

end FormsAsCovers.Boundary.FinitePlaceVanishing
