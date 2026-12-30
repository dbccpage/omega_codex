import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.TorusFrames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.TotalSpaceHeights
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Square

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Blur FormsAsCovers.Blur.True FormsAsCovers.Blur.Diagonal
open Grand.Variety (late emb Consts Serves ev od tens finite_tens tens_subset mul_mem_tens)
open FormsAsCovers.Blur.Dense (SquareField Thin)
open FormsAsCovers.Blur.Thick.Ladder (polys mem_polys same_const)
open FormsAsCovers.Summit.Diagonal.True (sqX Legs poly px py touch touches)
open Toric (points)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume FormsAsCovers.Summit.Diagonal.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {β : Set (Label n)} {δ δ' η r : ℝ}

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "𝔼" => Op (SquareField L n)
local notation "𝕩" => sqX L n

variable (L n) in
abbrev simple : Submodule 𝔽ᵐᵒᵖ 𝔼 := span _ (range 𝕩)

variable (β) in
structure IsSlight (δ : ℝ) (N : Set 𝔼) : Prop where
  finite : N.Finite
  simple : N ⊆ simple L n
  thin : ∀ t ∈ touches L β, Thin 1 δ (t.z '' (Subtype.val ⁻¹' N))

variable (β) in
def Certified (δ r : ℝ) (X Z : Set 𝔼) (M : Set 𝔽) : Prop :=
  0 ≤ r ∧ ∃ N, IsSlight β δ N ∧ QuaternionForms.Rk (span 𝔽ᵐᵒᵖ (tens X (𝕩 '' M))) (span 𝔽ᵐᵒᵖ (N ∪ tens Z (𝕩 '' M))) ≤ .ofReal r

def letters (s : Finset 𝔽) (h : Label n) : Set 𝔼 := (fun a => 𝕩 a - emb 𝔽 𝔼 (translate h⁻¹ a)) '' s

variable (β) in
def Widths.HasLayers (U : Widths 𝓖) (𝔻 : Set (Label n)) (F₀ : Set 𝔽) (W : ℕ → Finset 𝔽) (𝒯 : Set (Set 𝔽)) : Prop :=
  ∃ C > 0, ∀ ε > 0, ∃ H, ∀ s : Finset 𝔽, ↑s ⊆ F₀ → ∃ (k : ℕ) (h : ℕ → Label n), (∀ j, h j ∈ 𝔻) ∧ ∀ δ > 0, ∀ t : Finset 𝔽, ↑t ⊆ F₀ →
    ∃ (g : ℕ → Set (ℕ → 𝔼)) (r : ℕ → ℝ), g 0 = 1 ∧ ∑ j ∈ .range k, r j ≤ ε ∧ (∀ j, (g j).Finite ∧ g j ⊆ U.sums 𝕩 (emb 𝔽 𝔼) H) ∧
    ∀ᶠ p in late, IsSlight β δ ((· p) '' g k) ∧ ∀ η > 0, ∀ᶠ m in late, ∃ κ M, Contains 𝓖 (W m) 𝒯 η κ M ∧
      Certified β δ (C * κ) ((od <| · p) '' ⋃ j ≤ k, g j) ∅ M ∧ ∀ j < k, Certified β δ (δ * κ) (tens (𝕩 '' t) ((· p) '' g j)) ((od <| · p) '' g j) M ∧
        Certified β δ (r j * κ) (tens (letters s (h j)) ((· p) '' g j)) ((od <| · p) '' ⋃ i ∈ Ioc j k, g i) M

variable (𝓖) in
def Layered : Prop := ∃ (P Q : _) (W : ℚ → _) (𝒯 : ℚ → Set _), IsPolytope P ∧ IsPolytope Q ∧ (∀ ν > 0, 𝓖.factor.monos.Below (W ν) (points ((ν : ℝ) • P))) ∧ (∀ ν > 0, (𝒯 ν).Countable) ∧
  ∀ (I : Type) (l : Filter I) [CountableInterFilter l] (U : I → Widths 𝓖),
    (∀ t > (0 : ℚ), ∀ c, 𝓖.factor.monos.Below (Volume.single c) (points ((t : ℝ) • Q)) → ∀ᶠ i in l, ∀ᶠ H in atTop, c ∈ (U i).sec H) →
      ∀ᶠ β in (𝓝 (1 : Label n)).smallSets, IsCompact β → β.Nonempty → ∀ ⦃𝔻⦄ ⦃F₀ : Set 𝔽⦄, β ⊆ closure 𝔻 → F₀.Countable → ∀ ν > 0, ∀ᶠ i in l, (U i).HasLayers β 𝔻 F₀ (W ν) (𝒯 ν)

theorem simple_poly : (simple L n : Set 𝔼) ⊆ poly 𝕩 := fun _ => True.span_le_poly _ (range_subset_iff.2 (True.x_mem _))

theorem tens_simple {X Z : Set 𝔼} (x : X ⊆ simple L n) (z : Z ⊆ simple L n) : tens X Z ⊆ simple L n :=
  (Variety.tens_subset_span x z).trans (Submodule.span_mono (by rw [← image_univ, ← Variety.image_tens]; exact image_mono (subset_univ _)))

theorem od_mem_simple {a} (m : a ∈ simple L n) : od a ∈ simple L n :=
  Submodule.span_mono (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, Variety.map_oddEmbedding ..⟩) (Seeds.od_mem_span_image m)

theorem mul_simple (a b) : 𝕩 a * emb 𝔽 𝔼 b ∈ simple L n := (simple L n).smul_mem (MulOpposite.op b) (subset_span (mem_range_self a))

theorem letters_simple (s : Finset 𝔽) (h) : letters s h ⊆ simple L n := image_subset_iff.2 fun a _ => by simpa using sub_mem (mul_simple a 1) (mul_simple 1 (translate h⁻¹ a))

theorem Widths.sums_simple {U : Widths 𝓖} {H a} (m : a ∈ U.sums 𝕩 (emb 𝔽 𝔼) H) (p) : a p ∈ simple L n :=
  (AddSubgroup.closure_le ((simple L n).toAddSubgroup.comap (Pi.evalAddMonoidHom (fun _ : ℕ => 𝔼) p))).2 (image2_subset_iff.2 fun _ _ _ _ => mul_simple _ _) m

variable (𝓖) in
theorem mem_closure_polys {R : Type} [OpField R] {X Y : 𝔽 →ₒ R} {z : poly 𝕩 →+* R} (same : ∀ c, X (emb (Legs 𝓖) 𝔽 c) = Y (emb _ 𝔽 c))
    (e : ∀ s, z (px _ s) = X s ∧ z (py _ s) = Y s) (h : poly 𝕩) : (h.1, z h) ∈ closure (polys 𝕩 (emb 𝔽 𝔼) X Y : Set (𝔼 × R)) := by
  let S := (polys 𝕩 (emb 𝔽 𝔼) X Y).topologicalClosure
  have gen (a b) : (𝕩 a * emb 𝔽 𝔼 b, X a * Y b) ∈ S := subset_closure (mem_polys a b)
  have keeps {g} (h : ∀ a b, (𝕩 a * emb 𝔽 𝔼 b, X a * Y b) * g ∈ S) : ∀ r ∈ S, r * g ∈ S := AddSubgroup.topologicalClosure_minimal _ (t := S.comap (.mulRight g))
    (by rintro _ ⟨ι, _, a, b, rfl⟩; rw [prod_mk_sum]; exact sum_mem fun i _ => h (a i) (b i)) (isClosed_closure.preimage (continuous_mul_const g))
  suffices ∀ r ∈ S, r * (h.1, z h) ∈ S by simpa using! this _ (gen 1 1)
  refine True.poly_induction (p := fun h => ∀ r ∈ S, r * (h.1, z h) ∈ S) (fun s => keeps fun a b => ?_) (fun s => keeps fun a b => by simpa [mul_assoc, e] using gen a (b * s))
    (fun _ _ a b r m => by rw [map_add]; exact (mul_add r .. ▸ add_mem (a r m) (b r m) :)) (fun _ _ a b r m => by rw [map_mul]; exact (mul_assoc r .. ▸ b _ (a r m) :)) h
  obtain ⟨T, c, l⟩ := exists_lies b
  rw [(e s).1]
  refine closure_minimal (t := {s | (𝕩 a * emb 𝔽 𝔼 b, X a * Y b) * (𝕩 s, X s) ∈ S}) (fun s m => ?_) (isClosed_closure.preimage (by fun_prop))
    (Metric.mem_closure_iff.2 fun ε q => (Thick.Ladder.exists_near_single 𝓖 s c (half_pos q)).imp fun _ => .imp_right fun l => by rw [dist_eq_norm]; linarith)
  obtain ⟨_, c, u, rfl⟩ := Submodule.mem_span_set'.1 m
  rw [mem_ofPred, map_sum, map_sum, prod_mk_sum, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  have ap := l.apart (u i).2 disjoint_compl_right
  have base (c) : 𝕩 (emb (Legs 𝓖) 𝔽 c) = emb 𝔽 𝔼 (emb _ 𝔽 c) := same_const SquareField.isSquare.same c
  simpa [same, base, mul_assoc, ((𝕩).apart ((emb 𝔽 𝔼).apart ap).symm).commute.left_comm, (X.apart (Y.apart ap).symm).commute.left_comm]
    using gen (a * u i) (b * emb _ 𝔽 (c i).unop)

theorem rank_touch (t : Thick.Touch L n) (h) : ‖(touch t).z h‖ ≤ ‖h.1‖ := by
  obtain ⟨𝓖⟩ : Nonempty (Grand.Setting L n) := inferInstance
  have same (c) := congrArg (ofOp t.E) (same_const (𝓖 := 𝓖) t.same c)
  refine closure_minimal (t := {r : 𝔼 × t.E | ‖r.2‖ ≤ ‖r.1‖}) (fun _ => Thick.Ladder.norm_le_of_mem (y' := Thick.Embed.values t.y) (x' := Thick.Embed.values t.x)
    (same_const SquareField.isSquare.same) same fun a b => ?_) (isClosed_le continuous_snd.norm continuous_fst.norm) (mem_closure_polys 𝓖 same (True.exists_touch t).choose_spec h)
  refine le_of_eq_of_le ?_ ((SquareField.isSquare.excess_le_excess_generic t.same b.range a.ker).trans (Thick.Ladder.norm_mul_eq_excess ..).ge)
  rw [← Thick.Ladder.norm_mul_eq_excess, ← (ofOp t.E).rank_map, map_mul]; rfl

variable [NeZero (2 * frank n - 2)] {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M} {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable (Q) in
theorem nonempty_measured : Nonempty (Measured (Q.square mem)) := by
  have vol (t) (p : t > 0) : M.X.geometry.len (M.X.geometry.Γ t) = M.X.tower.v * t ^ (2 * frank n - 2) := by simpa using M.X.len_Γ p
  have grows : (Q.square mem).Grows := Square.grows (hasImage Q mem) M.X.ample M.X.tower.v_pos.le vol
  obtain ⟨K, bounds⟩ := (models Q mem).exists_fibre (hasRoots Q mem)
  obtain ⟨_, _, _, _, _, _, cube⟩ := Q.hasCube
  exact ⟨Legs 𝓖, Q.tower, models Q mem, Q.hasFlows mem, cube.hasVolumes, hasRoots Q mem, grows, Q.hasScalars mem, Q.hasSwaps mem, K,
    Fibre.Bounds.agrees bounds (NeZero.ne (2 * frank n - 2)) (Square.affine_nested _) (Square.Grows.affine _ grows)⟩

variable (Q) in
theorem sameConstants : (Q.y.comp (fixedHom Q.pair)).SameConstants := by
  refine .left (φ := emb (Legs 𝓖) 𝔽) ?_
  rw [show (Q.y.comp (fixedHom Q.pair)).comp (emb (Legs 𝓖) 𝔽) = emb _ Q.F from
    OpHom.ext fun a => (congrArg Q.y ((Q.fixed_eq _).trans (M.adjoins.tower a))).trans (Q.isSquare.y_emb a)]
  exact Q.serves.out

namespace Torus

variable (𝕋 : Torus Q) {N X Z : Set (Op (SquareField L n))}

theorem fixed (a) : Q.pair.y (Q.pair.fixed a) = 𝕋.ι (𝕩 a) ∧ Q.pair.x (Q.pair.fixed a) = 𝕋.ι (emb 𝔽 𝔼 a) := Q.fixed_eq a ▸ ⟨𝕋.left a, 𝕋.right a⟩

theorem plain_eq : plain Q.pair = (poly 𝕩).map 𝕋.ι.toRingHom := by
  simp only [plain, 𝕋.fixed, poly, RingHom.map_closure, image_union, ← range_comp']; rfl

theorem isSlight (f : N.Finite) (s : N ⊆ simple L n) (h : Low Q.pair β 2 δ (𝕋.ι '' N)) : IsSlight β δ N := by
  refine ⟨f, s, forall_mem_image.2 fun t m => ?_⟩
  let e : poly 𝕩 ≃+* plain Q.pair := ((poly 𝕩).equivMapOfInjective _ 𝕋.ι.injective).trans (.subringCongr 𝕋.plain_eq.symm)
  have val {a : plain Q.pair} (b : poly 𝕩) (h : a.1 = 𝕋.ι b) : (touch t).z (e.symm a) = (touch t).z b := congrArg _ (e.symm_apply_eq.2 (Subtype.ext h))
  let p : Spot Q.pair := ⟨t.E, t.y, t.x, t.label, t.isContact, (touch t).z.comp e.symm, fun a => (val (px _ a) (𝕋.fixed a).1).trans (True.touch_value_firstPoint t a),
    fun a => (val (py _ a) (𝕋.fixed a).2).trans (True.touch_value_secondPoint t a), e.surjective.forall.2 fun b => (congrArg _ (val b rfl)).trans_le ((rank_touch t b).trans (𝕋.ι.rank_map _).ge)⟩
  refine (h.2 p m).imp fun w => .imp_right fun k => forall_mem_image.2 fun a i => (k _ ⟨_, ⟨a, i, rfl⟩, rfl⟩).imp fun b l => ?_
  rw [show p.val (𝕋.ι a) = _ from (p.val_eq (e a).2).trans (val a rfl)] at l
  exact (QuaternionForms.rks_eq_zero ((EReal.coe_lt_coe one_lt_two).trans_le l)).le

theorem certified {Y : Set 𝔽} (f : X.Finite) (g : Y.Finite) (x : X ⊆ simple L n) (z : Z ⊆ simple L n) (p : 0 < η) (low : Low Q.pair β 2 δ' (𝕋.ι '' N))
    (h : Spans 𝕩 N X Z δ r Y) : Certified β (δ' + δ) (r + η) X Z Y := by
  obtain ⟨D, fin, sub, ⟨y, small, near⟩, l⟩ := h.exists_row f g p
  have frame : 𝕩 '' Y ⊆ simple L n := (image_subset_range ..).trans subset_span
  replace sub := sub.trans (span_le.2 (union_subset (tens_simple z frame) (tens_simple x frame)))
  choose! b m dvd using near
  have := fin.fintype
  have up {a} (m : a ∈ poly 𝕩) : 𝕋.ι a ∈ plain Q.pair := 𝕋.plain_eq.ge ⟨a, m, rfl⟩
  have null : Low Q.pair β 2 δ' (range fun a : D => 𝕋.ι (b a)) := (low.moved TestsBoundedBy.even).span <| range_subset_iff.2 fun a => by
    obtain ⟨_, c, v, e⟩ := Submodule.mem_span_set'.1 (m a a.2)
    rw [← e, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨_, _, ⟨u, k, rfl⟩, w, j, rfl⟩ := v i
    rw [show c i • (ev u * w) = ev u * (w * emb 𝔽 𝔼 (c i).unop) from mul_assoc .., map_mul, Variety.map_ev]
    exact Submodule.smul_mem _ (⟨.op _, up (mul_mem j (True.y_mem _ _))⟩ : (plain Q.pair).op) (subset_span (mem_image_of_mem ev ⟨u, k, rfl⟩))
  refine ⟨add_nonneg h.1 p.le, D, 𝕋.isSlight fin sub (((null.union (.of_dvd (f := fun a : D => 𝕋.ι a - 𝕋.ι (b a)) (y := 𝕋.ι y)
    (fun a => sub_mem (up (simple_poly (sub a.2))) (null.1 ⟨a, rfl⟩)) fun a => map_sub 𝕋.ι .. ▸ map_dvd 𝕋.ι (dvd a a.2))).mono le_rfl (by simpa) le_rfl).span ?_), l⟩
  rintro _ ⟨a, k, rfl⟩
  exact add_sub_cancel (𝕋.ι (b a)) (𝕋.ι a) ▸ add_mem (subset_span (.inl ⟨⟨a, k⟩, rfl⟩)) (subset_span (.inr ⟨⟨a, k⟩, rfl⟩))

theorem eventually_spans {X Z : Set (ℕ → Q.F)} {t : ℚ} (f : X.Finite) (g : Z.Finite) (pos : 0 < δ)
    (h : Lowers (Q.square mem) β t δ r (UltraPower.mk late '' X) (UltraPower.mk late '' Z)) : ∀ᶠ p in late, ∃ N, Low Q.pair β 2 (2 * δ) (𝕋.ι '' N) ∧
      ∀ᶠ i in late, Spans Q.y (𝕋.ι '' N) ((· p) '' X) ((· p) '' Z) δ (M.X.tower.κ i * (2 * r / M.X.tower.v + δ)) (M.X.tower.pad (fun _ => t) i) := by
  obtain ⟨pr, N, Y, fN, fY, faint, sub, h⟩ := h
  have := fN.fintype
  choose a plain eq using fun z : N => show ∃ a : ℕ → Q.F, _ from faint.1 z.2
  have (y) (m : y ∈ Y) : ∃ u : ℕ → Q.F, UltraPower.mk late u = y ∧ ∀ p b, ev (u p) * od (Q.y b) ∈ span M.X.Fᵐᵒᵖ (nulls Q.y (range (a · p))) := by
    obtain ⟨_, c, v, rfl⟩ := Submodule.mem_span_set'.1 (sub m)
    choose w k e using fun i => show ∃ a : ℕ → Q.F, _ from Pair.mem_poly.1 (c i).2
    refine ⟨∑ i, a (v i) * w i, (map_sum ..).trans (Finset.sum_congr rfl fun i _ => (map_mul ..).trans (congrArg₂ _ (eq _) (e i))), fun p b => ?_⟩
    rw [Finset.sum_apply, map_sum, Finset.sum_mul]
    exact sum_mem fun i _ => subset_span ⟨_, ⟨_, ⟨v i, rfl⟩, rfl⟩, ev (w i p) * od (Q.y b), mul_mem (copy_words _ (k i p)) (copy_words _ (x_words b)),
      (mul_assoc ..).symm.trans (congrArg (· * _) (map_mul ..).symm)⟩
  choose! u back null using this
  obtain ⟨b, l, pb⟩ := (((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually h).and (eventually_gt_atTop 0)).exists
  rw [← rowSpace_union, ← LeftInvOn.image_image back] at l
  filter_upwards [eventually_pads Q.isSquare M.X.tower (t := t) f (g.union (fY.image u)) pb pr pos (by rw [← Measured.real_pair, image_union, ENNReal.ofReal_mul pr]; exact l),
    faint.2 plain (fun z => (eq z).symm ▸ z.2) (lt_two_mul_self pos)] with p close low
  obtain ⟨N, -, e⟩ := subset_image_iff.1 (low.1.trans 𝕋.plain_eq.le)
  replace e : 𝕋.ι '' N = _ := e
  refine ⟨N, low.mono (by norm_num) le_rfl e.le, close.mono fun i => close_span subset_span (tens_subset.2 ?_)⟩
  rintro _ ⟨z, k | ⟨y, k, rfl⟩, rfl⟩ _ ⟨c, m, rfl⟩
  exacts [subset_span (.inl (mul_mem_tens ⟨z, k, rfl⟩ ⟨c, m, rfl⟩)), Submodule.span_mono subset_union_right (e ▸ null y k p c)]

abbrev lim (a : ℕ → 𝔼) : UltraPower Q.F late := .mk late (𝕋.ι <| a ·)

theorem eventually_letters {ι : Type} [Fintype ι] {e : ι → 𝔼} {q : ι → UltraPower Q.F late} {X Z : Set (ℕ → 𝔼)} {t : ℚ} (f : X.Finite) (g : Z.Finite) (pos : 0 < δ)
    (near : ∑ a, ‖UltraPower.diag late (𝕋.ι (e a)) - q a‖ < δ) (h : Lowers (Q.square mem) β t δ r (tens (range q) (𝕋.lim '' X)) (od '' (𝕋.lim '' Z))) :
    ∀ᶠ p in late, ∃ N, Low Q.pair β 2 (2 * δ) (𝕋.ι '' N) ∧ ∀ᶠ i in late, Spans Q.y (𝕋.ι '' N) (𝕋.ι '' tens (range e) ((· p) '' X)) (𝕋.ι '' ((od <| · p) '' Z)) (δ + δ)
      (M.X.tower.κ i * (2 * r / M.X.tower.v + δ)) (M.X.tower.pad (fun _ => t) i) := by
  obtain ⟨q, rfl⟩ := (UltraPower.mk_surjective late).comp_left q
  filter_upwards [𝕋.eventually_spans mem (finite_univ.image2 (fun a z p => ev (q a p) * od (𝕋.ι (z p))) f) (g.image fun z p => 𝕋.ι (od (z p))) pos (h.mono le_rfl le_rfl
    (by rintro _ ⟨_, ⟨a, -, z, m, rfl⟩, rfl⟩
        exact (Variety.mem_tens (F := UltraPower Q.F late)).2 ⟨.mk late (q a), mem_range_self a, _, mem_image_of_mem _ m, by rw [Variety.ev_mk, Variety.oddEmbedding_mk, ← map_mul]; rfl⟩)
    (by rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact ⟨_, ⟨z, m, rfl⟩, by simp only [Variety.map_oddEmbedding]; exact (Variety.oddEmbedding_mk _).symm⟩)),
    (tendsto_finsetSum .univ fun a _ => UltraPower.tendsto_rank late ((fun _ => 𝕋.ι (e a)) - q a)).eventually_le_const (u := δ) (by simpa only [map_sub] using! near)] with p h small
  obtain ⟨w, dvd, le⟩ := exists_common_dvd (K := M.X.F) .univ fun a => 𝕋.ι (e a) - q a p
  refine h.imp fun N => .imp_right fun h => h.mono fun i h => ((close_of_dvd (y := ev (ev w)) fun _ m => ?_).trans
    (close_mono le_rfl (by rw [image_image, image_image]) h)).weaken (δ' := δ + δ) (by simpa using le.trans small) (zero_add _).le
  obtain ⟨_, ⟨_, k, rfl⟩, b, mb, rfl⟩ := Variety.mem_tens.1 m
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨z, mz, rfl⟩, rfl⟩ := Variety.mem_tens.1 k
  exact ⟨_, subset_span (mul_mem_tens ⟨_, ⟨a, trivial, z, mz, rfl⟩, rfl⟩ mb), by
    simpa [sub_mul] using (map_dvd ev ((map_dvd ev (dvd a (by simp))).mul_right (od (𝕋.ι (z p))))).mul_right (od b)⟩

theorem exists_terms {U : Widths 𝓖} {H} {g : Set (Q.square mem).R} (f : g.Finite) (h : g ⊆ U.tot (Q.square mem) H) : ∃ X : Set (ℕ → 𝔼), X ⊆ U.sums 𝕩 (emb 𝔽 𝔼) H ∧ ∃ _ : X.Finite, 𝕋.lim '' X = g :=
  f.exists_subset_finite_image_eq fun _ m => by
    let φ : (ℕ → 𝔼) →+ (Q.square mem).R := ((UltraPower.mk late).comp (𝕋.ι.toRingHom.compLeft ℕ) : _ →+* UltraPower Q.F late).toAddMonoidHom
    exact U.tot_le (B := (U.sums 𝕩 (emb 𝔽 𝔼) H).map φ) (fun a x b y => ⟨_, AddSubgroup.subset_closure ⟨a, x, b, y, rfl⟩,
      congrArg (UltraPower.mk late) (funext fun p => (map_mul 𝕋.ι ..).trans (congrArg₂ _ (𝕋.fixed (a p)).1 (𝕋.fixed (b p)).2).symm)⟩) (h m)

include 𝕋 in
theorem hasLayers (W : Measured (Q.square mem)) : ∃ P, IsPolytope P ∧ ∀ ν > (0 : ℚ), ∃ B, 𝓖.factor.monos.Below B (points ((ν : ℝ) • P)) ∧ ∃ 𝒯 : Set _, 𝒯.Countable ∧
    ∀ ⦃T : Heights W⦄ ⦃U : Widths 𝓖⦄ ⦃β 𝔻 F₀⦄, (T.contacts β).MonomialsGenerate → (∀ H, T.tot H ≤ U.tot _ H) →
      (∀ a ∈ F₀, ∀ δ > 0, ∃ q : UltraPower Q.F late, q ∈ W.fractions ∧ ‖UltraPower.diag late (𝕋.ι (𝕩 a)) - q‖ ≤ δ) →
      (∀ ε > 0, ∃ H, ∀ s : Finset 𝔽, ↑s ⊆ F₀ → ∃ k h, (∀ j, h j ∈ 𝔻) ∧ T.HasFlag β ε H s k h) → U.HasLayers β 𝔻 F₀ B 𝒯 := by
  refine 𝕋.exists_frames.imp fun P => .imp_right fun h ν p => (h ν p).imp fun B => .imp_right fun ⟨C, pC, 𝒯, count, frames⟩ => ⟨𝒯, count, fun T U β 𝔻 F₀ trades tot ratio flags => ?_⟩
  obtain ⟨t, ⟨lower, pt⟩, two⟩ := (((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually ((Heights.eventually_flag trades).and (eventually_gt_atTop 0))).and (eventually_ge_atTop 2)).exists
  have pv := M.X.tower.v_pos
  obtain ⟨μ, whole, pμ⟩ := ((eventually_ge_atTop (W.room.len t + 1)).and (eventually_gt_atTop 0)).exists
  refine ⟨2 * C / M.X.tower.v * μ + 1, by positivity, fun ε pε => ?_⟩
  obtain ⟨H, flags⟩ := flags (ε * M.X.tower.v / (8 * C)) (by positivity)
  refine ⟨|H|, fun s sub => (flags s sub).imp fun k => .imp fun h => .imp_right fun flag δ pδ u inside => ?_⟩
  obtain ⟨θ, pθ, small⟩ := Room.exists_small (f := fun θ => max (max (14 * θ) ((3 * C + 1) * θ)) (k * ((3 * C + 1) * θ))) (lt_min (lt_min pδ one_pos) (half_pos pε))
  simp only [max_lt_iff, lt_min_iff] at small
  obtain ⟨g, q, r, first, faint, sum, total, step⟩ := lower flag (by positivity) (θ / (s.card + 1)) (by positivity)
  have le : θ / (s.card + 1) ≤ θ := div_le_self pθ.le (by simp)
  obtain ⟨X, zero, terms⟩ : ∃ X : ℕ → Set (ℕ → 𝔼), X 0 = 1 ∧ ∀ j, X j ⊆ U.sums 𝕩 (emb 𝔽 𝔼) |H| ∧ (X j).Finite ∧ 𝕋.lim '' X j = g j := by
    choose X a b c using fun j => 𝕋.exists_terms mem (step j).1 ((step j).2.1.trans ((T.tot.mono (le_abs_self H)).trans (tot _)))
    exact ⟨(·.casesOn 1 (X ·.succ)), rfl, (·.casesOn ⟨one_subset.2 (AddSubgroup.subset_closure ⟨1, U.one (abs_nonneg _), 1, U.one (abs_nonneg _), by simp; rfl⟩), finite_one,
      by rw [first]; simp [lim, ← Pi.one_def]; rfl⟩ fun _ => ⟨a _, b _, c _⟩)⟩
  choose sums fin eq using terms
  obtain rfl := funext eq
  have plain {j z} (m : z ∈ X j) (p) := Widths.sums_simple (sums j m) p
  refine ⟨X, fun j => 2 * C / M.X.tower.v * r j + (3 * C + 1) * θ, zero, ?_, fun j => ⟨fin j, sums j⟩, ?_⟩
  · grw [Finset.sum_add_distrib, ← Finset.mul_sum, sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, small.2.2]; exact le_of_eq (by field_simp; ring)
  have share {u : Finset 𝔽} {f : u → ℝ} (l : ∀ a, f a ≤ θ / (u.card + 1)) : ∑ a, f a < θ := (Finset.sum_le_card_nsmul _ _ _ fun a _ => l a).trans_lt <| by
    rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_div_assoc, div_lt_iff₀' u.card.cast_add_one_pos]; exact mul_lt_mul_of_pos_right (lt_add_one _) pθ
  have close (j) : ∑ a : s, ‖UltraPower.diag late (𝕋.ι (𝕩 a - emb 𝔽 𝔼 (translate (h j)⁻¹ a))) - (show UltraPower Q.F late from q j a)‖ < θ :=
    share fun a => by rw [map_sub 𝕋.ι, ← (𝕋.fixed _).1, ← (𝕋.fixed _).2]; exact (step j).2.2.1 a
  choose v mv nv using fun a : u => ratio a (inside a.2) (θ / (u.card + 1)) (div_pos pθ u.card.cast_add_one_pos)
  replace nv (_ : Unit) := share nv
  have := (fin k).fintype
  filter_upwards [faint.2 (a := fun (z : X k) p => 𝕋.ι (z.1 p)) (fun z p => 𝕋.plain_eq.ge ⟨_, simple_poly (plain z.2 p), rfl⟩) (fun z => ⟨z, z.2, rfl⟩) (δ := δ) (by linarith),
    𝕋.eventually_letters mem (e := fun _ : Unit => 1) (q := fun _ => 1) ((finite_le_nat k).biUnion fun j _ => fin j) finite_empty pθ
      (by simpa only [map_one, sub_self, norm_zero, Finset.sum_const_zero])
      (total.mono le whole (by rw [range_const, singleton_one, Variety.one_tens, image_iUnion₂ 𝕋.lim]; rfl) (empty_subset _)),
    (finite_lt_nat k).eventually_all.2 fun j _ => (𝕋.eventually_letters mem (fin j) (fin j) pθ (nv ()) ((step j).2.2.2.1 _ (range_subset_iff.2 mv) (finite_range _) _
      (lt_min pθ (show 0 < θ * M.X.tower.v / (2 * C) by positivity)) |>.mono inf_le_left inf_le_right le_rfl le_rfl)).and (𝕋.eventually_letters mem (fin j) ((finite_Ioc j k).biUnion fun j _ => fin j) pθ (close j)
        ((step j).2.2.2.2.mono le le_rfl le_rfl (by rw [image_iUnion₂ 𝕋.lim])))] with p low ⟨N, x, all⟩ steps
  choose! N₁ x₁ a₁ using fun j m => (steps j m).1
  choose! N₂ x₂ a₂ using fun j m => (steps j m).2
  refine ⟨𝕋.isSlight ((fin k).image _) (image_subset_iff.2 fun _ m => plain m p) (Low.mono low (by norm_num) le_rfl (by rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact ⟨⟨z, m⟩, rfl⟩)), fun η pη => ?_⟩
  obtain ⟨i, frames, all, steps⟩ := ((frames t two _ (lt_min pη (add_pos pθ pθ)) _ inf_le_right).and
    (all.and ((finite_lt_nat k).eventually_all.2 fun j m => (a₁ j m).and (a₂ j m)))).exists
  refine frames.mono fun m ⟨κ, Y, has, frame⟩ => ?_
  have finite (j) := finite_tens (finite_range fun a : s => 𝕩 a - emb 𝔽 𝔼 (translate (h j)⁻¹ a)) ((fin j).image (· p))
  have union := (finite_le_nat k).biUnion fun j _ => fin j
  obtain ⟨ω, all, steps⟩ := ((frame (finite_tens (finite_range _) (union.image _)) all).and
    ((finite_lt_nat k).eventually_all.2 fun j m => (frame (finite_tens (finite_range _) ((fin j).image _)) (steps j m).1).and (frame (finite j) (steps j m).2))).exists
  have pκ := (has ω).2.1
  have out {N X Z r r'} (low : Low Q.pair β 2 (2 * θ) (𝕋.ι '' N)) (h : Spans 𝕩 N X Z (6 * (θ + θ)) (C * (2 * r / M.X.tower.v + θ + (θ + θ)) * κ) (Y ω)) (f : X.Finite)
      (x : X ⊆ simple L n) (z : Z ⊆ simple L n) (l : 2 * C / M.X.tower.v * r + 3 * C * θ < r') : Certified β δ (r' * κ) X Z (Y ω) := by
    convert 𝕋.certified f (has ω).1 x z (mul_pos (sub_pos.2 l) pκ) (low.mono le_rfl (ε' := δ - 6 * (θ + θ)) (by linarith) le_rfl) h using 1 <;> ring
  have odd (J : Set ℕ) : (od <| · p) '' ⋃ j ∈ J, X j ⊆ simple L n := image_subset_iff.2 (iUnion₂_subset fun _ _ _ m => od_mem_simple (plain m p))
  rw [range_const, singleton_one, Variety.one_tens, image_image, image_empty] at all
  refine ⟨κ, _, (has ω).mono inf_le_left, out x all (union.image _) (odd _) (empty_subset _) (by linarith), fun j m => ?_⟩
  have row := tens_simple (letters_simple s (h j)) (Z := (fun z : ℕ → 𝔼 => z p) '' X j) (by rintro _ ⟨z, m, rfl⟩; exact plain m p)
  rw [letters, image_eq_range _ (s : Set 𝔽)] at row ⊢
  rw [image_eq_range _ (u : Set 𝔽)]
  exact ⟨out (x₁ j m) (steps j m).1 (finite_tens (finite_range _) ((fin j).image _))
    (tens_simple (range_subset_iff.2 fun _ => subset_span (mem_range_self _)) (by rintro _ ⟨z, m, rfl⟩; exact plain m p)) (by simpa only [biUnion_singleton] using odd {j}) (lt_of_eq_of_lt (by field_simp; ring) small.1.1.1.2),
    out (x₂ j m) (steps j m).2 (finite j) row (odd _) (by linarith)⟩

end Torus

variable (L n) in
open Equation in
theorem exists_square : ∃ G ⊆ (special n : Set (GL (Fin n) 𝔸)), G.Countable ∧ ∀ (𝔾 : Subgroup (GL (Fin n) 𝔸)) [Countable 𝔾], 𝔾 ≤ special n → G ⊆ 𝔾 → ∀ 𝓖 : Setting L n, Suits 𝓖 𝔾 →
    ∀ T : Set (Grand.Test (Fin n) ℝ), T.Countable → ∃ (V : Submodule ℚ (Grand.Test (Fin n) ℝ)) (stable : _) (A : _) (M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A) (Q : HodgeSquare M) (γ : ℕ → V) (mem : ∀ i, (γ i).1 ∈ thetas n),
      T ⊆ V ∧ Q.IsGenerated ∧ Powers.Generates (Op (ground 𝓖).k.lin) A ∧ Skoda.Facts (Q.square mem) 𝓖 (Op (ground 𝓖).k.lin) ∧ (Q.square mem).HasMonomials := by
  have two : 2 ≤ frank n := Bridge.two_le
  have z := Nat.one_ne_zero
  obtain ⟨G, count, sub, halves⟩ := Equation.exists_halves two
  refine ⟨_, Set.image_mono sub, count.image (resGL n), fun 𝔾 _ le all 𝓖 suits T t₁ => ?_⟩
  obtain ⟨φ₀, m₀, T₂, t₂, interior⟩ := exists_interior 𝓖
  obtain ⟨T₃, t₃, rows⟩ := exists_rows two z fun _ => (Size.mixed z m₀).lower
  have t₄ : (⋃ Φ ∈ criterion n, Exponent.val '' Φ).Countable :=
    have h := (exists_generic_criterion n).choose_spec; h.1.biUnion fun Φ m => (h.2.1 Φ m).1.countable.image _
  obtain ⟨A, cA, gen⟩ := (ground 𝓖).exists_generates 𝓖
  obtain ⟨V, stable, l, ⟨M⟩⟩ := exists_hodgeModel two (ground 𝓖) (le.trans special_le) (fun g m => absDet_special g (le m)) (fun g m => fixes_special g (le m)) suits
    (t₁.union <| t₂.union <| t₃.union <| t₄.union <| (Set.countable_range (mixed 1 · φ₀)).union (countable_majorants n)) cA
  simp only [Set.union_subset_iff] at l
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
  obtain ⟨Q, generated⟩ := exists_isGenerated M le
  obtain ⟨γ, eq⟩ : ∃ γ : ℕ → V, ∀ i, (γ i).1 = mixed 1 i φ₀ := ⟨fun i => ⟨_, l₅ ⟨i, rfl⟩⟩, fun _ => rfl⟩
  have mem (i) : (γ i).1 ∈ thetas n := eq i ▸ mixed_mem z m₀
  have facts := Q.facts mem gen (interior V l₂ γ fun i => ⟨_, gamma_mem z, eq i⟩)
  exact ⟨V, stable, A, M, Q, γ, mem, l₁, generated, gen, facts, hasMonomials_of_modular Q mem (rows V l₃) (Q.isModular mem z m₀ eq) facts
    ((Q.isTrue mem z m₀ eq le (halves 𝔾 (fun g m => all ⟨g, m, rfl⟩) (Size.mixed z m₀)) (fun Φ m ψ k => l₄ (Set.mem_biUnion m ⟨ψ, k, rfl⟩))
      (Q.seesRemote mem l₆)).isHodge facts).generic⟩

variable (L n) in
theorem exists_layers : ∃ G ⊆ (special n : Set (GL (Fin n) 𝔸)), G.Countable ∧ ∀ (𝔾 : Subgroup (GL (Fin n) 𝔸)) [Countable 𝔾], 𝔾 ≤ special n → G ⊆ 𝔾 → ∀ 𝓖 : Grand.Setting L n,
    Suits 𝓖 𝔾 → Layered 𝓖 := by
  refine (exists_square L n).imp fun G => .imp_right (.imp_right fun h 𝔾 _ le all 𝓖 suits => ?_)
  obtain ⟨V, _, _, M, Q, γ, mem, -, gen, -, facts, mono⟩ := h 𝔾 le all 𝓖 suits ∅ countable_empty
  obtain ⟨⟨𝕋⟩, ⟨W⟩⟩ := And.intro (nonempty_torus gen) (nonempty_measured Q mem)
  obtain ⟨P, p, layers⟩ := 𝕋.hasLayers mem W
  obtain ⟨R, q, z, big, sec⟩ := facts.polytope
  choose! B below 𝒯 few layers using layers
  refine ⟨P, R, B, 𝒯, p, q, below, few, fun I l _ U secs => ?_⟩
  obtain ⟨T, ratios, tot⟩ := exists_heights (W := W) facts (sameConstants Q) q z big (fun a m => by
    obtain ⟨a, k, rfl⟩ := 𝕋.plain_eq.le m
    refine map_mem_closure (f := fun r : 𝔼 × 𝔼 => 𝕋.ι r.1) (by fun_prop) (mem_closure_polys 𝓖 (X := 𝕩) (Y := emb 𝔽 𝔼) (z := (poly 𝕩).subtype)
      (same_const SquareField.isSquare.same) (fun _ => ⟨rfl, rfl⟩) ⟨a, k⟩) ?_
    rintro _ ⟨ι, _, a, b, rfl⟩
    exact mem_of_eq_of_mem (map_sum 𝕋.ι ..) (AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.subset_closure
      ⟨a i, b i, (congrArg₂ _ (𝕋.fixed _).1 (𝕋.fixed _).2).trans (map_mul ..).symm⟩)) U fun t p c b => ⟨sec t p c b, secs t p c b⟩
  filter_upwards [ratios.eventually_monomialsGenerate mono, ratios.hasFlag mono] with β trades flags compact ne 𝔻 F₀ dense count ν pν
  filter_upwards [trades, flags compact ne dense count, (eventually_countable_ball count).2 fun a _ => ratios fun _ : Unit => 𝕋.plain_eq.ge ⟨_, True.x_mem 𝕩 a, rfl⟩] with i x y ratio
  refine layers ν pν x (tot i) (fun a m δ p => ?_) y
  obtain ⟨H, σ, -, ⟨τ, poly, inv⟩, h⟩ := ratio a m δ p
  obtain ⟨-, q, k, l⟩ := h ()
  exact ⟨q * τ, mul_mem (((T i).contacts β).tot_poly k) poly, by simpa only [sub_mul, mul_assoc, mul_eq_one_comm.1 inv, mul_one] using! (rank_mul_le_left _ τ).trans l⟩

end FormsAsCovers.Summit.Diagonal.Layers
