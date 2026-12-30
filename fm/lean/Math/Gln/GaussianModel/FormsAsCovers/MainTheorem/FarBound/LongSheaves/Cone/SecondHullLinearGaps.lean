import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.LengthContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.SecondAveragingBlocks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ApproximatePresentations

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open Filter Topology QuaternionForms Diagonal.LatticeTranslates
open Second (native cover TendsToZero IsBaseLattice HasRoom)
open Double (Settled fades_trans limitRow)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open Grand.Limit (Divisors IsConvex)
open scoped NNReal ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {l : Filter I} {A : I → Diagonal.Native X} (M : ∀ i, (A i).Limit) {V : ∀ i, (A i).Sub}

theorem settled_deep {D : I → P → ℝ} {m : ℝ≥0} (cv : ∀ i, IsConvex (D i)) (deep : ∀ E ∈ B.cone, 0 ≤ E ∧ ∀ x > (0 : ℝ), ∀ᶠ i in l, E ≤ x • D i)
    (size : ∀ᶠ i in l, 𝔤 ((M i).hull (V i) (D i + D i)) ⊥ ≤ m) : Settled B l M fun i => (M i).hull (V i) (D i) := by
  have small {E} (k : E ∈ B.cone) : ∀ᶠ i in l, 𝔤 ((M i).hull (V i) (D i + E)) ⊥ ≤ m := (size.and ((deep E k).2 1 one_pos)).mono fun _ h =>
    (Gauge.mono_left _ (spanned_mono (add_le_add le_rfl (h.2.trans_eq (one_smul ..))))).trans h.1
  refine ⟨fun i c => spanned_keeps (by rw [sub_self]; exact Diagonal.wild_const c), ⟨m, by simpa using small (zero_mem _)⟩, fun {E} k =>
    ⟨fun i => (M i).hull (V i) (D i + E), ENNReal.tendsto_nhds_zero.2 fun ε pos => ?_, fun _ _ m => spanned_keeps (by rwa [add_sub_cancel_left])⟩⟩
  have lim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 * d : ℝ))) (.inr (ENNReal.coe_ne_top (r := m)))
  obtain ⟨x, x0, le⟩ := (lim.eventually_le_const (by simpa using pos)).exists_gt
  filter_upwards [small k, (deep E k).2 x x0] with i a b using (Slow.spanned_gap (M i) (cv i) x0 ⟨le_add_of_nonneg_right (deep E k).1, add_le_add le_rfl b⟩ a).trans le

variable {wide β F₀} {κ : Diagonal.Kernel B wide β F₀} {t a α θ C : ℝ} (f : Subquotient₃.ScaledKernel κ t) (H : P → ℝ) (E : I → P → ℝ)

theorem cover_le {A : Diagonal.MatrixSequenceModule X} {D U W} (l : U ≤ W) : cover f A D U ≤ cover f A D W := (f.scene A).T.prod_mono le_rfl l

variable (l V) in
structure Roots : Prop where
  exchange_hypotheses : Far.Supply.KernelExchangeHypotheses f
  convex : IsConvex H
  large : Diagonal.IsLarge H
  mem (i : I) : E i ∈ B.cone
  deep : ∀ D ∈ B.cone, ∀ x > (0 : ℝ), ∀ᶠ i in l, D ≤ x • E i
  bounded (C : ℝ) : ∃ m : ℝ≥0, ∀ᶠ i in l, 𝔤 ((M i).hull (V i) (C • (H + E i))) ⊥ ≤ m

namespace Roots
variable {M f H E} (k : Roots (l := l) (V := V) M f H E) {F : I → P → ℝ} (L : ∀ i, (native f (M i).host).Limit)
include k

theorem mono {U} (le : U ≤ V) : Roots (l := l) (V := U) M f H E :=
  { k with bounded C := (k.bounded C).imp fun _ h => h.mono fun i => (Gauge.mono_left _ ((M i).hull_mono (le i))).trans }

theorem bed (pos : 0 < θ) (base : ∀ i, F i ∈ B.cone ∧ F i ≤ C • (H + E i)) : IsBaseLattice (A := (M · |>.host)) H l f fun i => (M i).hull (V i) (θ • (H + E i) + F i) := by
  obtain ⟨⟨m, size⟩, ⟨_, spans⟩, _⟩ := And.intro (k.bounded (2 * (θ + C))) (And.intro k.exchange_hypotheses.spans k.exchange_hypotheses.deep)
  have h := settled_deep M (B := B) (V := V) (fun i => isConvex_add₂ (isConvex_smul (isConvex_add₂ k.convex (B.convex (k.mem i))) θ) (B.convex (base i).1))
    (fun D m => ⟨k.exchange_hypotheses.nonneg m, fun x x0 => (k.deep D m _ (mul_pos x0 pos)).mono fun i h => h.trans <| by
      grw [mul_smul, ← k.exchange_hypotheses.nonneg (base i).1, ← k.large.nonneg, zero_add, add_zero]⟩)
    (size.mono fun i => (Gauge.mono_left _ (spanned_mono (by grw [(base i).2]; exact le_of_eq (by module)))).trans)
  exact ⟨k.exchange_hypotheses.pos, k.convex, k.large, k.exchange_hypotheses.shares, k.exchange_hypotheses.nonneg, h.full, h.block_isDeepInProduct spans f⟩

theorem first (pos : 0 < θ) : IsBaseLattice (A := (M · |>.host)) H l f fun i => (M i).hull (V i) (θ • (H + E i)) := by simpa using k.bed (F := 0) (C := 0) pos fun _ => ⟨zero_mem _, by simp⟩

theorem trade {b : I → P → ℝ} {Z} (bed : IsBaseLattice (A := (M · |>.host)) H l f Z) (eq : ∀ i, (M i).hull (V i) (b i + F i) = Z i) (room : ∀ i, HasRoom (b i) H) (base : ∀ i, F i ∈ B.cone)
    (α0 : 0 < α) (a0 : 0 ≤ a) {D} (sum : t • α • H + t • a • H = D) : letI Y i := (L i).hull (cover f (M i).host (t • α • H) ((M i).hull (V i) (b i))) (a • H + F i)
    (TendsToZero l fun i => 𝔤 (Y i) (limitRow D Z L i)) ∧ TendsToZero l fun i => 𝔤 (limitRow D Z L i) (Y i) := by
  obtain ⟨rfl, rfl⟩ := And.intro (funext eq) sum
  have t0 := k.exchange_hypotheses.pos; have start : HasRoom (t • α • H) H := (Second.hasRoom α0).smul t0; have later := Double.hasRoom_add_smul bed start a0
  have swap {D} (r : HasRoom D H) := Second.tendsToZero_trade (f := f) (W := fun i => (M i).hull (V i)) k.convex k.large r (fun i => by simpa using Second.isHull (M i) (V i) 0 .zero)
    k.exchange_hypotheses.shares t0 room (fun i => ⟨base i, k.exchange_hypotheses.nonneg (base i)⟩) bed.deep
  have finite : ∀ᶠ i in l, Second.IsFinite (A := (M i).host) f ((M i).hull (V i) (b i)) := bed.finite.mono fun i h _ cv => ne_top_of_le_ne_top (h cv)
    (Gauge.mono_left _ (cover_le f (A := (M i).host) (spanned_mono (le_add_of_nonneg_right (k.exchange_hypotheses.nonneg (base i))))))
  have cv i := isConvex_add₂ (isConvex_smul k.convex a) (B.convex (base i)); have up i := add_nonneg (smul_nonneg a0 k.large.nonneg) (k.exchange_hypotheses.nonneg (base i))
  constructor
  · refine Double.fades_limitRow_of_higher_rows L bed later (zero_mem _) fun θ θ0 => tendsto_nhds_bot_mono (swap (later.add (isConvex_smul k.convex θ))).1 (finite.mono fun i fin => ?_)
    have null := fin.hull_le (L i) t0.le (start.convex k.convex) (cv i) (isConvex_smul k.convex (θ / t)) (up i) (Second.large_smul (div_pos θ0 t0) k.large)
    rw [show t • α • H + t • (a • H + F i + (θ / t) • H) = t • α • H + t • a • H + θ • H + t • F i by match_scalars <;> field_simp; ring] at null
    simp only [limitRow, smul_zero, add_zero]; exact (Gauge.triangle ..).trans (add_le_of_nonpos_of_le null.le ((L i).tends.gauge ..))
  refine tendsto_nhds_bot_mono (swap later).2 (finite.mono fun i fin => ?_)
  have null := fin.le_hull t0 k.convex k.large (Second.hasRoom α0) (L i) (cv i) (up i)
  rw [smul_add, ← add_assoc] at null; exact (Gauge.triangle ..).trans (add_le_of_le_of_nonpos ((L i).tends.gauge ..) null.le)

variable (α θ V H E) in
omit k in
abbrev hull (i) (D : P → ℝ) : (L i).host.Sub := (L i).hull (cover f (M i).host (t • α • H) ((M i).hull (V i) (θ • (H + E i)))) D

local notation "𝐘" => hull (α := α) (θ := θ) (V := V) (H := H) (E := E) L

theorem secondHull_twist_settled (α0 : 0 < α) (pos : 0 < θ) (a0 : 0 ≤ a) (base : ∀ i, F i ∈ B.cone ∧ F i ≤ C • (H + E i)) : Settled B l L fun i => 𝐘 i (a • H + F i) := by
  have bed := k.bed pos base; have start : HasRoom (t • α • H) H := (Second.hasRoom α0).smul k.exchange_hypotheses.pos; have later := Double.hasRoom_add_smul bed start a0
  have room i : HasRoom (θ • (H + E i)) H := smul_add θ H _ ▸ (Second.hasRoom pos).add (isConvex_smul (B.convex (k.mem i)) θ)
  obtain ⟨up, down⟩ := k.trade L bed (fun _ => rfl) room (base · |>.1) α0 a0 rfl
  obtain ⟨m, size⟩ := (Double.settled_row L bed later).bounded
  refine ⟨fun i c => spanned_keeps (by rw [sub_self]; exact Diagonal.wild_const c), ⟨_, ((Tendsto.eventually_le_const one_pos up).and size).mono fun _ h => via (e := 1) h.1 h.2⟩,
    fun {D} mem => ⟨fun i => 𝐘 i (a • H + (F i + D)), fades_trans ?_ down, fun _ _ m => spanned_keeps (Model.Over.wideSec_mono (le_of_eq (by module)) m)⟩⟩
  obtain ⟨⟨m, size⟩, ⟨_, spans⟩, _⟩ := And.intro (k.bounded (2 * (θ + C + 1))) (And.intro k.exchange_hypotheses.spans k.exchange_hypotheses.deep)
  have key {D} (mem : D ∈ B.cone) := settled_deep M (B := B) (V := V) (fun i => isConvex_add₂ ((room i).convex k.convex) (B.convex (add_mem (base i).1 mem)))
    (fun G m => ⟨k.exchange_hypotheses.nonneg m, fun x x0 => (k.deep G m _ (mul_pos x0 pos)).mono fun i h => h.trans <| by
      grw [mul_smul, ← k.exchange_hypotheses.nonneg (add_mem (base i).1 mem), ← k.large.nonneg, zero_add, add_zero]⟩)
    ((size.and (k.deep D mem 1 one_pos)).mono fun i h => (Gauge.mono_left _ (spanned_mono (by
      grw [(base i).2, h.2.trans (le_add_of_nonneg_left k.large.nonneg)]; exact le_of_eq (by module)))).trans h.1)
  have more : IsBaseLattice H l f _ := { bed with full := (key mem).full, deep := (key mem).block_isDeepInProduct spans f }
  refine fades_trans (k.trade L more (fun _ => rfl) room (fun i => add_mem (base i).1 mem) α0 a0 rfl).1 (Double.fades_rows L bed later more (ENNReal.tendsto_nhds_zero.2 fun ε ε0 => ?_))
  obtain ⟨m, small⟩ := (key mem).bounded
  have lim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 * d : ℝ))) (.inr (ENNReal.coe_ne_top (r := m)))
  obtain ⟨x, x0, le⟩ := (lim.eventually_le_const (by simpa using ε0)).exists_gt
  filter_upwards [small, k.deep D mem _ (mul_pos x0 pos)] with i a b
  refine (Slow.spanned_gap (M i) (isConvex_add₂ ((room i).convex k.convex) (B.convex (base i).1)) x0 ?_ a).trans le
  rw [← add_assoc]; exact ⟨le_add_of_nonneg_right (k.exchange_hypotheses.nonneg mem), add_le_add le_rfl (b.trans (by grw [mul_smul, ← k.exchange_hypotheses.nonneg (base i).1, ← k.large.nonneg, zero_add, add_zero]))⟩

theorem exists_rows (S : Diagonal.Scales J B H l) (eq : (S.E · |>.1) = E) (two : 2 ≤ α) (narrow : θ ∈ Set.Ioc 0 1) (τ : ℝ) :
    ∃ m ω, Tendsto ω (𝓝 0) (𝓝 0) ∧ (S.limit L).Rows wide τ m ω (Subquotient₃.family (S.limit L) 𝐘 0) := by
  obtain ⟨⟨pos, one⟩, _, spans⟩ := And.intro narrow k.exchange_hypotheses.spans
  have base {x : ℝ} (p : 0 ≤ x) i : x • E i ∈ B.cone ∧ x • E i ≤ x • (H + E i) := ⟨B.cone.smul_mem p (k.mem i), smul_le_smul_of_nonneg_left (le_add_of_nonneg_left k.large.nonneg) p⟩
  obtain ⟨m, size⟩ := (k.secondHull_twist_settled L (two_pos.trans_le two) pos (abs_nonneg (τ + 1)) (base (abs_nonneg (τ + 1)))).bounded
  replace size {x y : ℝ} (p : x ≤ τ + 1) (q : y ≤ τ + 1) := size.mono fun i => (Gauge.mono_left (X := 𝐘 i (x • H + y • E i)) 𝔤 (spanned_mono
    (add_le_add (smul_le_smul_of_nonneg_right (p.trans (le_abs_self _)) k.large.nonneg) (smul_le_smul_of_nonneg_right (q.trans (le_abs_self _)) (k.exchange_hypotheses.nonneg (k.mem i)))))).trans
  let W (x y : ℝ) i := (L i).hull (cover f (M i).host (t • (1 : ℝ) • H) ((M i).hull (V i) (θ • H))) ((α - 1 + x) • H + (θ + y) • E i)
  have near {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : (TendsToZero l fun i => 𝔤 (𝐘 i (x • H + y • E i)) (W x y i)) ∧ TendsToZero l fun i => 𝔤 (W x y i) (𝐘 i (x • H + y • E i)) :=
    have a := k.trade L (k.bed pos (base q)) (fun _ => rfl) (fun i => smul_add θ H _ ▸ (Second.hasRoom pos).add (isConvex_smul (B.convex (k.mem i)) θ)) (base q · |>.1) (two_pos.trans_le two) p rfl
    have b := k.trade L (b := fun _ => θ • H) (a := α - 1 + x) (D := t • α • H + t • x • H) (k.bed pos (base q)) (fun i => congrArg _ (by module)) (fun _ => Second.hasRoom pos)
      (base (add_nonneg pos.le q) · |>.1) one_pos (by linarith) (by module)
    ⟨fades_trans a.1 b.2, fades_trans b.1 a.2⟩
  subst eq; have d1 : (1 : ℝ) ≤ d := mod_cast NeZero.one_le
  refine ⟨(1 + m) / θ + 1, (2 * d * ((1 + m) / θ + 1) * ·), (continuous_const_mul _).tendsto' _ _ (mul_zero _), ?_⟩
  refine spans.rows S k.large (L := L) (m := ⟨(1 + m) / θ + 1, by positivity⟩) (W := fun i a => hull (α := α) (θ := θ) (V := V) (H := H) (E := (S.E · |>.1)) L i (0 + (a.1 • H + a.2 • (S.E i).1)))
    (fun i a b s mem => spanned_keeps (Model.Over.wideSec_mono (le_of_eq (by module)) mem)) ((size le_rfl le_rfl).mono fun i h => ?_) fun a mem x x0 small => ?_
  · rw [zero_add]; refine h.trans (ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal ?_))
    change _ ≤ (1 + m : ℝ) / θ + 1; linarith [le_div_self (a := 1 + (m : ℝ)) (by positivity) pos one]
  obtain ⟨⟨⟨p : 0 ≤ a.1, q : 0 ≤ a.2⟩, u : a.1 ≤ τ, v : a.2 ≤ τ⟩, x1⟩ := And.intro mem (show x ≤ 1 by nlinarith)
  have later := near (add_nonneg p x0.le) (add_nonneg q x0.le); have ε0 := ENNReal.ofReal_pos.2 (mul_pos (one_pos.trans_le d1) x0)
  filter_upwards [Tendsto.eventually_le_const ε0 later.1, Tendsto.eventually_le_const ε0 (near p q).2, Tendsto.eventually_le_const one_pos later.2, size (add_le_add u x1) (add_le_add v x1)]
    with i first last close size
  have gap := Slow.spanned_gap (L i) (D := (α - 1 + a.1) • H + (θ + a.2) • (S.E i).1) (isConvex_add₂ (isConvex_smul k.convex _ (by linarith)) (isConvex_smul (B.convex (k.mem i)) _)) (div_pos x0 pos) ?_
    (via (e := 1) close size)
  · simp only [zero_add]
    refine (Gauge.triangle ..).trans ((add_le_add first ((Gauge.triangle ..).trans (add_le_add gap last))).trans_eq ?_)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> try positivity
    exact congrArg _ (show _ = 2 * d * ((1 + m : ℝ) / θ + 1) * x by push_cast; field_simp; ring)
  have key (y) (l : θ ≤ y) : x ≤ x / θ * y := by grw [← l, div_mul_cancel₀ _ pos.ne']
  constructor <;> intro z <;> have h : 0 ≤ H z := k.large.nonneg z <;> have e : 0 ≤ (S.E i).1 z := S.up i z <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exacts [by nlinarith only [h, e, x0], by nlinarith only [h, e, key (α - 1 + a.1) (by linarith), key (θ + a.2) (by linarith)]]

end Roots
end FormsAsCovers.Summit.Far.Wide
