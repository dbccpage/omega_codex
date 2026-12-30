import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.BranchExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.GoodPrimeNode
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PathsFromPointGeometry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.BoundedUnits

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Steady
open Grand Filter NumberField FormsAsCovers.Graph FormsAsCovers.Infinity.Pole
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Hecke (Good)
open Wild (orders)
attribute [-simp] Grand.Chain.val_apply
open Wild.Base (surface Pencils dot)
open Main (Given Choices)
open _root_.FormsAsCovers.Summit.Far.Boxes

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {N K : ℕ} [NeZero N] {ℓ : Good G.n N} {V : C.T.P → ℝ} {σ : P → C.T.P} {b : Far.Scales.Band P} {y θ : Exponent (base G.n)}
  (guides : Finset (Option ℝ))

variable (ℓ) in
def quick : Exponent (base G.n) := (exists_isFast ℓ).choose • Wild.fast ℓ

variable (ℓ y θ) in
def needs : Set (Exponent (base G.n)) := {y, θ, quick ℓ, (quick ℓ).exponentFieldMirror} ∪ (.range (legExp ℓ) ∪ guided ℓ guides)

theorem finite_needs : (needs ℓ y θ guides).Finite := .union (by simp) ((Set.finite_range _).union (finite_guided ℓ guides))

variable (ℓ y θ K) in
def curve (i : Bool × Bool × Bool) : Exponent (base G.n) := cond i.1 y θ + K • (cond i.2.1 (quick ℓ) 0 + cond i.2.2 (quick ℓ).exponentFieldMirror 0)

theorem isFast_quick : IsFast (quick ℓ) := (exists_isFast ℓ).choose_spec.2

theorem isLeast_curve {c : Chain (base G.n)} (f : c.IsFixed) (e) : IsLeast (.range fun i => c.val (curve K ℓ y θ (e, i))) (c.val (cond e y θ) - K * (c.z + c.mirror.z)) := by
  have low {φ z} (h : (c.val φ)⁻ = z) : IsLeast (.range fun a => c.val (cond a φ 0)) (-z) := by
    subst h
    exact ⟨(le_total (c.val φ) 0).elim (fun l => ⟨true, by simp [negPart_def, l]⟩) fun l => ⟨false, by simpa⟩, by rintro _ ⟨_ | _, rfl⟩ <;> simp [neg_le, negPart_def]⟩
  obtain ⟨⟨a, x⟩, u⟩ := low (isFast_quick (ℓ := ℓ) f)
  obtain ⟨⟨a', x'⟩, v⟩ := low (φ := (quick ℓ).exponentFieldMirror) (z := c.mirror.z) (by simpa [Chain.fieldMirror_val] using isFast_quick (ℓ := ℓ) f.isFixed_fieldMirror)
  simp only [curve, map_add, map_nsmul, nsmul_eq_mul] at x x' ⊢
  exact ⟨⟨(a, a'), by dsimp only; rw [x, x']; ring⟩, by rintro _ ⟨i, rfl⟩; linear_combination (K : ℝ) * (u ⟨i.1, rfl⟩ + v ⟨i.2, rfl⟩)⟩

theorem Strip.cut_mem {E : Type} [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} (T : Strip Ω) {S : AddSubgroup Ω} (y : T.y ∈ S) (ξ : T.ξ ∈ S) (u : ∀ i, T.u i ∈ S) (j) :
    ∀ i, T.cut j i ∈ S
  | .inl false => y | .inl true => add_mem y (nsmul_mem ξ _) | .inr i => sub_mem (nsmul_mem (u i) 2) y

def nowhere : Far.Scales.Point b := .finite 0 (Divisors.unit_mem (neg_mem (zero_mem _))) fun _ h => (lt_irrefl _ h).elim

namespace Course
variable (t : Course ℓ (C.pr · |>.det) V y θ K) {p : C.T.P}
include t

theorem covers (pos : 0 < V p) (i) : (C.pr p).det.val y ≤ (C.pr p).det.val (curve K ℓ y θ i) + (2 * K * (K + 1) : ℕ) * (C.pr p).det.z := by
  obtain ⟨x, slow⟩ := t.band p pos
  have w := mul_nonneg K.cast_nonneg (add_nonneg (C.pr p).det.z_nonneg (C.pr p).det.mirror.z_nonneg)
  replace slow := mul_le_mul_of_nonneg_left slow K.cast_nonneg
  obtain ⟨e, i⟩ := i
  have le := (isLeast_curve (K := K) (ℓ := ℓ) (y := y) (θ := θ) (C.pr p).det_fixed e).2 ⟨i, rfl⟩
  push_cast; cases e <;> simp only [cond] at le <;> linarith only [x, slow, w, le]

theorem on (h : ∀ i, 0 < (C.pr p).det.val (curve K ℓ y θ i)) : 0 < V p ∧ 0 < (C.pr p).det.val y ∧ (C.pr p).det.val y ≤ V p := by
  have pos (e) := let ⟨i, eq⟩ := (isLeast_curve (K := K) (ℓ := ℓ) (y := y) (θ := θ) (C.pr p).det_fixed e).1; sub_pos.1 ((h (e, i)).trans_eq eq)
  have le := t.inside p (pos false)
  have w := mul_nonneg K.cast_nonneg (add_nonneg (C.pr p).det.z_nonneg (C.pr p).det.mirror.z_nonneg)
  and_intros <;> linarith! only [pos true, le, w]

theorem legs (pos : 0 < V p) (quaternion : IsFinite (C.pr p).det ∨ IsQuaternion (C.pr p).det) {A M : ℝ} (fin : IsFinite (C.pr p).det → A ≤ 0)
    (pole : IsQuaternion (C.pr p).det → A ≤ M * ((C.pr p).det.z + (C.pr p).det.mirror.z)) : A ≤ |M| * (1 + K) * (C.pr p).det.z := by
  have := (C.pr p).det.z_nonneg; have := (C.pr p).det.mirror.z_nonneg
  exact quaternion.elim (fin · |>.trans (by positivity)) fun q => (pole q).trans <| (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)).trans <| by
    linear_combination |M| * (t.band p pos).2

theorem passes (e) : ∃ c : NNReal, ∀ p, (∀ i, 0 < (C.pr p).det.val (curve K ℓ y θ i)) → 0 < (C.pr p).det.val (quick ℓ) →
    min ((C.pr p).det.val y) ((C.pr p).det.val (quick ℓ)) ≤ c * (C.pr p).det.val (legExp ℓ e) := by
  obtain ⟨s, s0, eq⟩ : ∃ s > (0 : ℝ), ∀ c : Chain _, c.val (quick ℓ) = s * c.val (Wild.fast ℓ) := ⟨_, (exists_isFast ℓ).choose_spec.1, fun c => map_smul c.G _ (Wild.fast ℓ).val⟩
  simp only [eq]
  obtain _ | _ := e
  swap; · exact ⟨⟨s, s0.le⟩, fun _ _ _ => min_le_right ..⟩
  have step := GraphBandOrders.step_pos (v := ℓ.v)
  refine ⟨⟨(1 + s * Graph.step ℓ.v) * (K * (Graph.step ℓ.v)⁻¹), by positivity⟩, fun p on pos => ?_⟩
  obtain ⟨V0, -, le⟩ := t.on on
  replace pos := pos_of_mul_pos_right pos s0.le
  have zeros : (C.pr p).det.val (Wild.fast ℓ) = Graph.step ℓ.v * (C.pr p).det.zFin ℓ.v := by rw [(zeros_fast ℓ (C.pr p).det_fixed).1, mul_inv_cancel_left₀ step.ne', max_eq_left pos.le]
  have z0 := pos_of_mul_pos_right (zeros ▸ pos) step.le; have meet := t.meet p V0 z0
  rw [(zeros_fast ℓ (C.pr p).det_fixed.isFixed_fieldMirror).1, ← mul_assoc, Chain.fieldMirror_val] at meet
  rw [max_eq_left (le_of_lt (by simpa using pos_of_mul_pos_right ((lt_min V0 z0).trans_le meet) (by positivity)))] at meet
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left meet (by positivity)).trans_eq (mul_assoc ..).symm)
  rw [mul_min_of_nonneg _ _ (by positivity), zeros]
  exact min_le_min (le.trans (le_mul_of_one_le_left V0.le (le_add_of_nonneg_right (by positivity)))) (by linarith only [z0])

set_option maxHeartbeats 3000000 in
theorem exists_strip_path (quaternion : ∀ p, 0 < V p → IsFinite (C.pr p).det ∨ IsQuaternion (C.pr p).det)
    (tamed : Boxes.IsTamed C.T.bases.K' (C.pr · |>.det) {p | IsQuaternion (C.pr p).det ∧ 0 < V p}) (chains : IsChains fun p => (C.pr (σ p)).det) 
    (eq : b.z = C.fast ∘ σ ∧ b.V = V ∘ σ) {A : C.chained.counted.Atlas} {small} (Y : A.model.Over) {ord : reached A →+ P → ℝ}
    (same : ∀ φ : smalls A small, ord (ofSmall φ).1 = orders (fun p => (C.pr (σ p)).det) φ) (needs : needs ℓ y θ guides ⊆ smalls A small)
    (onto : ∀ p, ∃ q, ∀ φ, ord φ q = (torusOf A).ord φ p) :
    ∃ (r : Line.PrimeToPointPath Y (small.V.comap (reached A).subtype) ord (torusOf A).ord (cond · nowhere (reference ℓ chains eq.1)))
      (ν : r.Node ℓ (C.pr <| σ ·) guides) (T : Strip _)
      (B : Foot T (torusOf A)), Leads ν B ∧ r.wide false = whole ℓ (fun p => (C.pr (σ p)).det) ∧ (∀ j i, T.cut j i ∈ ofSmall.range) ∧ ord T.y = orders (fun p => (C.pr (σ p)).det) y ∧
        ∃ i, ord (T.u i) = orders (fun p => (C.pr (σ p)).det) θ := by
  classical
  have base := Wild.Base.isChains C.T C.target.square.full; have fixed p := (C.pr p).det_fixed; have two : Graph.base G.n = 2 := C.T.bases.two
  let c := Wild.Base.chain C.T C.target.square.full; let _ := (finite_guided ℓ guides).fintype
  let ψ : Bool ⊕ guided ℓ guides → _ := Sum.elim (legExp ℓ) Subtype.val
  have charts : ∀ i, ψ i ∈ smalls A small | .inl e => needs (.inr (.inl ⟨e, rfl⟩)) | .inr i => needs (.inr (.inr i.2))
  have regular (i p) (z : IsFinite (C.pr p).det) : 0 ≤ (C.pr p).det.val (ψ i) := by
    obtain e | ⟨φ, m⟩ := i
    · exact legExp_nonneg ℓ (fixed p) z e
    obtain ⟨_, -, φ, -, rfl⟩ := Set.mem_iUnion₂.1 m
    exact φ.2.2 ⟨fixed p, z⟩
  have layers s := (Wild.isLayered_witness (G := ℓ) s base).choose_spec
  obtain ⟨D, mild, big⟩ := Wild.exists_mild (c := c) ((Set.finite_range fun e => -orders c (legExp ℓ e)).union
    (guides.finite_toSet.image fun s => (Wild.isLayered_witness (G := ℓ) s base).choose)) (by
      rintro _ (⟨e, rfl⟩ | ⟨s, -, rfl⟩)
      exacts [⟨Divisors.unit_mem (neg_mem (base.unit _)), fun p z => neg_nonpos.2 (regular (.inl e) _ z), Wild.hasPole_legs (G := ℓ) (c := c) _ (by cases e <;> simp)⟩, (layers s).1])
  have under : ∀ i, -orders c (ψ i) ≤ D := by
    rintro (e | ⟨φ, m⟩)
    · exact big _ (.inl ⟨e, rfl⟩)
    obtain ⟨s, i, φ, k, rfl⟩ := Set.mem_iUnion₂.1 m
    exact ((layers s).2.1 φ k).trans (big _ (.inr ⟨s, i, rfl⟩))
  have mem {φ} (m : φ ∈ ({y, θ, quick ℓ, (quick ℓ).exponentFieldMirror} : Set _) := by simp) : φ ∈ smalls A small := needs (.inl m)
  have own : ∀ i, curve K ℓ y θ i ∈ smalls A small := fun ⟨a, b, c⟩ =>
    add_mem (by cases a <;> exact mem) (nsmul_mem (add_mem (by cases b; exacts [zero_mem _, mem]) (by cases c; exacts [zero_mem _, mem])) K)
  have val (φ : smalls A small) : (torusOf A).ord (ofSmall φ).1 = orders c φ := ord_exponent _
  let T : Strip (small.V.comap (reached A).subtype) := ⟨ofSmall ⟨y, mem⟩, ofSmall ⟨quick ℓ, mem⟩, (true, false, false), fun i => ofSmall ⟨_, own i⟩, 2 * K * (K + 1)⟩
  have dets := T.cut_mem (S := ofSmall.range) ⟨_, rfl⟩ ⟨_, rfl⟩ fun _ => ⟨_, rfl⟩
  have poles (p) : (-(torusOf A).ord T.ξ)⁺ p = (c p).z := by rw [val]; exact isFast_quick (fixed _)
  have cuts : T.Cuts ord b.V b.z := ⟨by rw [same, eq.1]; exact funext fun _ => (isFast_quick (fixed _)).symm, fun p => by
    simp only [T, same, eq.1, eq.2]; exact fun h => ⟨by simpa [curve] using! (t.on h).2.2, t.covers (t.on h).1⟩⟩
  obtain ⟨L, convex, fin, M, pole⟩ : (T.core (torusOf A).ord 0)⁻ ∈ Scales.capped c := by
    have each (φ : smalls A small) : |(torusOf A).ord (ofSmall φ).1| ∈ Scales.capped c := val φ ▸ capped_val two base φ
    refine Scales.capped_of_le (add_mem (each ⟨y, mem⟩) (nsmul_mem (sum_mem (t := .univ) fun i _ => each ⟨_, own i⟩) 2)) fun p _ => ?_
    have le (i) := (neg_le_abs _).trans (Finset.single_le_sum (f := fun i => |(torusOf A).ord (T.u i) p|) (by simp) (Finset.mem_univ i))
    have pos : 0 ≤ ∑ i, |(torusOf A).ord (T.u i) p| := by positivity
    rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, two_smul]
    change max (-T.core (torusOf A).ord 0 p) 0 ≤ |(torusOf A).ord T.y p| + (∑ i, |(torusOf A).ord (T.u i) p| + ∑ i, |(torusOf A).ord (T.u i) p|)
    rw [max_le_iff, neg_le, Strip.le_core, and_iff_left (by positivity)]
    exact ⟨by push_cast; linarith only [pos, neg_le_abs ((torusOf A).ord T.y p)],
      fun i => by linarith only [le i, le_abs_self ((torusOf A).ord T.y p)]⟩
  have slow := mem_reached.1 (charts (.inl false)).1; have first := mem_reached.1 (charts (.inl true)).1
  have old := Wild.Base.legs_over A ℓ Y slow first
  let π := old.wider mild.1 fun q => mild.2.1 _ q.2
  have above : π.Over (Wild.Base.finites c) := ⟨fun q => max_le (old.1 q) (mild.2.1 _ q.2), old.2⟩
  obtain ⟨O, round, flattens, M₁, both⟩ := tamed.exists_convex_flattening_majorant C.target.square.full C.regular
  let π' := above.wider (Divisors.sup_mem (Divisors.add_mem convex (Divisors.sup_mem (T.concave (torusOf A).unit 0) (Divisors.unit_mem (zero_mem _)))) round)
    fun q => max_le (fin _ q.2) ((both _).1 q.2)
  have large (i) : -orders c (ψ i) ≤ π'.A := le_sup_of_le_left (le_sup_of_le_right (under i))
  obtain ⟨M', old⟩ := Wild.le_of_mild two (Wild.sup_mild (Wild.Base.legs_mild Y slow first) mild)
  obtain ⟨s, s0, scale⟩ : ∃ s > (0 : ℝ), ∀ {P : Type} (c : P → Chain _), (orders c (quick ℓ))⁻ = s • (orders c (Wild.fast ℓ))⁻ := have s0 := (exists_isFast ℓ).choose_spec.1
    ⟨_, s0, fun c => funext fun p => (congrArg (max · 0) ((congrArg _ (map_smul (c p).G _ (Wild.fast ℓ).val)).trans (mul_neg ..).symm)).trans
      ((mul_max_of_nonneg _ _ s0.le).trans (congrArg _ (mul_zero _))).symm⟩
  have less {P : Type} (c : P → Chain _) : (orders c (quick ℓ))⁻ ≤ ⌈s⌉₊ • (orders c (Wild.fast ℓ))⁻ := by
    rw [scale, ← Nat.cast_smul_eq_nsmul ℝ]; exact smul_le_smul_of_nonneg_right (Nat.le_ceil s) (negPart_nonneg _)
  obtain ⟨B, chart⟩ : ∃ B : Foot T (torusOf A), B.A = π'.A := by
    obtain ⟨k, ⟨x₁, x₄⟩, x₂, x₃⟩ := (((eventually_ge_atTop T.K).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (|M₁| * (1 + K)))).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (|M'| * (1 + K))).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (|M| * (1 + K) + T.K)))).exists
    refine ⟨⟨rfl, (ofSmall ⟨_, charts (.inl false)⟩).1, ?_, _, π'.chart.1, sup_le (val ⟨_, charts (.inl false)⟩ ▸ large _) π'.chart.2, k, fun p h => ?_⟩, rfl⟩
    · rw [val, val]
      change 0 < dot π.u⁺ (orders c (quick ℓ))⁻
      rw [scale, map_smul]; exact mul_pos s0 (π.pos.trans_eq (area_eq π rfl))
    obtain ⟨on, pos, -⟩ := t.on (p := p.1) fun i => (h i).trans_eq (congrFun (val _) p)
    have le (i) : (torusOf A).ord T.y p ≤ (torusOf A).ord (T.u i) p + T.K * (c p).z := by rw [val, val]; exact t.covers on i
    replace pos : 0 < (torusOf A).ord T.y p := pos.trans_eq (congrFun (val ⟨y, mem⟩) p).symm
    have z := (c p).z_nonneg; have z' := mul_nonneg T.K.cast_nonneg z
    rw [poles]
    refine ⟨max_le ((t.legs on (quaternion _ on) (above.1 ⟨p, ·⟩) (old p)).trans (mul_le_mul_of_nonneg_right x₂ z))
      (max_le ?_ ((t.legs on (quaternion _ on) (both p).1 ((both p).2 ⟨·, on⟩)).trans (mul_le_mul_of_nonneg_right x₄ z))), fun i => by grw [le i, x₁]⟩
    grw [← x₃, add_mul]
    exact add_le_add (t.legs on (quaternion _ on) (fun z => le_of_add_le_of_nonneg_left (fin p z) (le_max_right ..)) (pole p))
      (max_le (neg_le.2 (Strip.le_core.2 ⟨by push_cast; linarith only [pos, z'], fun i => by linarith only [le i, h i]⟩)) z')
  have passes (e) : Passes T (torusOf A) (orders c (legExp ℓ e)) := (t.passes e).imp fun _ h p => by simp only [T, val]; exact h p.1
  have fast : (-(torusOf A).ord T.ξ)⁺ ≤ ⌈s⌉₊ • π'.A := by rw [val]; exact (less c).trans (nsmul_le_nsmul_right (sup_le (large (.inl true)) π'.chart.2) _)
  have holds {Λ} (l : B.K ≤ Λ) (pos) := B.holds Y l pos chart ⟨_, fast⟩ ⟨L, convex, le_sup_of_le_right le_sup_left⟩ ⟨(neg_neg (orders c _)).symm.subst (passes false), (neg_neg (orders c _)).symm.subst (passes true)⟩
  have poles (i) : -(torusOf A).ord (ofSmall ⟨_, charts i⟩).1 ≤ B.A := by rw [val, chart]; exact large i
  have leg : b.z ≤ ⌈s⌉₊ • (ord (ofSmall ⟨_, charts (.inl true)⟩).1)⁻ := by rw [cuts.fast, same ⟨_, charts _⟩, same ⟨quick ℓ, mem⟩]; exact less fun p => (C.pr (σ p)).det
  have covers (p) : 0 < b.V p → ∀ i, ord T.y p ≤ ord (T.u i) p + T.K * b.z p := by simp only [T, same, eq.1, eq.2]; exact t.covers
  have nil (e) : Passes T (torusOf A) ((torusOf A).ord (ofSmall ⟨_, charts (.inl e)⟩).1) := by rw [val]; exact passes e
  have allows := B.allows Y (j := B.K) (r := 2) le_rfl le_rfl
  have empty := B.holds_empty Y allows.le (holds allows.le allows.pos)
  have node : π'.Over (Wild.Base.finites c) := ⟨fun q => max_le (above.1 q) (max_le (fin _ q.2) ((both _).1 q.2)), above.2⟩
  have legs : π'.u = -orders c (Wild.fast ℓ).exponentFieldMirror ∧ π'.v = -orders c (Wild.fast ℓ) := ⟨rfl, rfl⟩
  have layered (s) (m : s ∈ guides) : (Wild.isLayered_witness (G := ℓ) s base).choose ≤ π'.A := le_sup_of_le_left (le_sup_of_le_right (big _ (.inr ⟨s, m, rfl⟩)))
  replace flattens : Boxes.Flattens B.A := flattens.mono (le_of_le_of_eq (le_sup_of_le_right le_sup_right) chart.symm)
  clear_value π'
  have zero := (torusOf A).ord.map_zero
  have none := (neg_eq_zero.2 zero).trans_le ((posPart_nonneg _).trans B.le)
  have fibre := (congrArg ((B.empty Y allows.le).Divides 0) ((torusOf A).ord.map_neg T.ξ)).mpr (B.fibre_empty Y allows.le allows.pos)
  have units (i) := (poles i).trans (chart.trans (one_smul ℕ _).symm).le
  refine ⟨{
    I := fun _ => Bool ⊕ guided ℓ guides, φ := fun e i => cond e 0 (ofSmall ⟨_, charts i⟩), s := fun _ => Finset.univ.map (.inl : Bool ↪ Bool ⊕ guided ℓ guides)
    wide := (cond · 0 (whole ℓ fun p => (C.pr (σ p)).det))
    t := -T.ξ, j₀ := T.j₀, u := fun _ => T.u, v := 0, R := fun _ => B.empty Y allows.le, X := fun _ => B.empty Y allows.le, shares := fun _ => shares_self _, vol := rfl, ends := ⟨rfl, rfl⟩
    core := fun e => ⟨Finset.univ_nonempty.map, (Finset.inf'_map ..).trans (eq_of_forall_le_iff fun _ => by cases e <;> simp [same, Boxes.whole]; rfl)⟩
    regular := Bool.forall_bool.2 <| .symm ⟨by simp, fun i p pos => le_of_le_of_eq (regular i _ ⟨(zeros_fast ℓ (fixed _)).2.2 (pos.le.trans (min_le_left ..)),
      by simpa using (zeros_fast ℓ (fixed (σ p)).isFixed_fieldMirror).2.2 ((pos.le.trans (min_le_right ..)).trans (Chain.fieldMirror_val ..).ge)⟩) (congrFun (same ⟨_, charts i⟩) p).symm⟩
    zeros := by rw [Submodule.coe_neg, map_neg]; exact cuts.fast
    on _ p h := (cuts.on p h).1
    narrow _ := Bool.forall_bool.2 ⟨fun _ _ => trivial, fun _ _ => trivial⟩
    takes _ := ⟨B.takes_empty Y allows.le poles (Foot.divides allows) zero .., B.takes_empty Y allows.le (fun _ => none) (Foot.divides allows) zero ..⟩
    fibre _ := ⟨fibre, fibre⟩
    width := ⟨0, fun _ => by simp [Cross.width]⟩
    monomial := (torusOf A).isMonomial Y B.slow
    framed _ := and_self_iff.2 (B.framed_empty Y allows.le)
    meet := B.meets allows.pos allows.le }, ⟨c, base, fun _ => π', fun _ => empty, fun _ => node, fun _ => legs, fun _ => layered, fun _ i => ⟨1, units i⟩,
      fun φ => if m : φ ∈ guided ℓ guides then Sum.inr ⟨φ, m⟩ else Sum.inl true, fun s m φ k => ?_⟩, T, B,
    ⟨cuts, covers, fun p => (onto p).imp fun _ e φ => e φ, ⟨_, _, _, rfl⟩,
      ⟨.inl true, ⌈s⌉₊, leg⟩, fun _ j => ⟨j, rfl⟩, rfl, poles,
      Finset.forall_mem_map.2 fun e _ => nil e, fun _ _ => holds, fun _ => empty, flattens⟩, rfl, dets, same _, (false, false, false), (same _).trans (by simp [curve])⟩
  have i : φ.1 ∈ guided ℓ guides := Set.mem_iUnion₂.2 ⟨s, m, φ, k, rfl⟩
  simp only [dif_pos i]; exact ⟨same _, val _⟩

end Course
end FormsAsCovers.Summit.Far.Steady
