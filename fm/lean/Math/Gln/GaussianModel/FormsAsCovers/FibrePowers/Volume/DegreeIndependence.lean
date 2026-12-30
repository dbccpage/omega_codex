import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Sizes
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Cover

noncomputable section
namespace FormsAsCovers.Powers.Compositum
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Vol
open Grand.Volume (Exact Apt Rep)
open Grand.Variety (late familyProduct tens excess Ray HasPoints Consts)
open Grand.Variety.Cover (Row)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {φ : Flow k} {J E : Type} {𝓕 : J → Factor} (𝓚 : Compositum 𝓕 φ) {a : J → ℚ} {δ : ℝ} {d : ℕ}

def weigh (p : ∀ j, 0 < a j) : Compositum 𝓕 φ where
  emb j := (𝓚.emb j).comp ((𝓕 j).φ.emb (a j))
  const j _ _ _ h := 𝓚.const j (((𝓕 j).φ.emb_const _ h).symm ▸ h)
  flow j _ _ t q X := by
    have r : (0 : ℝ) < a j := mod_cast p j
    change 𝓚.emb j ((𝓕 j).φ.emb (a j) ((𝓕 j).φ.emb t X)) = _
    rw [← Scaling.emb_mul _ r q, mul_comm, Scaling.emb_mul _ q r]; exact 𝓚.flow j q _

theorem sysMap_weigh (p : ∀ j, 0 < a j) (j X) : sysMap ((𝓚.weigh p).emb j) X = sysMap (𝓚.emb j) ((𝓕 j).φ.flow (a j) X) := by
  rw [← X.sys_source, Scaling.flow_sys, sysMap_sys, sysMap_sys]; rfl

variable [Fintype J]

theorem prod_weigh (p : ∀ j, 0 < a j) (N) : (𝓚.weigh p).prod N = 𝓚.prod fun j => (𝓕 j).φ.flow (a j) (N j) := by simp only [prod_apply, sysMap_weigh]

variable [Complete Ω] [Products Ω] [Exact k]

theorem finer_weigh (p : ∀ j, 0 < a j) : (𝓚.weigh p).smallness.Finer 𝓚.smallness ∧ 𝓚.smallness.Finer (𝓚.weigh p).smallness := by
  have key {𝓚 𝓛 : Compositum 𝓕 φ} {a : J → ℝ} (p : ∀ j, 0 < a j) (h : ∀ N, 𝓛.prod N = 𝓚.prod fun j => (𝓕 j).φ.flow (a j) (N j)) : 𝓛.smallness.Finer 𝓚.smallness := by
    obtain ⟨c, one, big⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun j => eventually_ge_atTop (a j * max (1 / a j) 1))).exists
    refine fun δ q => ⟨δ / c, by positivity, fun X ⟨x, N, n, l⟩ => ⟨x, _, fun j => ⟨(𝓕 j).φ.over_flow _ (n j).1, ?_⟩, h N ▸ l.mono (div_le_self q.le one)⟩⟩
    have := p j
    grw [Sizes.tilt_flow' (𝓕 j).stable.scales _ this zero_le_one, Sizes.tilt_le_max _ _ (by positivity), (n j).2, ← mul_assoc, big j, mul_div_cancel₀ _ (by positivity)]
  have q j : (0 : ℝ) < a j := mod_cast p j
  exact ⟨key q (𝓚.prod_weigh p), key (fun j => inv_pos.2 (q j)) fun N => by simp [prod_weigh, Scaling.flow_flow, q, (q _).ne']⟩

theorem eventually_tinySet (j) (N : Finset (Op (𝓕 j).F)) (q : 0 < δ) : ∃ b, ∀ {a : J → ℚ} (p : ∀ j, 0 < a j), b ≤ a j → (𝓚.weigh p).smallness.TinySet δ (𝓚.op j '' N) := by
  obtain ⟨X, r⟩ := Volume.exists_sys (𝓕 j).k (insert 1 N)
  have o := r.over (N.mem_insert_self 1)
  refine (eventually_atTop.1 ((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_ratCast_atTop_iff.2 tendsto_id)).eventually
    (Sizes.eventually_tilt_flow (𝓕 j).stable.scales o q))).imp fun b h a p l => ⟨_, _, rep_emb (𝓚.const j) r, by simp, by simp only [Finset.coe_image]; gcongr; simp, ?_⟩
  have z : (0 : ℝ) < a j := mod_cast p j
  simpa [sysMap_weigh, Scaling.flow_flow, z, z.ne'] using
    ((𝓚.weigh p).small_emb j (X := fun _ => (𝓕 j).φ.flow (a j : ℝ)⁻¹ X) (.of_forall fun _ => ⟨(𝓕 j).φ.over_flow _ o, h _ l⟩)).exists.choose_spec

theorem exists_size (Q : ∀ j, (𝓕 j).Ruler) {t : ℚ} (p : 0 < t) {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∀ (𝓚 : Compositum 𝓕 φ) N, 𝓚.smallness.Small late δ N →
    ∃ P, 𝓚.smallness.Negligible late P ∧ ∀ᶠ n in late, Sys.Covers k ε ((P * 𝓚.family fun j => (Q j).along t) n) (N n) := by
  obtain ⟨η, z, l⟩ := exists_pos_mul_lt (half_pos e) (Fintype.card J)
  choose d pos h using fun j => (Q j).exists_ratio p z
  obtain ⟨δ, q, le⟩ := (Eventually.and (Ioc_mem_nhdsGT (half_pos e)) (eventually_all.2 fun j => Ioc_mem_nhdsGT (pos j))).exists
  refine ⟨δ, q.1, fun 𝓚 N small => ?_⟩
  choose! X x c using fun n (h : 𝓚.Tiny δ (N n)) => h.2
  choose Z z h using fun j => h j (X · j) (Eventually.mono small fun n h => ⟨(x n h j).1, (x n h j).2.trans (le j).2⟩)
  refine ⟨_, 𝓚.negligible_family z, ((𝓚.ratio_family h l.le).and small).mono fun n h => ?_⟩
  rw [← family_mul]; exact (h.1.covers.trans (c n h.2)).mono (by linarith [q.2])

variable [DecidableEq J] {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) (e : 𝓢.D = d) (Q : ∀ j, (𝓕 j).Ruler)

def _root_.FormsAsCovers.Powers.weighted (a : J → ℚ) : Val (∀ j, (𝓕 j).E) → ℝ := ∑ j, (a j : ℝ) • lift j (Q j).Q

omit [Tensor Ω] in
theorem _root_.FormsAsCovers.Powers.isPolytope_weighted (p : ∀ j, 0 < a j) : IsPolytope (weighted Q a) := .sum fun j _ => (isPolytope_lift (Q j).polytope).ratCast_smul (p j).le

theorem exists_rulers : ∃ X : ∀ j, (𝓕 j).Ruler, ∀ {a : J → ℚ} (p : ∀ j, 0 < a j) {t : ℚ}, 0 < t →
    Holds (𝓚.monos 𝓢) ((𝓚.weigh p).family fun j => (X j).along t) (points ((t : ℝ) • weighted Q a)) := by
  obtain ⟨X, x, h⟩ := 𝓚.exists_family 𝓢 (Q · |>.polytope) (Q · |>.nonneg)
  refine ⟨fun j => { Q j with X := X j, fills := (x j).1, bounded := (x j).2 }, fun {a} p t q => ?_⟩
  convert h (a · * t) fun j => mul_pos (p j) q using 1
  · ext1; simp [family, prod_weigh, Factor.Ruler.along, Scaling.flow_flow, p, q]
  · simp [weighted, Finset.smul_sum, smul_smul, mul_comm]

theorem exists_tail_le {t : ℚ} (q : 0 < t) : ∃ s > 0, ∀ {a : J → ℚ} (p : ∀ j, 0 < a j), ∃ W, (𝓚.monos 𝓢).Fills W (points (weighted Q a + weighted Q a)) ∧
    ∀ Z : ℕ → Finset (Op Ω), (∀ᶠ n in late, (𝓚.weigh p).smallness.TinySet s (Z n)) → ∀ Λ > 0,
      Λ * 𝓢.counter.tail (familyProduct 1 W ⊔ familyProduct Z W) Λ ≤ (t + 2) ^ d * Volume.vol (𝓚.numbers 𝓢 e) (weighted Q a) + t * Λ := by
  obtain ⟨X, x⟩ := 𝓚.exists_rulers 𝓢 Q
  refine (exists_size (φ := φ) X q (Rat.cast_pos.2 q)).imp fun s => .imp_right fun h a p => ?_
  obtain ⟨W, r, o, f⟩ := x p two_pos
  refine ⟨W, by simpa [two_smul] using f, fun Z tiny Λ l => ?_⟩
  have this n : ∃ Y A, Rep k Y A ∧ 1 ≤ A ∧ ((𝓚.weigh p).smallness.TinySet s (Z n) → Z n ⊆ A ∧ (𝓚.weigh p).smallness.Tiny s Y) := by
    by_cases t : (𝓚.weigh p).smallness.TinySet s (Z n)
    · obtain ⟨X, A, r, o, s⟩ := t; exact ⟨X, A, r, by simpa, fun _ => s⟩
    · exact ⟨1, 1, .one, le_rfl, (absurd · t)⟩
  choose Y A y i le using this
  obtain ⟨P, neg, c⟩ := h (𝓚.weigh p) Y (tiny.mono fun n t => (le n t).2)
  obtain ⟨g, apt⟩ := Volume.exists_separatedFamilies_smul W A
  have poly := isPolytope_weighted Q p
  have both := (x p q).mul (x p two_pos)
  rw [← Toric.points_add (poly.ratCast_smul q.le) (poly.ratCast_smul zero_le_two), ← add_smul, ← Rat.cast_add] at both
  have sys {X A} : Holds (𝓚.monos 𝓢) X A → Systems k late X := fun ⟨_, r, o, _⟩ => .of_forall fun n => (r n).over (Finset.one_subset.1 (o n))
  have w := sys (x p two_pos)
  generalize ((𝓚.weigh p).family fun j => (X j).along 2) = B at r both w
  generalize ((𝓚.weigh p).family fun j => (X j).along t) = T at c both
  have u : Systems k late (Y * B) := .mul (.of_forall fun n => (y n).over (Finset.one_subset.1 (i n))) w
  have v := neg.systems.mul (sys both)
  calc _ ≤ Λ * 𝓢.counter.tail (familyProduct A W) Λ := mul_le_mul_of_nonneg_left (𝓢.counter.tail_mono l (tiny.mono fun n t => Submodule.span_mono <| by
        simp only [Pi.sup_apply, Finset.sup_eq_union, Finset.coe_union, Variety.coe_familyProduct]
        exact Set.union_subset (Variety.tens_mono (i n) subset_rfl) (Variety.tens_mono (le n t).1 subset_rfl))) l.le
    _ = 𝓢.hull (Y * B) Λ := tail_mul_smul_eq_tail_familyProduct (𝓒 := 𝓢.counter) l apt.symm ▸
      𝓢.tail_eq (M := A * g • W) (fun n => (y n).mul ((r n).copy _) (apt.symm.1 n)) (le_trans i (Volume.le_mul_of_one (Volume.one_le_copy o g) A)) l
    _ ≤ 𝓢.hull (P * (T * B)) Λ + t * Λ := by
      obtain ⟨S, κ, -, z, pos, b⟩ := 𝓢.bases (Set.toFinite {Y * B, P * (T * B)}).countable
      rw [← (b _ (by simp) u).eq l.le, ← (b _ (by simp) v).eq l.le, ← one_mul (hullIn k late (S * (P * _)) κ Λ)]
      refine Fraction.hullIn_le_of (z.systems.mul u) (z.systems.mul v) pos l.le ?_
      filter_upwards [c, w.mul z.systems] with n c o Λ l
      simpa only [Pi.mul_apply, one_mul, mul_comm (S n), mul_assoc] using c _ o Λ l.le
    _ ≤ _ := by
      grw [𝓢.hull_le_of_le ⟨P, (𝓚.finer_weigh p).1.negligible neg, .refl _⟩ v (sys both) l.le, 𝓚.hull_holds 𝓢 e (poly.ratCast_smul (by positivity)) l both, min_le_left,
        Vol.vol_smul _ poly]
      push_cast; rfl

omit [DecidableEq J] in
theorem exists_smul_le [AddCommGroup E] {H : J → Val E → ℝ} (pos : ∀ j, 0 ≤ H j) (p : ∀ j, 0 < a j) : ∃ t : ℚ, 0 < t ∧ (t : ℝ) • ∑ j, H j ≤ ∑ j, (a j : ℝ) • H j :=
  (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => Ioc_mem_nhdsGT (p j))).exists.imp fun _ => .imp_right fun l =>
    Finset.smul_sum.trans_le (Finset.sum_le_sum fun j _ => smul_le_smul_of_nonneg_right (Rat.cast_le.2 (l j).2) (pos j))

theorem exists_variety_on [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] (dim : 0 < d) (f : E →+ ∀ j, (𝓕 j).E)
    {H : J → Val E → ℝ} (poly : ∀ j, IsPolytope (H j)) (pos : ∀ j, 0 ≤ H j) (absorbs : ∀ ψ, ∃ c > 0, ∀ G : Val E, G ψ ≤ c * (∑ j, H j) G)
    (push : ∀ j (G : Val _), H j (G.comp f) = lift j (Q j).Q G) (big : 0 < Volume.vol (𝓚.numbers 𝓢 e) (∑ j, lift j (Q j).Q))
    {G : Type} [OpField G] [Consts (Op k.lin) G] [Consts (Op Ω) G] [HasPoints (Op k.lin) G] {x : AddChar E G} (scalar : ∀ (g : Laurent.Sym) ψ, g • x ψ = x ψ)
    (adjoins : Variety.Adjoins (Op k.lin) (Op Ω) x) {S : Set (Set (E × Op Ω))} (count : S.Countable) {good : ℕ → Set (E × Op Ω) → Prop}
    (shape : ∀ m, ∃ δ > 0, ∀ s : Finset E, ∀ᶠ n in late, ∀ R, 𝓚.smallness.TinySet δ R →
      good m (Set.image2 (fun ψ r => (ψ, Variety.ev (𝓚.units f (-ψ) n) * Variety.od r)) s R)) :
    ∃ X : Variety (Op k.lin) E d, X.numbers = (𝓚.numbers 𝓢 e).comap f ∧ X.H = ∑ j, H j ∧ ∃ _ : Consts (Op Ω) X.F,
      (X.Covers late (𝓚.unit ∘ f) ∧ Receives (Op Ω) x X.x ∧ IsEven X.toPads ∧ ∀ m, ∀ᶠ i in late, Shaped X.x (good m) (X.base i)) ∧
      (∀ n, ∀ δ > 0, ∃ e C, ∀ a : J → ℚ, (∀ j, 0 < a j) → HasGrowth X.toPads (∑ j, (a j : ℝ) • H j) n δ e C) ∧
      ∀ δ > 0, ∃ s > 0, ∀ N ∈ S, N.Finite → ∀ (a : J → ℚ) (p : ∀ j, 0 < a j),
        (∀ᶠ n in late, (𝓚.weigh p).smallness.TinySet s ((fun p => Variety.ev (𝓚.units f p.1 n) * Variety.od p.2) '' N)) →
          ∀ P, IsPolytope P → (∀ G : Val _, P (G.comp f) = weighted Q a G) → (∃ t : ℚ, 0 < t ∧ (t : ℝ) • ∑ j, H j ≤ P) → IsNarrow X.toPads P δ (term X.x '' N) := by
  have := count.to_subtype
  obtain ⟨c, units, map, base, sizes⟩ := 𝓚.exists_sizes 𝓢 e dim f scalar adjoins
  choose σ tiny using fun (a : J → ℚ) p => sizes _ (𝓚.finer_weigh (a := a) p).1 (𝓚.finer_weigh p).2
  obtain ⟨τ, plain⟩ := sizes 𝓚.smallness (fun δ p => ⟨δ, p, fun _ => id⟩) fun δ p => ⟨δ, p, fun _ => id⟩
  refine (Vol.exists_cover τ (fun N : S => N.1) (.sum fun j _ => poly j) absorbs
    (by simpa only [vol_comap _ f (.sum fun j _ => poly j), Finset.sum_apply, push, ← Finset.sum_fn] using big) (u := 𝓚.unit ∘ f) (fun _ => 𝓚.mono_unit 𝓢 _)
    (good := good) (by rwa [plain, units])).imp fun X => .imp_right <| .imp_right <| .imp fun _ => .imp (.imp_right (.imp_left map.trans)) fun h => ?_
  let P (a : J → ℚ) := ∑ j, (a j : ℝ) • H j
  have sum {a} (p : ∀ j, 0 < a j) : IsPolytope (P a) := .sum fun j _ => (poly j).ratCast_smul (p j).le
  have eq a (G : Val _) : P a (G.comp f) = weighted Q a G := by simp [P, weighted, push]
  have above {a} (p : ∀ j, 0 < a j) : ∃ t : ℚ, 0 < t ∧ (t : ℝ) • ∑ j, H j ≤ P a := exists_smul_le pos p
  have thin {δ : ℝ} (q : 0 < δ) : ∃ s > 0, ∀ a p P, IsPolytope P → (∀ G : Val _, P (G.comp f) = weighted Q a G) → (∃ t : ℚ, 0 < t ∧ (t : ℝ) • ∑ j, H j ≤ P) →
      Vol.Absorbs (σ a p) s P (Volume.vol ((𝓚.numbers 𝓢 e).comap f) P) δ := by
    obtain ⟨b, le, lt⟩ := ((eventually_ge_atTop ((2 : ℝ) ^ d)).and ((tendsto_id.const_div_atTop (2 ^ d)).eventually_lt_const (half_pos q))).exists
    have z : 0 < b := le.trans_lt' (by positivity)
    obtain ⟨t, lt, (r : 0 < t)⟩ := (((ContinuousAt.eventually_lt (x₀ := 0) (f := fun t : ℚ => (b + 1) * ((t + 2) ^ d / b + t)) (g := fun _ => 2 ^ d + δ / 2)
      (by have := Rat.continuous_coe_real; exact Continuous.continuousAt (by fun_prop))
      (by fun_prop) (by simpa [add_mul, mul_div_cancel₀ _ z.ne'] using lt)).filter_mono (nhdsWithin_le_nhds (s := .Ioi 0))).and eventually_mem_nhdsWithin).exists
    refine (𝓚.exists_tail_le 𝓢 e Q r).imp fun s => .imp_right fun h a p P sum eq above => ?_
    obtain ⟨W, w, h⟩ := h p
    have v : 0 < Volume.vol ((𝓚.numbers 𝓢 e).comap f) P := by
      obtain ⟨t, q, l⟩ := above
      have all := IsPolytope.sum (s := .univ) fun j _ => poly j
      refine (Volume.vol_mono _ (all.ratCast_smul q.le) sum l).trans_lt' ?_
      simp only [Vol.vol_smul _ all, vol_comap _ f all, Finset.sum_apply, push, ← Finset.sum_fn]; positivity
    have two := Vol.vol_smul ((𝓚.numbers 𝓢 e).comap f) sum 2
    rw [Rat.cast_ofNat, two_smul] at two
    rw [← funext eq, ← vol_comap _ f sum] at h
    refine .of_tail (W := W) sum ((fills_comap (sum.add sum)).2 (by simpa only [Pi.add_apply, eq] using! w)) v z (by grw [two, le, mul_comm]) fun Z m => ?_
    grw [(le_div_iff₀' (mul_pos v z)).2 (h Z (tiny a p ▸ m) _ (mul_pos v z)), two, mul_div_cancel_right₀ _ v.ne']
    exact lt.trans_eq' (by field_simp)
  refine ⟨fun n ε q => ?_, fun ε q => ?_⟩ <;> obtain ⟨δ, q, lt⟩ := exists_pos_rat_lt q <;> obtain ⟨s, z, thin⟩ := thin (Rat.cast_pos.2 q)
  · obtain ⟨Y, y⟩ := 𝓚.exists_rulers 𝓢 Q
    have wide : (0 : ℚ) < n + 1 + 1 := by positivity
    obtain ⟨e', C, -, ray⟩ := exists_rays (φ := φ) (δ := δ / 3) (fun j => (Y j).bounded.flow (𝓕 j).stable.scales (Rat.cast_pos.2 wide)) (by positivity) (div_pos z three_pos)
    refine ⟨2 * Module.finrank ℚ E + e', (2 * 8 ^ Module.finrank ℚ E * C : ℕ), fun a p => ?_⟩
    obtain ⟨t, t0, l⟩ := above p
    obtain ⟨W, r, o, w⟩ := y p wide
    refine ((h _ t δ _ s (sum p) t0 l q z (thin a p _ (sum p) (eq a) (above p))).2 n e' C W ((fills_comap ((((sum p).natCast_smul n).add (sum p)).add (sum p))).2 (by
      convert w using 2; ext; simp [eq, add_mul])) ?_).mono lt.le
    rw [tiny]
    refine base (fun i P => ∃ μ ≥ 1, ∃ R : Ray (Op k.lin) (Op Ω) e' μ (δ / 3), (𝓚.weigh p).smallness.TinySet (s / 3) R.prod ∧
      excess (Op k.lin) (C * μ) (tens (tens (W i) P) R.prod) ∅ ≤ δ / 3) fun B Z r' o' neg => ?_
    exact ray (𝓚.weigh p) (fun n => (Row.of_rep (r n) (o n)).tens (.of_rep (r' n) (o' n)))
      (.of_forall fun n => ((r n).over (Finset.one_subset.1 (o n))).mul ((r' n).over (Finset.one_subset.1 (o' n)))) ((𝓚.finer_weigh p).2.negligible neg)
      (.of_forall fun n => (Sys.Covers.refl k _).mono (by positivity))
  · refine ⟨s, z, fun N m fin a p small P sum eq ⟨t, t0, l⟩ => ?_⟩
    exact ((h _ t δ _ s sum t0 l q z (thin a p P sum eq ⟨t, t0, l⟩)).1 ⟨N, m⟩ fin (by rwa [tiny, units])).mono lt.le

omit [DecidableEq J] in
theorem tinySet_zero [AddCommGroup E] (f : E →+ ∀ j, (𝓕 j).E) {𝓣 : Smallness φ} {N} (h : 𝓣.TinySet δ N) (n) :
    𝓣.TinySet δ ((fun p => Variety.ev (𝓚.units f p.1 n) * Variety.od p.2) '' (((0 : E), ·) '' N)) := by
  obtain ⟨g, e⟩ := Variety.exists_move_on GaussianFoundations.TestsBoundedBy.odd h.finite.countable
  refine (h.copy g).subset ?_
  rw [← Set.image_congr (f := Variety.od) e]; simp [Set.image_image, units]

theorem exists_variety [HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op Ω)] [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] (dim : 0 < d) (f : E →+ ∀ j, (𝓕 j).E)
    {H : J → Val E → ℝ} (poly : ∀ j, IsPolytope (H j)) (pos : ∀ j, 0 ≤ H j) (absorbs : ∀ ψ, ∃ c > 0, ∀ G : Val E, G ψ ≤ c * (∑ j, H j) G)
    (push : ∀ j (G : Val _), H j (G.comp f) = lift j (Q j).Q G) (big : 0 < Volume.vol (𝓚.numbers 𝓢 e) (∑ j, lift j (Q j).Q))
    {S : Set (Σ j, Finset (Op (𝓕 j).F))} (count : S.Countable) :
    ∃ X : Variety (Op k.lin) E d, X.numbers = (𝓚.numbers 𝓢 e).comap f ∧ X.H = ∑ j, H j ∧ ∃ _ : Consts (Op Ω) X.F, (X.Covers late (𝓚.unit ∘ f) ∧ IsEven X.toPads) ∧
      (∀ n, ∀ δ > 0, ∃ e C, ∀ a : J → ℚ, (∀ j, 0 < a j) → HasGrowth X.toPads (∑ j, (a j : ℝ) • H j) n δ e C) ∧
      ∀ N ∈ S, ∀ δ > 0, ∃ b, ∀ a : J → ℚ, (∀ j, 0 < a j) → b ≤ a N.1 → IsNarrow X.toPads (∑ j, (a j : ℝ) • H j) δ (Variety.emb (Op Ω) X.F '' (𝓚.op N.1 '' N.2)) := by
  obtain ⟨G, _, _, _, x, _, tower, scalar, free⟩ := Variety.exists_variables (Op k.lin) (Op Ω) E
  obtain ⟨X, a, b, _, ⟨covers, -, even, -⟩, growth, narrow⟩ := 𝓚.exists_variety_on 𝓢 e Q dim f poly pos absorbs push big scalar ⟨tower, free⟩
    (count.image fun N => ((0 : E), ·) '' (𝓚.op N.1 '' N.2)) (good := fun _ _ => True) fun _ => ⟨1, by simp⟩
  refine ⟨X, a, b, _, ⟨covers, even⟩, growth, fun N m δ q => ?_⟩
  obtain ⟨s, z, h⟩ := narrow δ q
  exact (𝓚.eventually_tinySet N.1 N.2 z).imp fun b small a p le => by
    simpa [Set.image_image, term] using h _ ⟨N, m, rfl⟩ (Set.toFinite _) a p (.of_forall (𝓚.tinySet_zero f (small p le))) (∑ j, (a j : ℝ) • H j)
      (.sum fun j _ => (poly j).ratCast_smul (p j).le) (by simp [weighted, push]) (exists_smul_le pos p)

end FormsAsCovers.Powers.Compositum
