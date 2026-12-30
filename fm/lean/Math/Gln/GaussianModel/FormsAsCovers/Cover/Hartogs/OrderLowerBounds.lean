import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.Poles
import Gln.GaussianModel.AllRanks.ModeratePlaces.UnitOrders
import Gln.GaussianModel.AllRanks.ModeratePlaces.BigUnits

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter MeasureTheory Grand Grand.Place
open GaussianFoundations.Laurent (Op Products)
open Maass (FieldUltrapower udiag)
open QuaternionForms (VField v rks)
open scoped GaussianFoundations.Laurent

theorem rks_cancel {E : Type} [VField E] {r b e : E} (i : r ⫫ b) (j : r ⫫ e) (pos : 0 < ‖r‖) (t : E) (s σ : ℝ) :
    ‖r‖ * (rks (s + σ) b - rks s e) ≤ 2 * (rks σ t + ‖r * (b - e * t)‖) := by
  obtain ⟨u, big⟩ := ((QuaternionForms.tendsto_rks_atTop r).eventually_const_le (half_lt_self pos)).exists
  obtain ⟨w, h, k⟩ := QuaternionForms.exists_splits_apart (z := (b, e)) u (by apart : r ⫫ _)
  obtain ⟨k, k'⟩ : w ⫫ b ∧ w ⫫ e := by simpa using k
  have a := QuaternionForms.rks_add_le (s + σ) (w * r * e * t) (w * (r * (b - e * t)))
  rw [show w * r * e * t + w * (r * (b - e * t)) = w * r * b by noncomm_ring, QuaternionForms.rks_idem_mul (by apart) h.idem_right h.right] at a
  have m := QuaternionForms.rks_mul_le s σ (w * r * e) t
  rw [QuaternionForms.rks_idem_mul (a := e) (by apart) h.idem_right h.right] at m
  have n : rks (s + σ) (w * (r * (b - e * t))) ≤ ‖r * (b - e * t)‖ := (QuaternionForms.rks_le_rank ..).trans (Laurent.rank_mul_le_right ..)
  rw [h.rank_right] at a m
  obtain l | l := le_total (rks (s + σ) b - rks s e) 0
  · exact (mul_nonpos_of_nonneg_of_nonpos pos.le l).trans (by linarith [QuaternionForms.rks_nonneg σ t, norm_nonneg (r * (b - e * t))])
  linarith [mul_le_mul_of_nonneg_right big l]

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p q : X → Prop} {δ ε : ℝ}

def Most (μ : Measure X) (ε : ℝ) (p : X → Prop) : Prop := μ.real {x | ¬p x} ≤ ε

theorem Most.mono (h : Most μ δ p) (l : δ ≤ ε) (k : ∀ᵐ x ∂μ, p x → q x) : Most μ ε q :=
  (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (k.mono fun _ => mt))).trans (h.trans l)

theorem Most.and (h : Most μ δ p) (k : Most μ ε q) : Most μ (δ + ε) fun x => p x ∧ q x :=
  (measureReal_mono fun _ => not_and_or.1).trans ((measureReal_union_le ..).trans (add_le_add h k))

omit [IsFiniteMeasure μ] in
theorem Most.of_ae (h : ∀ᵐ x ∂μ, p x) : Most μ 0 p := by simp [Most, Measure.real, ae_iff.1 h]

theorem ae_of_most (h : ∀ ε > 0, Most μ ε p) : ∀ᵐ x ∂μ, p x :=
  (measureReal_eq_zero_iff).1 ((le_of_forall_gt_imp_ge_of_dense h).antisymm measureReal_nonneg)

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} {β : Type} [Finite β] {h : β → Maass.Height k ⊤} {𝒰 : Ultrafilter ℕ}
  (S : ModeratePlaces h 𝒰) {A B : Ω.Sub (Unit ⊕ Unit)} {a b : Op Ω} {δ ε η σ C : ℝ}

variable (𝒰) in
def fixed : Op Ω →+* (FieldUltrapower 𝒰 Ω).Map Unit Unit := ((udiag 𝒰 Ω).toHom.onEnd Unit).comp mapOf

omit [Complete Ω] [Products Ω] in
@[simp] theorem graph_fixed (a : Op Ω) : (fixed 𝒰 a).graph = udiag 𝒰 Ω a.graph := by
  change ((udiag 𝒰 Ω).onMap (mapOf a)).graph = _
  rw [← Maass.ultralimitMap_const, ← Maass.ultralimit_graph, graph_mapOf]; rfl

omit [Tensor Ω] [Complete Ω] [Products Ω] in
theorem graph_add (a b : Op Ω) : (a + b).graph = relAdd a.graph b.graph := rel_ext fun x y => by
  simp only [rel_relAdd, Op.rel_graph]
  exact ⟨fun e => ⟨fun _ => _, fun _ => _, rfl, rfl, funext fun _ => e⟩, by rintro ⟨_, _, p, q, rfl⟩; exact congr($p + $q)⟩

omit [Products Ω] in
theorem dist_relAdd (A B A' B' : Ω.Sub (Unit ⊕ Unit)) : dist (relAdd A B) (relAdd A' B') ≤ dist A A' + dist B B' := by
  grw [relAdd, relAdd, dist_map_le, dist_inf_inf, dist_comap_le, dist_comap_le]

def valueAt (x : S.Index) (a : Op Ω) : (S.place x).Field := (S.place x).val (fixed 𝒰 a)

theorem ae_value (a b : Op Ω) : ∀ᵐ x ∂S.μ, ‖valueAt S x a‖ = ‖a‖ ∧ valueAt S x (a * b) = valueAt S x a * valueAt S x b ∧
    valueAt S x (a + b) = valueAt S x a + valueAt S x b ∧ valueAt S x (a - b) = valueAt S x a - valueAt S x b := by
  have m (a : Op Ω) : bounded h 𝒰 (fixed 𝒰 a).graph := graph_fixed a ▸ bounded_udiag trivial
  filter_upwards [S.ae_finite (m a), S.ae_finite (m b), S.ae_rank (m a)] with x p q r
  refine ⟨r.trans (by rw [graph_fixed, ← Hom.map_map, Emb.rk_eq]; rfl), ?_⟩
  simp only [valueAt, map_mul, map_add, map_sub]
  exact ⟨ValuedPoint.val_mul p q, ValuedPoint.val_add p q, ValuedPoint.val_sub p q⟩

omit [Finite β] in
theorem value_apart (i : Indep a.graph b.graph) (x) : valueAt S x a ⫫ valueAt S x b :=
  ValuedPoint.val_apart (by rw [graph_fixed, graph_fixed]; exact i.imp fun _ o => ⟨(udiag 𝒰 Ω).on o.1, (udiag 𝒰 Ω).on o.2⟩)

omit [Finite β] in
theorem value_const (c : k a.graph) (x) : 0 ≤ v (valueAt S x a) := (S.const x (by rw [graph_fixed]; exact SubField.uprod_ultralimit (.of_forall fun _ => c))).2

def Low (A : Ω.Sub (Unit ⊕ Unit)) (d : S.Index → ℝ) (ε : ℝ) : Prop := ∃ a : Op Ω, dist A a.graph ≤ ε ∧ Most S.μ ε fun x => rks (d x - ε) (valueAt S x a) ≤ ε

namespace Low
variable {S} {d d' : S.Index → ℝ}

omit [Finite β] in
theorem move (l : Low S A d δ) (near : dist B A + δ ≤ ε) (le : ∀ᵐ x ∂S.μ, d' x ≤ d x) : Low S B d' ε := by
  obtain ⟨a, n, m⟩ := l
  have e : δ ≤ ε := le_of_add_le_of_nonneg_right near dist_nonneg
  exact ⟨a, by linarith [dist_triangle B A a.graph], m.mono e (le.mono fun x l r => le_trans (by gcongr) (r.trans e))⟩

omit [Finite β] in
theorem mono (l : Low S A d δ) (e : δ ≤ ε) (le : ∀ x, d' x ≤ d x) : Low S A d' ε := l.move (by simpa) (.of_forall le)

protected theorem relComp : Low S A d δ → Low S B d' ε → Low S (A.relComp B) (d + d') (δ + ε) := fun ⟨a, p, m⟩ ⟨b, q, n⟩ =>
  ⟨a * b, Op.graph_mul (x := a) (y := b) ▸ (dist_relComp ..).trans (add_le_add p q), (m.and n).mono le_rfl <| (ae_value S a b).mono fun x e l => by
    rw [e.2.1, Pi.add_apply, add_sub_add_comm]; exact (QuaternionForms.rks_mul_le ..).trans (add_le_add l.1 l.2)⟩

protected theorem relAdd : Low S A d δ → Low S B d' ε → Low S (relAdd A B) (d ⊓ d') (δ + ε) := fun ⟨a, p, m⟩ ⟨b, q, n⟩ =>
  ⟨a + b, graph_add a b ▸ (dist_relAdd ..).trans (add_le_add p q), (m.and n).mono le_rfl <| (ae_value S a b).mono fun x e l => by
    rw [e.2.2.1]
    refine (QuaternionForms.rks_add_le ..).trans (add_le_add (le_trans ?_ l.1) (le_trans ?_ l.2)) <;> gcongr <;> simp [dist_nonneg.trans p, dist_nonneg.trans q]⟩

theorem most : Low S a.graph d ε → Most S.μ ε fun x => rks (d x - ε) (valueAt S x a) ≤ 2 * ε := fun ⟨b, p, m⟩ => m.mono le_rfl <| by
  filter_upwards [ae_value S (a - b) b] with x e l
  rw [Op.dist_graph] at p
  grw [← sub_add_cancel a b, e.2.2.1, QuaternionForms.rks_add_le, l, QuaternionForms.rks_le_rank, e.1]; linarith [norm_nonneg (a - b)]

theorem poly {n} (l : Low S A d ε) (neg : d ≤ 0) (p : Poly k.toClass A n B) : ∀ η > 0, Low S B (n • d) (n * ε + η) := by
  induction p with intro η pos
  | const c m =>
    obtain ⟨a, rfl⟩ := Op.exists_graph.2 m
    exact ⟨a, by simpa using pos.le, (Most.of_ae (.of_forall (value_const S c))).mono (by simpa using pos.le) (.of_forall fun x l =>
      (QuaternionForms.rks_eq_zero_of_le (r := 0) l (by simpa)).trans_le (by simpa using pos.le))⟩
  | copy g =>
    obtain ⟨a, n, m⟩ := l
    have e (x) : valueAt S x (g • a) = g • valueAt S x a := ValuedPoint.val_copy (by simp)
    exact Low.mono (d := d) (δ := ε) ⟨g • a, by rwa [Op.graph_smul, Emb.dist_eq], by simpa only [e, QuaternionForms.rks_smul]⟩ (by simpa using pos.le) (by simp)
  | mul _ _ a b => exact ((a _ (half_pos pos)).relComp (b _ (half_pos pos))).mono (by push_cast; linarith) (by simp [add_mul])
  | add _ _ a b =>
    exact ((a _ (half_pos pos)).relAdd (b _ (half_pos pos))).mono (by push_cast; linarith) fun x => by
      simp [add_mul, mul_nonpos_of_nonneg_of_nonpos, show d x ≤ 0 from neg x]

theorem of_inverse {a : Auto Ω} (l : Low S a.1.graph d δ) (k : Low S a.1.graph.relSymm d' ε) (small : δ + ε < 1 / 2) : Most S.μ (δ + ε) fun x => d x + d' x ≤ δ + ε := by
  have e : a.1.graph.relComp a.1.graph.relSymm = (1 : Op Ω).graph := by rw [← Auto.graph_inv, ← Auto.graph_mul, mul_inv_cancel, ← graph_mapOf, _root_.map_one]; rfl
  refine (e ▸ l.relComp k).most.mono le_rfl (.of_forall fun x r => le_of_not_ge fun le => ?_)
  rw [valueAt, _root_.map_one, ValuedPoint.val_one, QuaternionForms.rks_one, Pi.add_apply] at r; split_ifs at r <;> linarith

end Low

theorem exists_low_of_size (pos : 0 < ε) : ∃ δ > 0, ∀ A (a : Op Ω), (∀ b, HasSize ((h b).emb A) δ δ) → dist A a.graph ≤ δ → Low S A 0 ε := by
  obtain ⟨η, p, C, c, m⟩ := S.markov pos
  obtain ⟨δ, q, l⟩ := exists_between (show 0 < min (min ε (η / 2)) (ε * ε / C) by positivity)
  simp only [lt_min_iff, lt_div_iff₀' c] at l
  refine ⟨δ, q, fun A a s n => ⟨a, n.trans l.1.1.le, ENNReal.toReal_le_of_le_ofReal pos.le ?_⟩⟩
  refine (measure_mono fun x n => ?_).trans ((m (fixed 𝒰 a) δ ε ?_ pos).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ pos).2 l.2.le)))
  · simpa [valueAt] using le_of_not_ge n
  rw [graph_fixed]
  exact .of_eventually (A := fun _ => a.graph) (fun _ => trivial) fun b => .of_forall fun _ =>
    ((s b).move (((h b).emb.dist_eq trivial trivial).trans_le n)).mono le_rfl (by linarith [l.1.2])

theorem exists_markov : ∃ C, ∀ (a : Op Ω) (s σ r : ℝ), 0 < σ → 0 < r → C * s ≤ σ * (σ * r) → (∀ b, HasSize ((h b).emb a.graph) s 0) →
    Most S.μ σ fun x => rks (-σ) (valueAt S x a) ≤ r := by
  obtain ⟨C, -, m⟩ := S.mean
  refine ⟨C, fun a s σ r p q l size => ENNReal.toReal_le_of_le_ofReal p.le ?_⟩
  specialize m (fixed 𝒰 a) s (by rw [graph_fixed]; exact .of_eventually (A := fun _ => a.graph) (fun _ => trivial) fun b => .of_forall fun _ => size b)
  rw [← ENNReal.mul_le_mul_iff_left (c := .ofReal (σ * r)) (by positivity) (by simp), ← ENNReal.ofReal_mul p.le, mul_comm]
  refine (lintegral_indicator_const (measurableSet_le (S.measurable (fixed 𝒰 a) (-σ)) (measurable_const (a := r))).compl _).ge.trans ?_
  refine (lintegral_mono (Set.indicator_le fun x n => ?_)).trans (m.trans (ENNReal.ofReal_le_ofReal l))
  refine le_trans ?_ ((setLIntegral_mono' (f := fun _ => .ofReal r) measurableSet_Ico fun s m =>
    ENNReal.ofReal_le_ofReal ((le_of_not_ge (show ¬rks (-σ) (valueAt S x a) ≤ r from n)).trans (QuaternionForms.rks_mono _ m.1))).trans (lintegral_mono_set Set.Ico_subset_Iio_self))
  simp [ENNReal.ofReal_mul p.le, mul_comm]

theorem eventually_low {X : ℕ → InvertibleMatrixClass Ω} (s : IsBoundedSelfAgreeing h 𝒰 X) (cauchy : ∀ b, (h b).matrixSizes.Agree (𝒰.toFilter ×ˢ 𝒰.toFilter) (X ·.1) (X ·.2)) (pos : 0 < ε) :
    ∀ᶠ i in 𝒰, ∀ a, matrixClass a = X i → Low S a.1.graph (S.order X) ε := by
  obtain ⟨η, p, C, c, m⟩ := S.markov_order pos
  filter_upwards [eventually_all.2 fun b => (cauchy b (min η (ε * ε / C)) (by positivity)).curry] with i near a e
  obtain ⟨f, eq⟩ := mapOf_surjective a.1
  have same : fixed 𝒰 f = ultralimitAuto 𝒰 fun _ => a := Lin.Map.graph_injective (by rw [graph_ultralimitAuto, graph_fixed, ← eq, graph_mapOf]; rfl)
  refine ⟨f, by simp [← eq, pos.le], ENNReal.toReal_le_of_le_ofReal pos.le ?_⟩
  refine (measure_mono fun x n => same ▸ le_of_not_ge n).trans ((m X (fun _ => a) (ε * ε / C) ε s (fun _ => trivial)
    (by rw [← same, graph_fixed]; exact bounded_udiag trivial) (fun b => (near b).mono fun j k => e ▸ Sizes.mono _ k (by simp) (by simp)) pos).trans_eq ?_)
  congr 1; field_simp

theorem rank_mul_le {X : Ω.Sub Unit} (kills : ∀ w ∈ X, a (w ()) = 0) : ‖a * b‖ ≤ exc b.range X := by
  have := exc_relImage_le₂ (R := a.graph) (R' := a.graph) (X := b.range) (X' := X)
  rwa [show a.graph.relImage X = ⊥ from eq_bot_iff.2 fun y m => let ⟨w, m, r⟩ := mem_relImage.1 m; mem_bot.2 (funext fun _ => (Op.rel_graph.1 r).symm.trans (kills w m)),
    excess_eq_zero₂.2 (le_refl a.graph), zero_add, exc, sup_bot_eq, rk_bot, sub_zero, Op.range, ← relImage_top, ← relImage_relComp, ← Op.graph_mul, relImage_top,
    relImage_top] at this

theorem exists_transfer {e : Op Ω} {T : Set Site} {K E P I : Ω.Sub Unit} {s} (count : T.Countable) (ob : On T b.graph) (oe : On T e.graph) (o : On Tᶜ K) (lt : rk K < 1)
    (same : ∀ w ∈ E, b (w ()) = e (w ())) (kills : ∀ w ∈ P, b (w ()) = 0) (i : k I) (size : ∀ b, HasSize ((h b).emb (K ⊔ P)) s 0) :
    ∃ t : Op Ω, (∀ b, HasSize ((h b).emb t.graph) s 0) ∧ ∀ᵐ x ∂S.μ, ∀ d σ, (1 - rk K) * (rks (d + σ) (valueAt S x b) - rks d (valueAt S x e)) ≤
      2 * (rks σ (valueAt S x t) + (1 - rk (I ⊔ (K ⊔ P)) + exc I (K ⊔ E))) := by
  have rich : k.Rich := ⟨S.packings, S.swaps.mono le_rfl le_top⟩
  have old (X : Ω.Sub Unit) := rich.swaps_iff_le_exchangeable.1 S.swaps (X := X) trivial
  obtain ⟨Q, -, oQ, c⟩ := rich.exists_isCompl_off (old K) count o
  obtain ⟨D, kD, le, bot, -, rD⟩ := rich.exists_compl_in (old (K ⊔ P)) i
  obtain ⟨C, kC, ge, c'⟩ := rich.exists_common_compl_ge (fun _ : Unit => old (K ⊔ P)) (fun _ _ => rfl) kD fun _ => bot
  obtain ⟨r, hr⟩ := Op.exists_graph.2 (isMatrix_proj c)
  obtain ⟨t, ht⟩ := Op.exists_graph.2 (isMatrix_proj (c' ()))
  have range {r : Op Ω} {K Q} (e : r.graph = proj K Q) : r.range = Q := by
    ext y; rw [Op.range, e, mem_map_snd]; exact ⟨fun ⟨_, r⟩ => (rel_link.1 r).1.2, fun m => ⟨y, by simp [m]⟩⟩
  have ind {b : Op Ω} (ob : On T b.graph) : Indep r.graph b.graph := Indep.symm ⟨T, ob, hr ▸ link_mem o (Class.top _) oQ⟩
  have zero {b : Op Ω} {X} (ob : On T b.graph) (kills : ∀ w ∈ X, b (w ()) = 0) : ∀ w ∈ K ⊔ X, (r * b) (w ()) = 0 := fun w m => by
    obtain ⟨u, p, w, q, rfl⟩ := Lin.Sub.mem_sup.1 m
    have : r (u ()) = 0 := (Op.rel_graph (w := 0)).1 (by simp [hr, p])
    rw [Pi.add_apply, map_add, Op.mul_apply (a := w ()), kills w q, (Op.apart_iff.2 (ind ob)).commute.eq]; simp [this]
  have small : ‖r * (b - e * t)‖ ≤ 1 - rk (I ⊔ (K ⊔ P)) + exc I (K ⊔ E) := by
    have z : r * b * (1 - t) = 0 := DFunLike.ext _ _ fun w => zero ob kills _ (rel_link.1 (ht ▸ (Op.rel_graph (v := fun _ => w) (w := fun _ => t w)).2 rfl)).2
    have d : On T (b - e).graph := by
      rw [sub_eq_add_neg, graph_add, show (-e).graph = e.graph.comap (.prod (-1) 1) from rel_ext (by simp), relAdd]; in_class
    grw [show r * (b - e * t) = r * (b - e) * t + r * b * (1 - t) by noncomm_ring, z, add_zero, rank_mul_le (zero d fun w m => sub_eq_zero.2 (same w m)), range ht,
      excess_triangle₄ C I]
    gcongr ?_ + _
    refine le_trans (b := exc C D) (by gcongr) ?_
    have := (isCompl_iff_rk.1 (c' ())).2
    rw [exc, sup_eq_left.2 ge, rD, exc]; simp only [Nat.card_unique, Nat.cast_one] at this; linarith
  refine ⟨t, fun b => ?_, ?_⟩
  · have n := (h b).neutral kC
    rw [ht, show (h b).emb (proj (K ⊔ P) C) = proj ((h b).emb (K ⊔ P)) ((h b).emb C) from map_proj ((h b).emb.after (.id _) fun _ _ _ => trivial).toHom ..]
    have p := Class.prod Neutral (Class.top (ι := Unit) _) n
    exact ((HasSize.of_height_le₂ p.1 p.2.le).inf ((size b).comap _)).mono (by simp) (by simp)
  filter_upwards [ae_value S r (b - e * t), ae_value S b (e * t), ae_value S e t, ae_value S (r * (b - e * t)) 0] with x p q u w d σ
  have n : ‖r‖ = 1 - rk K := (congrArg rk (range hr)).trans (by simpa using eq_sub_of_add_eq' (isCompl_iff_rk.1 c).2)
  have := rks_cancel (value_apart S (ind ob) x) (value_apart S (ind oe) x) (by linarith [p.1]) (valueAt S x t) d σ
  rw [← u.2.1, ← q.2.2.2, ← p.2.1, w.1, p.1, n] at this; linarith

end FormsAsCovers.Cover.Hartogs
