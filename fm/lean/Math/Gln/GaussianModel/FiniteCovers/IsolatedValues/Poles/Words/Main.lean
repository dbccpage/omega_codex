import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Words.Lists

noncomputable section
namespace FiniteCoverTheory.Isolation
open Finset Real Filter Module
variable {K : Type} [Field K] {k : Subfield K}

namespace Many
variable {b b' u : Finset K} {U V V' : Submodule k K}

structure Spans (b : Finset K) (U : Submodule k K) : Prop where
  indep : LinearIndepOn k id (b : Set K)
  span : Submodule.span k b = U

theorem Spans.card (s : Spans b U) : #b = finrank k U := by rw [← s.span, finrank_span_finset_eq_card s.indep]

theorem spans_empty : Spans ∅ (⊥ : Submodule k K) := ⟨by simp, by simp⟩

theorem Spans.extend (s : Spans b U) (le : U ≤ V) (f : FiniteDimensional k V) : ∃ c, b ⊆ c ∧ Spans c V := by
  obtain ⟨c, cV, bc, Vc, i⟩ := exists_linearIndepOn_id_extension s.indep (Submodule.span_le.1 (s.span.trans_le le))
  lift c to Finset K using Set.finite_coe_iff.1 (LinearIndependent.of_comp V.subtype (v := fun x : c => (⟨x, cV x.2⟩ : V)) i).finite
  exact ⟨c, coe_subset.1 bc, i, le_antisymm (Submodule.span_le.2 cV) Vc⟩

theorem exists_spans (U : Submodule k K) : ∃ b, FiniteDimensional k U → Spans b U := by
  by_cases f : FiniteDimensional k U
  exacts [(spans_empty.extend bot_le f).imp fun _ h _ => h.2, ⟨∅, f.elim⟩]

theorem exists_bases {L : ℕ} {S : ℕ → Submodule k K} (a : Antitone S) (z : S L = ⊥) (f : FiniteDimensional k (S 0)) :
    ∃ b : ℕ → Finset K, Antitone b ∧ ∀ j, Spans (b j) (S j) := by
  induction L generalizing S with
  | zero => exact ⟨fun _ => ∅, antitone_const, fun j => bot_unique (z ▸ a j.zero_le) ▸ spans_empty⟩
  | succ L ih =>
    obtain ⟨b, ab, s⟩ := ih (S := fun j => S (j + 1)) (fun _ _ _ => a (by omega)) z (Submodule.finiteDimensional_of_le (a zero_le_one))
    obtain ⟨c, sub, sc⟩ := (s 0).extend (a zero_le_one) f
    exact ⟨fun | 0 => c | j + 1 => b j, antitone_nat_of_succ_le fun | 0 => sub | j + 1 => ab j.le_succ, fun | 0 => sc | j + 1 => s j⟩

theorem Spans.independent [DecidableEq K] [Algebra ℝ K] {g : ℝ} (su : Spans u U) (s : Spans b V) (s' : Spans b' V') (sub : b' ⊆ b)
    (h : ∀ y ∈ V, g • y ∈ U → y ∈ V') : LinearIndependent k (Sum.elim ((↑) : u → K) fun y : ↥(b \ b') => g • y.1) := by
  have mem (c : Finset K) (a : c → k) : ∑ x, a x • x.1 ∈ Submodule.span k (c : Set K) :=
    sum_mem fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span x.2)
  obtain ⟨-, i, d⟩ := (linearIndepOn_id_union_iff (R := k) (disjoint_coe.2 (disjoint_sdiff (s := b') (t := b)))).1
    (by rw [← coe_union, union_sdiff_of_subset sub]; exact s.indep)
  refine Fintype.linearIndependent_iff.2 fun a e => ?_
  have comm (c : k) (y : K) : c • g • y = g • c • y := mul_smul_comm g c.1 y
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, comm, ← smul_sum] at e
  have z : ∑ y : ↥(b \ b'), a (.inr y) • y.1 = 0 := by
    refine Submodule.disjoint_def.1 d _ (s'.span.ge (h _ (s.span.le (Submodule.span_mono (coe_subset.2 sdiff_subset) (mem _ _))) ?_)) (mem _ _)
    rw [eq_neg_of_add_eq_zero_right e]; exact neg_mem (su.span.le (mem _ _))
  rw [z, smul_zero, add_zero] at e
  exact Sum.forall.2 ⟨Fintype.linearIndependent_iff.1 su.indep _ e, Fintype.linearIndependent_iff.1 i _ z⟩

end Many
open Many

theorem HasScales.realisable {K : Type} [Field K] [Algebra ℝ K] {k : Subfield K} {l} (h : HasScales k l) : ∃ C, Realisable k C := by
  classical
  refine ⟨192, fun S L R₀ R anti last d0 p₀ le => ?_⟩
  obtain ⟨b, ab, s⟩ := exists_bases anti last (.of_finrank_pos d0)
  choose gens sp using exists_spans (k := k)
  set d := finrank k (S 0)
  have bd : #(b 0) = d := (s 0).card
  have P₀ : 0 < R₀ * d := by positivity
  have LE : 2 * (R₀ * d) ≤ 2 * (R * d) := by gcongr
  have P : 0 < 2 * (R * d) := by omega
  have c₀ (j) : #(b j) ≤ R₀ * d := (card_le_card (ab j.zero_le)).trans (bd ▸ Nat.le_mul_of_pos_left _ p₀)
  have c (j) : #(b j) ≤ 2 * (R * d) := by have := c₀ j; omega
  have l₁ : 1 / 2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos two_pos]
  have l₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos two_pos]
  have cap (σ : Scale K) (δ) : δ * (σ.reading (b 0)).cap = δ * d * log 2 * σ.m * σ.t := by rw [σ.cap_reading_eq_card_mul_log, bd]; ring
  have low (σ : Scale K) {D} (c : #(b 0) ≤ D) : (σ.reading (b 0)).cap ≤ σ.level D :=
    calc _ ≤ (D * 48 * σ.m * σ.t : ℝ) := by rw [σ.cap_reading_eq_card_mul_log]; gcongr; linarith
      _ = _ := by push_cast [Scale.level]; ring
  have := h.neBot
  refine ⟨l.map fun σ => ⟨fun j => σ.reading (b j), σ.level (R₀ * d), σ.level (2 * (R * d)), σ.t,
    fun U => {u | FiniteDimensional k U ∧ |u| ≤ σ.unit (2 * (R * d)) ^ 50 ∧ σ.Kills (gens U) u}⟩, inferInstance, ?_, fun Q hQ => ?_,
    fun {j U g e δ} ⟨W, ⟨fW, dW⟩, mem⟩ lt => ?_, fun {U} ⟨f, dU⟩ => ?_, fun {j U g} ⟨f, dU⟩ mem Q δ hδ => ?_⟩ <;> simp only [eventually_map]
  · filter_upwards [h.tame (s 0).indep (c₀ 0) P₀] with σ tame
    refine ⟨low σ (c₀ 0), ?_, tame, ?_, ?_⟩
    · rw [cap]; push_cast [Scale.level]; nlinarith [show (0 : ℝ) ≤ R₀ * d * σ.m * σ.t by positivity]
    · unfold Scale.level; linarith [Nat.mul_le_mul_right (σ.m * σ.t) LE]
    · rw [cap]; push_cast [Scale.level]; nlinarith [show (0 : ℝ) ≤ R * d * σ.m * σ.t by positivity]
  · filter_upwards [(Set.finite_le_nat L).eventually_all.2 fun j _ => (h.tame (s j).indep (c j) P).and (h.full (s j).indep (c j) P (ε := Q⁻¹) (by positivity)),
      h.ample P, h.log_level P Q, h.le_t Q, h.le_m (Q / (d * log 2))] with σ all a lg t m
    have := a.m; have := a.t
    refine ⟨⟨by rw [σ.cap_reading_eq_card_mul_log, bd]; positivity, low σ (c 0), by rw [σ.cap_reading_eq_card_mul_log, (s L).card, last]; simp, fun j hj => (all j hj).1,
      fun j hj => (all j hj.2.le).2 _ ?_, fun j _ x y e => funext fun i => congrFun e (i.1, ⟨i.2, ab j.le_succ i.2.2⟩)⟩,
      fun j hj => .inr ⟨σ.t, rfl, lg, (all j hj).2 _ (inv_mul_eq_div ..).le⟩, t.trans (mod_cast a.t_le_level), lg, ?_⟩
    · simp only [σ.cap_reading_eq_card_mul_log]; gcongr; exact ab j.zero_le
    · rw [σ.cap_reading_eq_card_mul_log, bd]; gcongr; exact (div_le_iff₀' (by positivity)).1 m
  · have e0 : 0 ≤ e := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans dW) (mod_cast d0)
    have hη : 2 * #(gens W) * log 2 < δ * d * log 2 := by
      rw [(sp W fW).card]; gcongr ?_ * _; push_cast at lt; nlinarith [show (0 : ℝ) < d by positivity, show _ ≤ e * d from dW]
    simp only [cap]
    by_cases f : FiniteDimensional k U
    · refine (h.silent P (U := gens U) (fun y => ?_) hη).mono fun σ q => q _ fun _ hu => hu.2
      rw [Submodule.span_union, (sp U f).span, (sp W fW).span]; exact mem _ ((s j).span.le (Submodule.subset_span y.2))
    · exact (h.sharp (b j) (lt_of_le_of_lt (by positivity) hη)).mono fun σ q => ⟨q _ _, by simp [f, exp_nonneg]⟩
  · exact (h.sweep P₀ (sp U f).indep ((sp U f).card.trans_le (mod_cast dU)) (E := 2 * (R * d)) (by omega)).mono
      fun σ ⟨s, near, kill⟩ => ⟨s, near, Set.range_subset_iff.2 fun x => ⟨f, kill x⟩⟩
  have sub : b (j + 1) ⊆ b j := ab j.le_succ
  have cU : #(gens U) ≤ R * d := (sp U f).card.trans_le (mod_cast dU)
  have cb : #(b j \ b (j + 1)) ≤ R₀ * d := (card_le_card sdiff_subset).trans (c₀ j)
  have N : Fintype.card ↥(b j \ b (j + 1)) ≤ 2 * (R * d) := by rw [Fintype.card_coe]; omega
  filter_upwards [h.audible P sdiff_subset ((sp U f).independent (s j) (s _) sub mem) (by omega), h.ample P, h.log_level P Q,
    h.sharp (b j) (η := δ * d * log 2) (by positivity)] with σ ⟨v, small, kill, inj⟩ a lg sharp
  have X {x : ℝ} {i j} (h : x ≤ σ.unit (2 * (R * d)) ^ i) (le : i ≤ j) := h.trans (pow_le_pow_right₀ (σ.one_le_unit _) le)
  have size := abs_long_le a (a.card_le N) small
  refine ⟨.long σ.t v, ⟨_, _, _, v, rfl, lg, a.t_le_level, a.card_le_level N, fun i => ?_⟩, ?_, fun x => ?_,
    Set.range_subset_iff.2 fun x => ⟨f, X (size x) (by norm_num), kill x⟩, cap σ δ ▸ sharp _ _, inj⟩
  · exact (X (j := 48) (small i) (by norm_num)).trans (by rw [← σ.pow_level]; gcongr; norm_num)
  · rw [Push.entropy, ← Nat.card_eq_fintype_card, σ.cap_reading_eq_card_mul_log, σ.cap_reading_eq_card_mul_log]
    simp only [Push.long, Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_eq_finsetCard, Nat.cast_pow, log_pow]
    push_cast [cast_card_sdiff sub]; ring
  · rw [σ.rpow_level _ 24 (by norm_num)]; exact size x

end FiniteCoverTheory.Isolation
