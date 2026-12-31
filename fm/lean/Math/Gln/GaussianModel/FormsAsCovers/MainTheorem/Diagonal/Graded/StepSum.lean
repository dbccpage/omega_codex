import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.GradedPiece

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Seeds PartialClassEmbedding PartialClassEmbedding.Test Finset
open scoped ENNReal NNReal

theorem exists_excess {n} {A B : ℕ → ℝ≥0∞} {u e : ℕ → ℝ≥0} {F : ℝ≥0} {z : ℝ≥0∞} (le : ∀ i < n, A i ≤ B i) (low : ∀ i < n, u i ≤ A i + e i)
    (sum : ∑ i ∈ range n, B i + z ≤ ↑(∑ i ∈ range n, u i + F)) :
    ∃ x : ℕ → ℝ≥0, ↑(∑ i ∈ range n, x i) + z ≤ ↑(F + ∑ i ∈ range n, e i) ∧ ∀ i < n, B i ≤ u i + x i ∧ B i ≤ A i + x i := by
  have this (i) (l : i < n) : ∃ x : ℝ≥0, B i + e i = u i + x := by
    obtain ⟨x, k⟩ := exists_add_of_le ((low i l).trans (add_le_add_left (le i l) _))
    have := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.coe_ne_top (le_self_add.trans sum)) i (mem_range.2 l)
    lift x to ℝ≥0 using by rintro rfl; simp [this] at k
    exact ⟨x, k⟩
  choose! x k using this
  refine ⟨x, ENNReal.le_of_add_le_add_left (a := ↑(∑ i ∈ range n, u i)) ENNReal.coe_ne_top ?_, fun i l => ⟨le_self_add.trans (k i l).le,
    ENNReal.le_of_add_le_add_right (a := e i) (by simp) (by grw [k i l, low i l, add_right_comm])⟩⟩
  push_cast at sum ⊢
  grw [← add_assoc, ← add_assoc, ← sum, ← sum_add_distrib, ← sum_congr rfl fun i m => k i (mem_range.1 m), sum_add_distrib, add_right_comm]

theorem gauge_steps {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {K : ℕ → Submodule R V} (anti : Antitone K) {M M' : Submodule R V} (l : M' ≤ M) (n) :
    ∑ i ∈ range n, G (M ⊓ K i) (M' ⊓ K i ⊔ K (i + 1)) + G (M ⊓ K n) M' ≤ G M M' := by
  induction n with
  | zero => simpa using G.mono_left inf_le_left
  | succ n i =>
    grw [← i, sum_range_succ, add_assoc]; gcongr _ + ?_
    have a := anti n.le_succ
    rw [← sup_of_le_right (inf_le_inf_left M a), G.sup_left _ _ M', sup_of_le_right (inf_le_inf_left M a), add_comm, ← G.self_inf _ (_ ⊔ M')]
    gcongr _ + G _ ?_
    rintro _ ⟨⟨-, k⟩, m⟩
    obtain ⟨u, x, v, y, rfl⟩ := Submodule.mem_sup.1 m
    exact add_mem (Submodule.mem_sup_right x.2) (Submodule.mem_sup_left ⟨y, (add_mem_cancel_left (a x.2)).1 k⟩)

namespace Pairing.Product

variable {P R N : Type} [Divisors P] {d : ℕ} {X : Model P d} {H : (convex P).Convex} [Ring R] [BigLength R] [AddCommGroup N] [Module R N] {S : Pairing X}
  [Module S.Φ N] [SMulCommClass S.Φ R N] (Q : S.Product R N) (T : Test (X.self.all.axes H)) {A : Set Site} (j : Zone X A) (δ : ℝ) (core : Submodule R Q.A)
  (η : ℝ≥0) (ℓ : ℕ → ℝ≥0) (a : ℝ)

local notation "𝐡" => Tests.Space.polar H
local notation "𝔤" => ParametrisedFamilies.gauge R

structure Starts (W W' : Submodule S.Φᵐᵒᵖ S.U) (r f : ℝ≥0) (M : Deg H → Submodule R Q.A) : Prop where
  lattice : IsLattice (Q.act <| S.x <| j.hom ·) M
  sub (g) : M g ≤ Q.whole W
  pos : 0 < f
  error : r * η ≤ f
  first : 𝔤 (core ⊓ Q.whole W) (M 0 ⊔ Q.whole W') ≤ f
  size : 𝔤 (M (δ • 𝐡)) (Q.whole W') ≤ r * ℓ 0 + f

variable (H) in
def Fills (b K : ℕ) (W W' : Submodule S.Φᵐᵒᵖ S.U) (r : ℝ≥0) : Prop := ∀ ⦃f⦄ ⦃M : Deg H → _⦄, Q.Starts j δ core η ℓ W W' r f M →
  ∀ n ≤ b, r * ℓ n ≤ 𝔤 (M (n • 𝐡 + δ • 𝐡)) (Q.whole W') + ↑(K * f)

def Passes (b K : ℕ) (θ : Twist X) (W W' : Submodule S.Φᵐᵒᵖ S.U) (r : ℝ≥0) : Prop := ∀ (o : S.Off A W') ⦃f M⦄, Q.Starts j δ core η ℓ W W' r f M →
  (∀ n ≤ K, 𝔤 (M (n • 𝐡 + δ • 𝐡)) (Q.whole W') ≤ r * ℓ n + f) →
    T.Has ((Q.isAction_left j o).exact H θ).hom b (fun g => (M (g + δ • 𝐡)).map (Q.whole W').mkQ) (K * f) a

structure IsFlag (n : ℕ) (W W' : ℕ → Submodule S.Φᵐᵒᵖ S.U) (U : Submodule S.Φᵐᵒᵖ S.U) (r : ℕ → ℝ≥0) : Prop where
  anti : Antitone W
  base (i) : U ≤ W i
  bot : S.Off A U
  off (i) : S.Off A (W i)
  le : ∀ i < n, W (i + 1) ≤ W' i ∧ S.Off A (W' i)
  large : ∀ i < n, r i * ℓ 0 ≤ 𝔤 (core ⊓ Q.whole (W i)) (Q.whole (W' i)) + r i * η

namespace IsFlag
variable {Q T j δ core η ℓ a} {n b K K' : ℕ} {W W' : ℕ → Submodule S.Φᵐᵒᵖ S.U} {U : Submodule S.Φᵐᵒᵖ S.U} {r : ℕ → ℝ≥0} (h : Q.IsFlag (A := A) core η ℓ n W W' U r)
include h

theorem total (M) : ∑ i ∈ range n, 𝔤 ((M ⊔ Q.whole U) ⊓ Q.whole (W i)) (Q.whole (W (i + 1))) + 𝔤 ((M ⊔ Q.whole U) ⊓ Q.whole (W n)) (Q.whole U) ≤ 𝔤 M (Q.whole U) := by
  grw [← (𝔤).sup_self M, ← gauge_steps 𝔤 (K := (Q.whole <| W ·)) (fun _ _ l => Q.whole_mono (h.anti l)) le_sup_right n]
  gcongr; exact sup_le (inf_le_left.trans (Q.whole_mono (h.base _))) le_rfl

variable (pos : 0 ≤ δ • H.1)
include pos

theorem exists_starts {F} {M : Deg H → _} (s : Q.Starts j δ core η ℓ (W 0) U (∑ i ∈ range n, r i) F M) : ∃ f : ℕ → ℝ≥0, ∑ i ∈ range n, f i ≤ 6 * F ∧
    ∀ i < n, ∀ e ≥ f i, Q.Starts j δ core η ℓ (W i) (W' i) (r i) e fun g => (M g ⊔ Q.whole U) ⊓ Q.whole (W i) := by
  obtain ⟨y, few, first⟩ := exists_excess (A := 0) (u := 0) (e := 0) (F := F) (by simp) (by simp) ((gauge_steps 𝔤 (K := (Q.whole <| W ·))
    (fun _ _ l => Q.whole_mono (h.anti l)) le_sup_right n).trans (((𝔤).sup_self ..).trans_le (s.first.trans (by simp))))
  replace first (i) (l : i < n) : 𝔤 (core ⊓ Q.whole (W i)) ((M 0 ⊔ Q.whole U) ⊓ Q.whole (W i) ⊔ Q.whole (W' i)) ≤ y i := ((𝔤).mono
    (le_inf (le_sup_of_le_left (inf_le_inf_left _ (Q.whole_mono (h.anti i.zero_le)))) inf_le_right) (sup_le_sup_left (Q.whole_mono (h.le i l).1) _)).trans
      ((first i l).1.trans (by simp))
  have up : M 0 ≤ M (δ • 𝐡) := fun v m => by simpa using s.lattice (b := δ • 𝐡) 1 (one_mem_secs_of_nonneg (by simpa using! pos)) v m
  obtain ⟨x, small, size⟩ := exists_excess (u := (r · * ℓ 0)) (e := fun i => y i + r i * η) (F := F) (fun i l => (𝔤).anti_right (Q.whole_mono (h.le i l).1))
    (fun i l => by push_cast; grw [h.large i l, (𝔤).triangle (core ⊓ _), first i l, (𝔤).sup_self, up]; exact le_of_eq (by ring))
    ((h.total _).trans (s.size.trans (by simp [sum_mul])))
  replace few := ENNReal.coe_le_coe.1 (le_self_add.trans few)
  replace small := ENNReal.coe_le_coe.1 (le_self_add.trans small)
  refine ⟨fun i => r i * η + y i + x i + F / n, ?_, fun i l e k => ?_⟩
  · simp only [sum_add_distrib, ← sum_mul, Pi.zero_apply, sum_const, card_range, nsmul_eq_mul, mul_zero, add_zero] at few small ⊢
    grw [small, few, s.error, show n * (F / n) ≤ F by rw [mul_div_left_comm]; exact mul_le_of_le_one_right' (div_self_le_one _)]; exact le_of_eq (by ring)
  have := s.pos
  have := Nat.zero_lt_of_lt l
  refine ⟨fun _ _ t m v x => ⟨?_, Q.whole_keeps ((h.off i).keeps (j.x_mem m).1 (j.x_mem m).2) x.2⟩, fun _ => inf_le_right, lt_of_lt_of_le (by positivity) k,
    (le_add_right (le_add_right le_self_add)).trans k, (first i l).trans (mod_cast (le_add_right (le_add_right le_add_self)).trans k), ?_⟩
  · exact (sup_le (fun v x => Submodule.mem_sup_left (s.lattice t m v x)) fun v x => Submodule.mem_sup_right
      (Q.whole_keeps (h.bot.keeps (j.x_mem m).1 (j.x_mem m).2) x) : _ ≤ (_ ⊔ Q.whole U).comap (Q.act (S.x (j.hom t)))) x.1
  · grw [← (h.le i l).1, (size i l).1, ← k.le]; push_cast; gcongr; exact le_add_right le_add_self

theorem fills (each : ∀ i < n, Q.Fills H j δ core η ℓ b K (W i) (W' i) (r i)) : Q.Fills H j δ core η ℓ b (K * 6) (W 0) U (∑ i ∈ range n, r i) := fun F M s k l => by
  obtain ⟨f, few, starts⟩ := h.exists_starts pos s
  grw [← h.total, ← le_self_add (b := 𝔤 _ (Q.whole U)), Nat.cast_mul, mul_assoc, Nat.cast_ofNat, ← few, mul_sum, ENNReal.ofNNReal_finsetSum, ENNReal.ofNNReal_finsetSum, sum_mul,
    ← sum_add_distrib]
  exact sum_le_sum fun i m => have o := mem_range.1 m; by grw [each i o (starts i o _ le_rfl) k l, (h.le i o).1]

set_option maxHeartbeats 400000 in
theorem passes [NeZero d] [Algebra ℚ R] (plain : T.IsPlain) {θ} {a : ℕ → ℝ} (far : next d (next d b) ≤ K) (fill : ∀ i < n, Q.Fills H j δ core η ℓ K K' (W i) (W' i) (r i))
    (each : ∀ i < n, Q.Passes T j δ core η ℓ (a i) (next d (next d b)) K θ (W i) (W' i) (r i)) :
    Q.Passes T j δ core η ℓ (∑ i ∈ range n, a i) b (next d b * (next d (next d b) * (K * (6 + (K + 1) * (1 + K' * 6))))) θ (W 0) U (∑ i ∈ range n, r i) := fun o F M s size => by
  obtain ⟨⟨f, few, starts⟩, p, q⟩ := And.intro (h.exists_starts pos s) (And.intro (lt_next (r := d) (b := b)) (lt_next (r := d) (b := next d b)))
  choose! x small near using fun k (l : k ≤ K) => exists_excess (u := (r · * ℓ k)) (e := (K' * f ·)) (F := F) (fun i l => (𝔤).anti_right (Q.whole_mono (h.le i l).1))
    (fun i m => fill i m (starts i m _ le_rfl) k l) ((h.total _).trans ((size k (l.trans (((Nat.le_mul_of_pos_right K (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by lia))).trans (Nat.le_mul_of_pos_left _ (by lia))))).trans (by simp [sum_mul])))
  replace small (k l) := (small k l).trans (ENNReal.coe_le_coe.2 (show _ ≤ (1 + K' * 6) * F by grw [← mul_sum, few]; exact le_of_eq (by ring)))
  have part (i k) (l : k ≤ K) : x k i ≤ f i + ∑ k ∈ range (K + 1), x k i := le_add_left (single_le_sum_of_canonicallyOrdered (f := (x · i)) (mem_range_succ_iff.2 l))
  have mk {W D t} (o : S.Off A W) (m : t ∈ secs X D) := onQuot_mk (Q.whole_keeps (o.keeps (j.x_mem m).1 (j.x_mem m).2))
  have keeps {W} {M : Deg H → _} (o : S.Off A W) (k : IsLattice (Q.act <| S.x <| j.hom ·) M) :
      Keeps (X.self.all.deg H) ((Q.isAction_left j o).exact H θ).hom fun g => (M (g + δ • 𝐡)).map (Q.whole W).mkQ :=
    (IsAction.keeps _).2 fun _ _ s m _ ⟨v, x, e⟩ => ⟨_, k _ (by simpa using θ.2 m) v x, e ▸ (mk o (θ.2 m) v).symm⟩
  have commutes {W W'} (o : S.Off A W) (o' : S.Off A W') (l : W ≤ W') := IsAction.commutes (φ := Submodule.factor (Q.whole_mono l)) ((Q.isAction_left j o).exact H θ)
    ((Q.isAction_left j o').exact H θ) fun _ _ m => Submodule.linearMap_qext _ (LinearMap.ext fun v => (congrArg _ (mk o (θ.2 m) v)).trans (mk o' (θ.2 m) v).symm)
  have inf (M : Submodule R Q.A) (i) : M.map (Q.whole U).mkQ ⊓ (Q.whole (W i)).map (Q.whole U).mkQ = ((M ⊔ Q.whole U) ⊓ Q.whole (W i)).map (Q.whole U).mkQ := by
    rw [inf_comm, Submodule.map_inf_eq_map_inf_comap, Submodule.comap_map_mkQ, inf_comm, sup_comm]
  let L (i : ℕ) := if i = 0 then ⊤ else (Q.whole (W i)).map (Q.whole U).mkQ
  replace inf (g i) : (M g).map (Q.whole U).mkQ ⊓ L i = _ := Eq.trans (by unfold L; split <;> simp_all [Submodule.map_mono (s.sub g), -inf]) (inf (M g) i)
  have one {k : ℕ} {e : ℝ≥0} (z : 0 < k) : e ≤ k * e := le_mul_of_one_le_left' (mod_cast z)
  convert (acts_of_plain plain _).has_sum (b := b) (m := n) (K := L) (u := a) (η := next d (next d b) * (K * ((6 + (K + 1) * (1 + K' * 6)) * F)))
    (ε := fun i => next d (next d b) * (K * (f i + ∑ k ∈ range (K + 1), x k i))) (keeps o s.lattice) ⟨rfl, fun i => ?_, fun i => commutes o (h.off _) (h.base (i + 1))⟩
    (fun k l => ?_) (fun i l => ?_) ?_ using 1
  · push_cast; ring
  · simp only [L, Submodule.ker_mapQ, Submodule.comap_id, i.succ_ne_zero, ite_false, right_eq_inf]
    split; exacts [le_top, Submodule.map_mono (Q.whole_mono (h.anti i.le_succ))]
  · grw [show (X.self.all.axes H).h = 𝐡 from rfl, inf, (𝔤).map_bot, Submodule.ker_mkQ, le_add_self.trans (small k (by lia)), ← one (k := K) (by lia), ← one (k := next ..) (by lia)]
    gcongr ↑(?_ * F); exact le_add_left (le_mul_of_one_le_left' (by simp))
  · simp only [inf, ← Submodule.map_comp, Submodule.factor_comp_mk]
    refine .pull ?_ (keeps (h.off _) (starts i l _ le_rfl).lattice) (commutes (h.off _) (h.le i l).2 (h.le i l).1) (acts_of_plain plain _) fun k m => ?_
    · simp only [← Submodule.map_comp, Submodule.factor_comp_mk]
      exact each i l (h.le i l).2 (starts i l _ le_self_add) fun k m => by grw [← (h.le i l).1, (near k m i l).1, ← part i k m]; rfl
    have e := (𝔤).map_add_ker (Submodule.factor (Q.whole_mono (h.le i l).1)) (((M (k • 𝐡 + δ • 𝐡) ⊔ Q.whole U) ⊓ Q.whole (W i)).map (Submodule.mkQ _))
    simp only [← Submodule.map_comp, Submodule.factor_comp_mk, (𝔤).map_bot, Submodule.ker_mkQ] at e
    obtain ⟨u, v⟩ := near k (by lia) i l
    rw [← e] at u v
    exact (ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (by finiteness) (le_self_add.trans u)) v).trans (mod_cast (part i k (by lia)).trans (one (by lia)))
  · rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_comm]
    grw [few, sum_le_sum fun k m => ENNReal.coe_le_coe.1 (le_self_add.trans (small k (mem_range_succ_iff.1 m))), sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by push_cast; ring)

end IsFlag

end Pairing.Product

end FormsAsCovers.Summit.Diagonal
