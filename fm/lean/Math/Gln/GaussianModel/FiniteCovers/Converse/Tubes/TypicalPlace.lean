import Gln.GaussianModel.FiniteCovers.Converse.Tubes.StripTwistedReading
import Gln.GaussianModel.FiniteCovers.Converse.Tubes.StripChains

noncomputable section
namespace FiniteCoverTheory.Converse.Tubes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Topology
open GaussianFoundations.Rules (IsOpenProfile mass)

def Mostly {ι : Type} (s : Finset ι) (w : ι → ℝ) (θ : ℝ) (P : ι → Prop) : Prop := ∀ t ⊆ s, (∀ i ∈ t, ¬P i) → ∑ i ∈ t, w i ≤ θ

namespace Mostly
variable {ι κ : Type} {s : Finset ι} {w : ι → ℝ} {θ θ' : ℝ} {P Q : ι → Prop}

theorem mono (h : Mostly s w θ P) (l : θ ≤ θ') (k : ∀ i, P i → Q i) : Mostly s w θ' Q := fun t a b => (h t a fun i m => mt (k i) (b i m)).trans l

theorem and (h : Mostly s w θ P) (k : Mostly s w θ' Q) : Mostly s w (θ + θ') fun i => P i ∧ Q i := fun t a b => by
  classical
  rw [← t.sum_filter_not_add_sum_filter P]
  exact add_le_add (h _ (by grind) (by grind)) (k _ (by grind) (by grind))

theorem all {r : Finset κ} {P : κ → ι → Prop} (h : ∀ k ∈ r, Mostly s w θ (P k)) : Mostly s w (r.card * θ) fun i => ∀ k ∈ r, P k i := by
  induction r using Finset.cons_induction with
  | empty => intro t _ b; simp [Finset.eq_empty_of_forall_notMem (s := t) (by simpa using b)]
  | cons k r n ih => exact ((h k (by simp)).and (ih (by grind))).mono (by simp; linarith) (by grind)

theorem exists_pos (h : Mostly s w θ P) (l : θ < ∑ i ∈ s, w i) : ∃ i ∈ s, 0 < w i ∧ P i := by
  by_contra! n
  linarith [h {i ∈ s | 0 < w i} (by grind) (by grind), s.sum_filter_not_add_sum_filter (0 < w ·) w,
    Finset.sum_nonpos (s := {i ∈ s | ¬0 < w i}) (f := w) (by grind)]

theorem markov {K n : ℕ} {w μ f : ℕ × ℕ → ℝ} {A M : ℝ} (p : 0 < M) (a : ∀ i, 0 ≤ w i) (b : ∀ i, 0 ≤ f i) (l : ∀ i, i.1 < K → w i / 5000 ≤ μ i)
    (h : ∀ k < K, ∑ τ ∈ .range n, μ (k, τ) * f (k, τ) ≤ A) : Mostly (.range K ×ˢ .range n) w (K * (5000 * A / M)) (f · ≤ M) := fun t s bad => by
  have l (i) (m : i ∈ Finset.range K ×ˢ Finset.range n) := l i (by grind)
  have : ∑ i ∈ t, w i / 5000 * M ≤ ∑ i ∈ .range K ×ˢ .range n, μ i * f i :=
    (Finset.sum_le_sum fun i m => mul_le_mul (l i (s m)) (not_le.1 (bad i m)).le p.le (by linarith [l i (s m), a i])).trans
      (Finset.sum_le_sum_of_subset_of_nonneg s fun i m _ => mul_nonneg (by linarith [l i m, a i]) (b i))
  grw [Finset.sum_product, Finset.sum_le_card_nsmul (.range K) _ A fun k m => h k (Finset.mem_range.1 m), ← Finset.sum_mul, ← Finset.sum_div] at this
  rw [← mul_div_assoc, le_div_iff₀ p]; simp only [Finset.card_range, nsmul_eq_mul] at this; linarith

end Mostly

theorem sum_rise_zero_le {α γ : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice γ] [BoundedOrder γ] [RankLattice γ] {K : ℕ → γ}
    {y : GaussianFoundations.Flag α} (z : ∀ i, GaussianFoundations.Flag (Jets (K i))) {n : ℕ} {μ : ℕ → ℝ} (e : ∀ i, FiniteCoverTheory.cork (K i) = μ i)
    (h : ∀ t, ∑ i ∈ .range n, FiniteCoverTheory.cork (z i t).1 ≤ FiniteCoverTheory.cork (y t)) : ∑ i ∈ .range n, μ i * rise 0 (z i) ≤ ‖y‖ ^ 2 := by
  refine (sum_rise_le (y' := fun _ => 0) fun a b => ?_).trans (rise_zero_le y)
  by_cases l : a ≤ 0
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) ((h b).trans_eq ?_) <;> rw [Flag.zero_apply, ite_eq_left l, excess_top_left₂]
    rw [← e, FiniteCoverTheory.cork.eq_1 (z i b), mul_sub, Jets.corank_mul_rank, Jets.corank_mul_rank, sub_sub_sub_cancel_right]; rfl
  · simp [Flag.zero_apply, l, exc]

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Scene L Z)

theorem mem_of_slab_ne_zero {h : ℝ} {U : Set Z} {z} (n : constIndicatorProfile h U z ≠ 0) : z ∈ U := mem_of_indicator_ne_zero (f := fun _ => h) n

structure Spot {J : ℕ} {x ρ : ℝ} (g : Grid J x ρ) (v : L.Place) (t : ℝ) (F : Leaf S.gauss) (T : ℕ → Set Z) : Prop where
  regular : RegularPlace v
  isLocal : S.c.IsLocal v (S.c.κ v)
  periods : ∀ z ∈ S.c.stab v, z ∈ S.gauss.H → ∃ s, z = F.j s
  pos : 0 < t
  lt : .ofReal t < S.c.κ v (above S.gauss g.periods)
  tube (i : ℕ) : F.IsTube (T i)
  disjoint : Pairwise fun i k => Disjoint (T i) (T k)
  fill : ∃ n, size S.gauss univ / 2 < ∑ i ∈ .range n, size S.gauss (T i)

namespace Grid
variable {J : ℕ} {x ρ : ℝ} (g : Grid J x ρ) (T : ℕ → Set Z)

abbrev part (i : ℕ) (p : ℕ × ℕ) : Set Z := T p.2 ∩ above S.gauss (g.strip p.1 i)

abbrev core (p : ℕ × ℕ) : Z → ℝ := constIndicatorProfile ((1 - J * ρ) * x) (g.part S T 0 p)

include g in
theorem thin : 1 - J * ρ ∈ Icc (1 / 2) 1 := have ⟨_, _⟩ := g.mul_mem le_rfl; ⟨by linarith, by linarith⟩

end Grid

namespace Spot
variable {S} {J k i : ℕ} {x ρ t η δ M N : ℝ} {g : Grid J x ρ} {v : L.Place} {F : Leaf S.gauss} {T : ℕ → Set Z} {V Λ : L.SubspaceFlag} {Ξ : Z → L.SubspaceFlag}
  (X : Spot S g v t F T)
include X

theorem depth_pos : 0 < ρ * x * t := mul_pos (mul_pos g.pos g.x_pos) X.pos

theorem piece (h : k < x) (l : i ≤ J) (τ) : IsPiece (g.part S T i (k, τ)) := (g.isPiece _ h l).inter (X.tube τ).isOpen

theorem full (h : k < x) (l : i ≤ J) (τ) : mass (constIndicatorProfile x (g.part S T i (k, τ))) ∈ Icc (size S.gauss (T τ) / 5000) (1 / 2) := by
  simpa only [one_mul] using g.mass_mem (X.tube τ) h l (c := 1) (by norm_num)

theorem open_core (h : k < x) (τ) : IsOpenProfile (g.core S T (k, τ)) :=
  (X.piece h J.zero_le τ).profile (mul_nonneg (by linarith [g.thin.1]) g.x_pos.le)

theorem apart {c : ℝ} (h : k < x) (l : i ≤ J) (m : c ∈ Icc (1 / 2) 1) (Y n) :
    ∑ τ ∈ .range n, FiniteCoverTheory.cork (Y ⊔ kernelReduction S v (ρ * x * t) (constIndicatorProfile (c * x) (g.part S T i (k, τ)))) ≤ FiniteCoverTheory.cork Y :=
  sum_jetCorank_le X.regular X.depth_pos X.periods X.tube X.disjoint (g.isPiece S.gauss h l) (fun _ ⟨_, _, e⟩ => mem_of_exp e)
    (mul_nonneg (by linarith [m.1]) g.x_pos.le) (by simpa only [univ_inter] using (g.mass_mem (F := F) ⟨isOpen_univ, fun _ => id⟩ h l m).2) Y n

theorem mostly_contains (c : S.Contains x 1 δ V Ξ) (p : 0 < η) (l : i ≤ J) (n) :
    Mostly (.range ⌈x⌉₊ ×ˢ .range n) (fun p => size S.gauss (T p.2)) (⌈x⌉₊ * (5000 * δ / η)) fun p =>
      1 - η ≤ pair (V.map (jet (S.c.kernel 1 (constIndicatorProfile x (g.part S T i p))))) (cellFlag (S.c.kernel 1) (constIndicatorProfile x (g.part S T i p)) Ξ) := fun s sub bad => by
  have lt {p} (m : p ∈ s) : p.1 < x := Nat.lt_ceil.1 (Finset.mem_range.1 (Finset.mem_product.1 (sub m)).1)
  have vol {p} (m : p ∈ s) : volume.real (g.part S T i p) * x ∈ Icc (size S.gauss (T p.2) / 5000) (1 / 2) :=
    Marks.mass_constIndicatorProfile (X.piece (lt m) l p.2).isOpen ▸ X.full (lt m) l p.2
  have := le_trans (a := ∑ p ∈ s, size S.gauss (T p.2) / 5000 / x * η) (Finset.sum_le_sum fun q m => by
    exact mul_le_mul ((div_le_iff₀ g.x_pos).2 (vol m).1) (by linarith [not_le.1 (bad q m)]) p.le measureReal_nonneg) <|
    c _ s (g.part S T i) (fun p m q m' ne => by
      by_cases c : p.2 = q.2
      · exact (g.disjoint _ (lt m) (lt m') l fun k => ne (Prod.ext k c)).mono inter_subset_right inter_subset_right
      · exact (X.disjoint c).mono inter_subset_left inter_subset_left)
      fun p m => ⟨(X.piece (lt m) l p.2).isOpen, (X.piece (lt m) l p.2).subset, by linarith [(vol m).2]⟩
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div, div_mul_eq_mul_div, div_le_iff₀ g.x_pos] at this
  rw [← mul_div_assoc, le_div_iff₀ p]
  linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil x) (show 0 ≤ δ from c _ ∅ (g.part S T i) (by simp) (by simp))]

theorem mostly_bounded (c : ‖V‖ ^ 2 ≤ N) (p : 0 < M) (l : i ≤ J) (n) :
    Mostly (.range ⌈x⌉₊ ×ˢ .range n) (fun p => size S.gauss (T p.2)) (⌈x⌉₊ * (5000 * N / M)) fun p =>
      rise 0 (V.map (jet (S.c.kernel 1 (constIndicatorProfile x (g.part S T i p))))) ≤ M := by
  refine Mostly.markov (μ := fun p => mass (constIndicatorProfile x (g.part S T i p))) p (fun _ => size_nonneg _) (fun _ => rise_nonneg ..)
    (fun p h => (X.full (Nat.lt_ceil.1 h) l p.2).1) fun k h => ?_
  rw [Nat.lt_ceil] at h
  refine (sum_rise_zero_le (y := V.map (redMap v (ρ * x * t))) (fun τ => V.map (jet (S.c.kernel 1 (constIndicatorProfile x (g.part S T i (k, τ))))))
    (fun τ => (fibred ((X.piece h l τ).profile g.x_pos.le) (X.full h l τ).2).jetCorank_eq_mass_div₂.trans (div_one _)) fun r => le_trans
      (Finset.sum_le_sum fun τ _ => ?_) (X.apart h l (c := 1) (by norm_num) _ n)).trans (by rwa [(isSpec_redMap ..).norm])
  rw [one_mul]
  exact le_of_eq_of_le (by simp [FiniteCoverTheory.cork]) (jetCorank_anti ((redMap v (ρ * x * t)).le_sup (V r) _))

theorem mostly_opposite (c : ‖V.map (redMap v (ρ * x * t)) + Λ.map (redMap v (ρ * x * t))‖ ^ 2 ≤ N) (p : 0 < M) (n) :
    Mostly (.range ⌈x⌉₊ ×ˢ .range n) (fun p => size S.gauss (T p.2)) (⌈x⌉₊ * (5000 * N / M)) fun p =>
      rise 0 (V.map (down S v (ρ * x * t) (g.core S T p)) + Λ.map (down S v (ρ * x * t) (g.core S T p))) ≤ M := by
  refine Mostly.markov (μ := fun p => mass (g.core S T p)) p (fun _ => size_nonneg _) (fun _ => rise_nonneg ..)
    (fun p h => (g.mass_mem (X.tube _) (Nat.lt_ceil.1 h) J.zero_le g.thin).1) fun k h => ?_
  rw [Nat.lt_ceil] at h
  refine (sum_rise_zero_le _ (fun τ => corank_redK_eq_mass (X.open_core h τ) (g.mass_mem (X.tube τ) h J.zero_le g.thin).2) fun r => le_trans
    (Finset.sum_le_sum fun τ _ => jetCorank_anti ?_) (X.apart h J.zero_le g.thin _ n)).trans c
  have := map_add_le (y := V.map (redMap v _)) (z := Λ.map (redMap v _)) (f := jet (kernelReduction S v (ρ * x * t) (g.core S T (k, τ)))) fun _ _ => jet_sup ..
  rw [Flag.map_map, Flag.map_map] at this
  exact this r

theorem share (e : η ∈ Icc 0 1) (narrow : 3 * (J * ρ) ≤ η ^ 2) (h : k < x) (l : i ≤ J) (τ) :
    (1 - η ^ 2) * mass (constIndicatorProfile x (g.part S T i (k, τ))) ≤ mass (g.core S T (k, τ)) := by
  have u := (g.mul_mem le_rfl).1
  have A := g.mass_eq (X.tube τ) h l 1
  have B := g.mass_eq (X.tube τ) h J.zero_le (1 - J * ρ)
  rw [one_mul] at A
  have : (1 - η ^ 2) * (1 + i * ρ) ^ 2 ≤ 1 - J * ρ := by
    have := g.pos
    have : 0 ≤ 1 - η ^ 2 := sub_nonneg.2 (pow_le_one₀ e.1 e.2)
    refine le_trans (b := (1 - η ^ 2) * (1 + J * ρ) ^ 2) (by gcongr) ?_
    grw [← narrow]; linarith [pow_nonneg u 2, pow_nonneg u 3]
  simp only [Grid.core, Grid.part, A, B, Nat.cast_zero]
  linarith [mul_le_mul_of_nonneg_right this (size_nonneg (G := S.gauss) (T τ))]

omit X in
theorem bounds {U} (G : S.IsGlobal δ V) (n : 0 ≤ δ) (u : IsPiece U) (p : 0 ≤ x) (m : mass (constIndicatorProfile x U) ∈ Ioc 0 (1 / 2)) :
    rise (V.map (jet (S.c.kernel 1 (constIndicatorProfile x U)))) 0 ≤ ‖V‖ ^ 2 + 2 * δ ∧ (V.map (jet (S.c.kernel 1 (constIndicatorProfile x U)))).mean ≤ V.mean + 2 * δ := by
  obtain ⟨R, one, scores, steps⟩ := G.out
  have top := ((fibred (S := S) (u.profile p) m.2).rk_jets_top m.1).trans (show 1 = rk (⊤ : L.Sub Unit) by simp)
  have share (r) : rk (V.map (jet (S.c.kernel 1 (constIndicatorProfile x U))) r) ≤ rk (V r) + δ / R ^ 4 := by
    rw [map_apply, rk_jet]; exact (steps r).2.2 _ (u.profile p) (fun _ n => u.subset (mem_of_slab_ne_zero n)) m.2
  have pow (j) (l : j ≤ 4) : R ^ j * (δ / R ^ 4) ≤ δ := by grw [pow_le_pow_right₀ one l]; exact le_of_eq (by field)
  exact ⟨(rise_le_of_rk top (by positivity) share (by linarith) (scores.map _)).trans (by linarith [pow 2 (by norm_num)]),
    (mean_le_of_rk top (by positivity) share (by linarith) scores (scores.map _)).trans (by linarith [pow 1 (by norm_num)])⟩

theorem meets (G : S.IsGlobal δ V) (n : 0 ≤ δ) (small : 2 * δ ≤ η) (e : η ≤ 1) (narrow : 3 * (J * ρ) ≤ η ^ 2) (normV : ‖V‖ ^ 2 ≤ N) (h : k < x) (l : i ≤ J)
    {τ} (big : 0 < size S.gauss (T τ)) : letI φ := constIndicatorProfile x (g.part S T i (k, τ))
      1 - η ≤ pair (V.map (jet (S.c.kernel 1 φ))) (cellFlag (S.c.kernel 1) φ Ξ) ∧ rise 0 (V.map (jet (S.c.kernel 1 φ))) ≤ M →
        Meets S v (ρ * x * t) (g.core S T (k, τ)) φ η √(M + N + 1) V Ξ := fun a => by
  have m := X.full h l τ
  have b := bounds G n (X.piece h l τ) g.x_pos.le ⟨lt_of_lt_of_le (by positivity) m.1, m.2⟩
  refine ⟨(X.piece h l τ).profile g.x_pos.le, m.2, g.kernelReduction_slab_strip_le X.regular X.isLocal X.periods X.pos X.lt (X.tube τ) h l,
    X.share ⟨by linarith, e⟩ narrow h l τ, Real.le_sqrt_of_sq_le ?_, by linarith [b.2], a.1⟩
  rw [← d2_zero, ← rise_add_rise]; linarith [a.2, b.1]

end Spot

theorem exists_meets (J : ℕ) (B : ℝ) : ∃ M > 0, max B 0 + 1 ≤ M ^ 2 ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 2), ∃ δ ∈ Ioc 0 η,
    ∀ {x ρ δ' V Λ Ξ label v t F T} {g : Grid J x ρ}, 3 * (J * ρ) ≤ η ^ 2 → S.Picture x B δ' V Λ Ξ label → δ' ≤ δ → Spot S g v t F T →
      letI a := ρ * x * t
      (∀ j, ‖V.map (redMap v a) + (Λ j).map (redMap v a)‖ ^ 2 ≤ 15 * δ ^ 2) → ∃ k τ : ℕ, k < x ∧ 0 < size S.gauss (T τ) ∧ ∃ β, IsOpenProfile β ∧
        mass β ∈ Ioc 0 (1 / 2) ∧ (∀ i ≤ J, Meets S v a β (constIndicatorProfile x (T τ ∩ above S.gauss (g.strip k i))) η M V Ξ) ∧
          ∀ j, rise 0 (V.map (down S v a β) + (Λ j).map (down S v a β)) ≤ η ^ 2 := by
  have σ := size_pos S.gauss
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * (max B 0 + 2) := ⟨_, rfl⟩
  have pN : 0 < N := by rw [hN]; positivity
  obtain ⟨M, pM, hM⟩ : ∃ M > 0, (J + 1) * (5000 * N / M) = size S.gauss univ / 4 := ⟨20000 * (J + 1) * N / size S.gauss univ, by positivity, by field⟩
  refine ⟨√(M + N + 1), by positivity, by rw [Real.sq_sqrt (by positivity)]; linarith [le_max_right B 0], fun η ⟨pη, e⟩ => ?_⟩
  obtain ⟨δ, fit, pδ, lδ⟩ := ((((Continuous.tendsto (f := fun δ : ℝ => (J + 1) * (5000 * δ / η) + 2 * (5000 * (15 * δ ^ 2) / η ^ 2))
    (by fun_prop) 0).eventually_lt_const (u := size S.gauss univ / 4) (by simpa using σ)).filter_mono nhdsWithin_le_nhds).and
      (Ioc_mem_nhdsGT (half_pos pη))).exists
  refine ⟨δ, ⟨pδ, by linarith⟩, fun {x ρ δ' V Λ Ξ label v t F T g} narrow P le X opp => ?_⟩
  have normV : ‖V‖ ^ 2 ≤ N := by
    linarith [Flag.norm_add_sq V (Λ 0), neg_le_of_abs_le (abs_pair_le V (Λ 0)), SlidingFunctions.Averages.sq_norm_le (P.moment 0), sq_nonneg (‖V‖ - 2 * ‖Λ 0‖),
      pow_le_one₀ (n := 2) (Flag.norm_nonneg _) ((P.opposite 0).trans (by linarith))]
  obtain ⟨n, fill⟩ := X.fill
  obtain ⟨⟨k, τ⟩, m, big, a, b⟩ := ((Mostly.all (r := .Iic J) fun i m =>
    (X.mostly_contains P.contains pη (Finset.mem_Iic.1 m) n).and (X.mostly_bounded normV pM (Finset.mem_Iic.1 m) n)).and
    (Mostly.all (r := .univ) fun j _ => X.mostly_opposite (opp j) (pow_pos pη 2) n)).exists_pos (by
      simp only [Finset.sum_product, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.card_Iic, Finset.card_fin]
      grw [le]
      refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left ((add_lt_add_of_lt_of_le fit hM.le).trans_le (by linarith)) (g.x_pos.trans_le (Nat.le_ceil x)))
      push_cast; ring)
  have h : k < x := Nat.lt_ceil.1 (Finset.mem_range.1 (Finset.mem_product.1 m).1)
  have mβ := g.mass_mem (X.tube τ) h J.zero_le g.thin
  exact ⟨k, τ, h, big, _, X.open_core h τ, ⟨lt_of_lt_of_le (by positivity) mβ.1, mβ.2⟩, fun i l => X.meets P.global
    ((Flag.norm_nonneg _).trans (P.opposite 0)) (by linarith) (by linarith) narrow normV h l big (a i (Finset.mem_Iic.2 l)), fun j => b j (by simp)⟩

end FiniteCoverTheory.Converse.Tubes
