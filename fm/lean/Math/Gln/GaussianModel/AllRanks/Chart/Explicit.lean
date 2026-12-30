import Gln.GaussianModel.AllRanks.Chart.Cuts
import Gln.GaussianModel.AllRanks.Limit.PlaceSymmetries

noncomputable section

namespace Grand.Tube

open Set Limit Ample Filter Topology
open scoped SchwartzMap

variable {n d : ℕ} [HasField n] {P ι κ : Type} [Setting n P] {R : ι → ℝ}

variable (R) in
inductive IsExceptional : (ι → P → ℝ) → Prop
  | total {N : ι → Window} {W : ∀ i, AtomicBall n (N i) → ℝ} : Exceptional R N W → IsExceptional fun i p => (chain p).total (N i) (W i)
  | half {N : ι → Window} {W : ∀ i, AtomicBall n (N i) → ℝ} {φ : ι → Test (Fin n) ℝ} : Exceptional R N W → (∀ i, (N i).Fits (φ i)) →
    (∀ l, Bounded R fun i => (φ i).seminorm l) → IsExceptional fun i p => half (W i) (φ i) (chain p)
  | hodge {N : ι → Window} {W : ∀ i, AtomicBall n (N i) → ℝ} {φ : ι → 𝓢(Euc (Fin n), ℝ)} : Exceptional R N W →
    (∀ l, Bounded R fun i => Schwartz.size l (φ i)) → IsExceptional fun i p => hodge (W i) (φ i) (chain p)

variable (R) in
inductive IsExact : (ι → P → ℝ) → Prop
  | fibre : IsExact fun _ => z
  | half {M : ι → ℕ} [∀ i, NeZero (M i)] {k : ι → ℤ} {φ : ι → Test (Fin n) ℝ} : (Bounded R fun i => (M i : ℝ)) →
    (Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) → (∀ i, (φ i).level ∣ M i) → (∀ l, Bounded R fun i => (φ i).seminorm l) →
    IsExact fun i p => half (exactCut (.sym (M i)) (k i) 0) (φ i) (chain p)
  | hodge {M : ι → ℕ} [∀ i, NeZero (M i)] {k : ι → ℤ} {φ : ι → 𝓢(Euc (Fin n), ℝ)} : (Bounded R fun i => (M i : ℝ)) →
    (Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) → (∀ l, Bounded R fun i => Schwartz.size l (φ i)) →
    IsExact fun i p => hodge (exactCut (.sym (M i)) (k i) 0) (φ i) (chain p)

variable (d) in
inductive IsPoly : ∀ {ι : Type}, (ι → ℝ) → (ι → Class P) → Prop
  | term {ι : Type} {R : ι → ℝ} {e : ι → P → ℝ} {u v : Fin d → ι → P → ℝ} : IsExceptional R e → (∀ a, BoundedTame R (u a)) → (∀ a, IsExact R (v a)) →
    (∀ a i p, e i p ≠ 0 → u a i p = v a i p) → IsPoly R fun i => cls (e i) * ∏ a, cls (u a i)
  | add {ι : Type} {R : ι → ℝ} {X Y : ι → Class P} : IsPoly R X → IsPoly R Y → IsPoly R fun i => X i + Y i
  | smul {ι : Type} {R : ι → ℝ} {X : ι → Class P} {c : ι → ℂ} : IsPoly R X → Bounded R c → IsPoly R fun i => c i • X i
  | sum {ι : Type} {R : ι → ℝ} {A : ι → Type} [∀ i, Fintype (A i)] {X : (Σ i, A i) → Class P} : IsPoly (fun a => R a.1) X →
    (Bounded R fun i => (Fintype.card (A i) : ℝ)) → IsPoly R fun i => ∑ a, X ⟨i, a⟩

variable (d) in
def Explicit (ξ : Class P) : Prop := ∃ X : ℕ → Class P, IsPoly d (fun m : ℕ => (m : ℝ)) X ∧ Negligible (fun m : ℕ => (m : ℝ)) fun m => ξ - X m

namespace IsExceptional

variable {e : ι → P → ℝ}

theorem reindex (h : IsExceptional R e) (f : κ → ι) {S : κ → ℝ} (l : Bounded S fun k => R (f k)) : IsExceptional S fun k => e (f k) := by
  cases h with
  | total h => exact .total (h.reindex f l)
  | half h a b => exact .half (h.reindex f l) (fun _ => a _) fun j => ((b j).comp f).trans l
  | hodge h b => exact .hodge (h.reindex f l) fun j => ((b j).comp f).trans l

theorem tame (h : IsExceptional R e) : BoundedTame R e := by
  cases h with
  | total h => exact h.basic.bounded_total P
  | half h a b => exact h.basic.bounded_half P a b
  | hodge h b => exact h.basic.bounded_hodge P b

theorem _root_.Grand.Tube.Exceptional.exists_omega {N : ι → Window} {W : ∀ i, AtomicBall n (N i) → ℝ} (h : Exceptional R N W) (N₀ : Window) :
    ∃ C : ℕ, ∀ i (c : Chain n) (F : AtomicBall n (N i) → ℝ), (∀ B, W i B = 0 → F B = 0) → c.total (N i) F ≠ 0 → c ∈ Omega N₀ (big (R i) ^ C) := by
  obtain ⟨r, a, b⟩ := h.height
  obtain ⟨C, hC⟩ := exists_omega_subset n
  obtain ⟨D, hD⟩ := ((a.max h.size).max ((Bounded.const (2 : ℝ)).max (.const (N₀.size : ℝ)))).exists_le
  refine ⟨D * C, fun i c F k z => ?_⟩
  simp only [max_le_iff] at hD
  refine pow_mul (big (R i)) D C ▸ hC (N i) N₀ _ (hD i).2.1 (hD i).1.2 (hD i).2.2 (Omega_mono (hD i).1.1 ?_)
  rw [total_eq (k 0 (by_contra fun z => c.dim_ne_zero (by simpa using (b i 0 z).rank_eq.symm)))] at z
  exact (MeasureTheory.exists_ne_zero_of_setIntegral_ne_zero z).imp fun t w => ⟨w.1, b i _ (mt (k _) w.2)⟩

theorem exists_omega (h : IsExceptional R e) (N₀ : Window) : ∃ C : ℕ, ∀ i p, e i p ≠ 0 → chain p ∈ Omega N₀ (big (R i) ^ C) := by
  rcases h with h | h | h <;> exact (h.exists_omega N₀).imp fun C k i p => k i _ _ fun B z => by simp [z]

end IsExceptional

theorem IsExact.reindex {v : ι → P → ℝ} (h : IsExact R v) (f : κ → ι) {S : κ → ℝ} (l : Bounded S fun k => R (f k)) : IsExact S fun k => v (f k) := by
  cases h with
  | fibre => exact .fibre
  | half a b c d => exact .half ((a.comp f).trans l) ((b.comp f).trans l) (fun _ => c _) fun j => ((d j).comp f).trans l
  | hodge a b d => exact .hodge ((a.comp f).trans l) ((b.comp f).trans l) fun j => ((d j).comp f).trans l

namespace IsPoly

variable {X Y : ι → Class P}

theorem congr (h : IsPoly d R X) (e : ∀ i, X i = Y i) : IsPoly d R Y := funext e ▸ h

theorem reindex (h : IsPoly d R X) (f : κ → ι) {S : κ → ℝ} (l : Bounded S fun k => R (f k)) : IsPoly d S fun k => X (f k) := by
  induction h generalizing κ with
  | term a b c e => exact .term (a.reindex f l) (fun j => ((b j).comp f).trans l) (fun j => (c j).reindex f l) fun j _ => e j _
  | add _ _ a b => exact (a f l).add (b f l)
  | smul _ b a => exact (a f l).smul ((b.comp f).trans l)
  | @sum ι R A _ X _ b a => exact .sum (A := fun k => A (f k)) (a (fun p : Σ k, A (f k) => ⟨_, p.2⟩) (l.comp Sigma.fst)) ((b.comp f).trans l)

theorem sub (h : IsPoly d R X) (h' : IsPoly d R Y) : IsPoly d R fun i => X i - Y i :=
  (h.add (h'.smul (.const (-1)))).congr fun _ => by simp [sub_eq_add_neg]

theorem sum_finset {A : ι → Type} {s : ∀ i, Finset (A i)} {X : ∀ i, A i → Class P} (b : Bounded R fun i => ((s i).card : ℝ))
    (h : IsPoly d (fun a : Σ i, s i => R a.1) fun a => X a.1 a.2) : IsPoly d R fun i => ∑ a ∈ s i, X i a :=
  (h.sum (by simpa using b)).congr fun i => Finset.sum_coe_sort _ (X i)

theorem zero : IsPoly d R fun _ => (0 : Class P) :=
  ((term (u := fun _ _ => z) (.total (exceptional_cover (N := fun _ => .int 1) (.const _) (.const 0))) (fun _ => tame_z.bounded) (fun _ => .fibre)
    fun _ _ _ _ => rfl).smul (.const 0)).congr fun _ => zero_smul ..

theorem sum_fixed {s : Finset κ} {X : κ → ι → Class P} (h : ∀ k, IsPoly d R (X k)) : IsPoly d R fun i => ∑ k ∈ s, X k i := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons k s _ ih => simpa using (h k).add ih

theorem bounded (h : IsPoly d R X) : Bounded R X := by
  induction h with
  | term a b => exact a.tame.cls.mul (.prod fun j _ => (b j).cls)
  | add _ _ a b => exact a.add b
  | smul _ b a => exact b.smul a
  | @sum ι R A _ X _ b a => exact .sum_many (f := fun i a => X ⟨i, a⟩) b a

theorem star (h : IsPoly d R X) : IsPoly d R fun i => star (X i) := by
  induction h with
  | term a b c e => simpa using term a b c e
  | add _ _ a b => simpa using a.add b
  | @smul _ _ _ c _ b a => simpa using a.smul (c := fun i => Star.star (c i)) (b.mono (by simp))
  | sum _ b a => simpa using a.sum b

theorem negligible_mul {𝕜 : Type} [RCLike 𝕜] (h : IsPoly d R X) (N₀ : Window) : ∃ C : ℕ, ∀ (κ : Type) (S : κ → ℝ) (f : κ → ι) (u : κ → P → 𝕜),
    (Bounded S fun k => R (f k)) → BoundedTame S u → NegligibleOn S (fun k => chain ⁻¹' Omega N₀ (big (R (f k)) ^ C)) u →
    Negligible S fun k => cls (u k) * X (f k) := by
  induction h with
  | @term _ _ e _ _ a b =>
    refine (a.exists_omega N₀).imp fun C h κ S f u l t k => ?_
    have m := ((a.reindex f l).tame.map (RCLike.ofRealCLM (K := 𝕜)).toLinearMap)
    refine ((negligible_cls_mul_cls m t (.of_eq_zero fun i p z => by simpa using mt (h _ p) z) k).mul_bounded
      (.prod (s := .univ) fun j _ => ((b j).cls.comp f).trans l)).congr fun i => ?_
    rw [(m.tame i).cls_parts]; simp; ring
  | add _ _ a b =>
    obtain ⟨C, a⟩ := a
    obtain ⟨D, b⟩ := b
    exact ⟨C + D, fun κ S f u l t k => ((a κ S f u l t (k.mono fun _ _ m => Omega_mono (big_pow_le _ (by omega)) m)).add
      (b κ S f u l t (k.mono fun _ _ m => Omega_mono (big_pow_le _ (by omega)) m))).congr fun _ => (mul_add ..).symm⟩
  | smul _ b a => exact a.imp fun C a κ S f u l t k => (((b.comp f).trans l).smul_negligible (a κ S f u l t k)).congr fun _ => by simp
  | @sum ι R A _ X _ b a =>
    refine a.imp fun C a κ S f u l t k => ?_
    simp only [Finset.mul_sum]
    exact .sum_many ((b.comp f).trans l) (a (Σ k, A (f k)) _ (fun p => ⟨_, p.2⟩) _ (l.comp Sigma.fst) (t.comp Sigma.fst) (k.comp Sigma.fst))

theorem exists_mul_eq_zero (h : IsPoly d R X) (N₀ : Window) :
    ∃ C : ℕ, ∀ i (u : P → ℂ), (∀ p, chain p ∈ Omega N₀ (big (R i) ^ C) → u p = 0) → cls u * X i = 0 := by
  induction h with
  | @term _ _ e _ _ a =>
    refine (a.exists_omega N₀).imp fun C h i u k => ?_
    rw [← mul_assoc, ← cls_ofReal (e i), cls_mul_cls_eq_zero fun p => or_iff_not_imp_right.2 fun z => k p (h i p (by simpa using z)), zero_mul]
  | add _ _ a b =>
    obtain ⟨C, a⟩ := a
    obtain ⟨D, b⟩ := b
    refine ⟨C + D, fun i u k => ?_⟩
    rw [mul_add, a i u fun p m => k p (Omega_mono (big_pow_le _ (by omega)) m), b i u fun p m => k p (Omega_mono (big_pow_le _ (by omega)) m), add_zero]
  | smul _ _ a => exact a.imp fun C a i u k => by simp [a i u k]
  | sum _ _ a => exact a.imp fun C a i u k => by simp [Finset.mul_sum, fun j => a ⟨i, j⟩ u k]

end IsPoly

namespace Explicit

variable {ξ η : Class P}

theorem _root_.Grand.Tube.IsPoly.explicit {X : ι → Class P} (h : IsPoly d R X) (i) : Explicit d (X i) := ⟨_, h.reindex (fun _ => i) (.const _), by simpa using .zero⟩

theorem zero : Explicit d (0 : Class P) := (IsPoly.zero (R := id)).explicit 0

theorem add : Explicit d ξ → Explicit d η → Explicit d (ξ + η) := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, a.add a', (b.add b').congr fun _ => by abel⟩

theorem smul (h : Explicit d ξ) (c : ℂ) : Explicit d (c • ξ) :=
  let ⟨_, a, b⟩ := h; ⟨_, a.smul (.const c), ((Bounded.const c).smul_negligible b).congr fun _ => smul_sub ..⟩

theorem neg (h : Explicit d ξ) : Explicit d (-ξ) := by simpa using h.smul (-1)

theorem star : Explicit d ξ → Explicit d (star ξ) := fun ⟨_, a, b⟩ => ⟨_, a.star, b.mono fun _ => by rw [← star_sub, norm_star]⟩

theorem of_approx {X : ι → Class P} (h : IsPoly d R X) (hR : Counted R) (C : ℕ)
    (k : ∀ K : ℕ, ∀ᶠ m : ℕ in atTop, ∃ (s : Finset ι) (c : ι → ℂ), (∀ i ∈ s, |R i| ≤ (m : ℝ) ^ C ∧ ‖c i‖ ≤ (m : ℝ) ^ C) ∧
      (m : ℝ) ^ K * ‖ξ - ∑ i ∈ s, c i • X i‖ ≤ 1) : Explicit d ξ := by
  obtain ⟨ε, a, -, b⟩ := exists_negligible (R := fun m : ℕ => (m : ℝ)) (Q := fun m ε => ∃ (s : Finset ι) (c : ι → ℂ),
      (∀ i ∈ s, |R i| ≤ (m : ℝ) ^ C ∧ ‖c i‖ ≤ (m : ℝ) ^ C) ∧ ‖ξ - ∑ i ∈ s, c i • X i‖ ≤ ε) (fun _ _ _ l ⟨s, c, a, b⟩ => ⟨s, c, a, b.trans l⟩) fun K => by
    obtain ⟨T, k⟩ := eventually_atTop.1 ((k K).and (eventually_ge_atTop 2))
    refine ⟨max 1 (‖ξ‖ * big T ^ K), fun m => ?_⟩
    simp only [le_div_iff₀ (pow_pos (big_pos m) K)]
    rcases le_total T m with l | l
    · obtain ⟨⟨s, c, a, b⟩, o⟩ := k m l
      exact ⟨s, c, a, le_max_of_le_left (by rwa [big_eq (by exact_mod_cast o), mul_comm])⟩
    · have := big_pos m
      exact ⟨∅, 0, by simp, le_max_of_le_right (by rw [Finset.sum_empty, sub_zero]; gcongr; exact max_le_max le_rfl (by simpa))⟩
  choose s c u v using b
  have t := (Bounded.self (R := fun p : Σ m, s m => (p.1 : ℝ))).pow C
  have w := t.of_abs_le fun p => (u _ _ p.2.2).1
  exact ⟨_, .sum_finset (X := fun m i => c m i • X i) (hR.bounded_card w) ((h.reindex _ w).smul (t.of_le fun p => (u _ _ p.2.2).2)), a.of_le v⟩

theorem of_hasSum {X : ι → Class P} (h : IsPoly d R X) (hR : Counted R) (C : ℕ)
    (k : ∀ K : ℕ, ∃ (M : ℝ) (c : ι → ℂ), HasSum (fun i => c i • X i) ξ ∧ ∀ i, ‖c i‖ ≤ M * big (R i) ^ C ∧ big (R i) ^ K * ‖c i • X i‖ ≤ M) :
    Explicit d ξ := by
  obtain ⟨D, hD⟩ := id hR
  refine of_approx h hR (C + 1) fun K => ?_
  obtain ⟨M, c, a, b⟩ := k (K + 1 + D)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 1 (max M (M * ∑' i, (big (R i) ^ D)⁻¹)))] with m l
  simp only [max_le_iff] at l
  have p : (0 : ℝ) < m := by linarith [l.1]
  obtain ⟨s, hs⟩ := (hR.finite m).exists_finset
  refine ⟨s, c, fun i e => ?_, ?_⟩
  · have e : big (R i) ≤ m := (hs i).1 e
    have := big_pos (R i)
    exact ⟨((abs_le_big _).trans e).trans (le_self_pow₀ l.1 (by simp)), (b i).1.trans (by rw [pow_succ']; gcongr; exact l.2.1)⟩
  classical
  have : ‖ξ - ∑ i ∈ s, c i • X i‖ ≤ M / m ^ (K + 1) * ∑' i, (big (R i) ^ D)⁻¹ := by
    refine (a.sub (hasSum_subtype_iff_indicator.1 (s.hasSum fun i => c i • X i))).norm_le_of_bounded (hD.hasSum.mul_left _) fun i => ?_
    have := big_pos (R i)
    rw [le_mul_inv_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    refine le_trans ?_ (b i).2
    by_cases e : i ∈ s
    · rw [indicator_of_mem (Finset.mem_coe.2 e), sub_self, norm_zero, zero_mul, zero_mul]; positivity
    · rw [indicator_of_notMem (mt Finset.mem_coe.1 e), sub_zero, mul_comm, mul_comm ‖_‖, ← mul_assoc, pow_add _ _ D]; gcongr; exact le_of_not_ge (mt (hs i).2 e)
  rw [div_mul_eq_mul_div] at this
  exact (mul_le_mul_of_nonneg_left (this.trans (div_le_div_of_nonneg_right l.2.2 (by positivity))) (by positivity)).trans_eq (by field_simp; ring)

theorem exists_slow (h : Explicit d ξ) (R : ι → ℝ) : ∃ (S : ι → ℝ) (X : ι → Class P), IsPoly d S X ∧
    (∀ l : ℕ, ∃ M, ∀ i, big (S i) ^ l ≤ M * big (R i)) ∧ Negligible R fun i => ξ - X i := by
  obtain ⟨X, a, b⟩ := h
  have k (l : ℕ) : ∃ T ≥ (2 : ℝ), ∀ m : ℕ, T ≤ m → (m : ℝ) ^ (l * l) * ‖ξ - X m‖ ≤ 1 := by
    obtain ⟨T, k⟩ := ((Bounded.self.pow (l * l)).mul_negligible b.norm).exists_scale one_pos
    exact ⟨big T, two_le_big T, fun m e => le_of_abs_le (k m (((le_big T).trans e).trans (le_big _)))⟩
  choose T two k using k
  have f (i) : ∃ l : ℕ, ∀ j, T j ^ j ≤ big (R i) → j ≤ l ∧ T l ^ l ≤ big (R i) := by
    have u : BddAbove {j | T j ^ j ≤ big (R i)} := ⟨⌊big (R i)⌋₊, fun j e => Nat.le_floor
      (le_trans (by exact_mod_cast j.lt_two_pow_self.le) ((pow_le_pow_left₀ zero_le_two (two j) j).trans e))⟩
    exact ⟨_, fun j e => ⟨le_csSup u e, Nat.sSup_mem ⟨j, e⟩ u⟩⟩
  choose L f using f
  let r (i) := big (R i) ^ (L i : ℝ)⁻¹
  have one (i) : 1 ≤ r i := Real.one_le_rpow (one_le_big _) (by positivity)
  have root {i} (z : L i ≠ 0) : r i ^ L i = big (R i) := Real.rpow_inv_natCast_pow (big_pos _).le z
  refine ⟨_, _, a.reindex (fun i => ⌈r i⌉₊) .self, fun l => ⟨2 ^ l * (T (l + 1) ^ (l + 1)) ^ l, fun i => ?_⟩, fun K => ?_⟩
  · have o := one i
    have t : 1 ≤ T (l + 1) := one_le_two.trans (two _)
    have u : big ⌈r i⌉₊ ≤ 2 * r i := max_le (by linarith) (by rw [Nat.abs_cast]; linarith [Nat.ceil_lt_add_one (zero_le_one.trans o)])
    refine (pow_le_pow_left₀ (big_pos _).le u l).trans ?_
    rw [mul_pow, mul_assoc]; gcongr 2 ^ l * ?_
    rcases le_total (T (l + 1) ^ (l + 1)) (big (R i)) with e | e
    · have := (f i _ e).1
      exact ((pow_le_pow_right₀ o (by omega)).trans (root (by omega)).le).trans (le_mul_of_one_le_left (big_pos _).le (one_le_pow₀ (one_le_pow₀ t)))
    · exact (pow_le_pow_left₀ (by linarith) ((Real.rpow_le_self_of_one_le (one_le_big _) (Nat.cast_inv_le_one _)).trans e) l).trans
        (le_mul_of_one_le_right (by positivity) (one_le_big _))
  obtain ⟨M, hM⟩ := b.exists_le
  refine ⟨max 1 ((T (K + 1) ^ (K + 1)) ^ K * M), fun i => ?_⟩
  have p := big_pos (R i)
  rcases le_total (T (K + 1) ^ (K + 1)) (big (R i)) with e | e
  · obtain ⟨u, v⟩ := f i _ e
    have o := one i
    rw [← root (by omega)] at v ⊢
    refine le_max_of_le_left (le_trans ?_ (k (L i) _ ((le_of_pow_le_pow_left₀ (by omega) (by linarith) v).trans (Nat.le_ceil _))))
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ o (Nat.mul_le_mul_left _ (by omega))).trans (pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) _)) (norm_nonneg _)
  · exact le_max_of_le_right (mul_le_mul (by gcongr) (hM _) (norm_nonneg _) (pow_nonneg (p.le.trans e) _))

theorem negligible_mul (h : Explicit d ξ) (N₀ : Window) {𝕜 : Type} [RCLike 𝕜] {u : ι → P → 𝕜} (t : BoundedTame R u)
    (k : NegligibleOn R (fun i => chain ⁻¹' Omega N₀ (big (R i))) u) : Negligible R fun i => cls (u i) * ξ := by
  obtain ⟨S, X, a, b, c⟩ := h.exists_slow R
  obtain ⟨C, hC⟩ := a.negligible_mul (𝕜 := 𝕜) N₀
  obtain ⟨M, hM⟩ := b (C + C)
  have s : Bounded R S := (b 1).elim fun M b => .of_le_mul_big M 1 fun i => (abs_le_big _).trans (by simpa using b i)
  suffices Negligible R fun i => cls (u i) * X i from ((t.cls.mul_negligible c).add this).congr fun _ => by ring
  refine .by_cases (fun i => M ≤ big (R i)) (hC _ _ Subtype.val _ (s.comp _) (t.comp _) ((k.comp Subtype.val).mono fun i => preimage_mono (Omega_mono ?_))) ?_
  · exact nonneg_le_nonneg_of_sq_le_sq (big_pos _).le ((pow_add ..).ge.trans ((hM i).trans (mul_le_mul_of_nonneg_right i.2 (big_pos _).le)))
  · exact ((t.cls.mul (a.bounded.trans s)).comp _).negligible_of_large fun K => ⟨0, M, fun i l => (i.2 l).elim⟩

end Explicit

end Grand.Tube
