import Gln.GaussianModel.AllRanks.EntryTimes.Divisors
import Gln.GaussianModel.AllRanks.Ample.Cone

noncomputable section

namespace Grand.Entry

open Limit Real Finset

variable {n : ℕ} {c : Chain n} {N : Window} {α : Type} {C : ℕ} {h δ k X y τ : ℝ} {Φ F : N.Point n → ℝ}

theorem exists_greedy (s : Finset α) {F T : α → ℝ} (pos : ∀ a, 0 ≤ F a) (hT : ∀ a ∈ s, T a ≤ y) (hk : 0 ≤ k) :
    ∃ (ν : α → ℝ) (τ : ℝ), (∀ a, ν a ∈ Set.Icc 0 (F a)) ∧ ∑ a ∈ s, ν a ≤ k ∧ (τ = y ∨ ∃ a ∈ s, τ = T a) ∧
      ∑ a ∈ s, F a * max (τ - T a) 0 - k * τ = ∑ a ∈ s, ν a * (y - T a) - k * y := by
  classical
  induction s using Finset.induction_on_min_value T generalizing k with
  | empty => exact ⟨0, y, by simpa, by simpa, .inl rfl, rfl⟩
  | insert a s out min ih =>
    obtain l | l := le_total k (F a)
    · refine ⟨fun b => if b = a then k else 0, T a, fun b => by grind, by simp, by simp, ?_⟩
      rw [sum_insert out, sum_eq_zero fun b m => by simp [min b m]]
      simp [mul_sub]
    obtain ⟨ν, τ, mem, le, e, eq⟩ := ih (fun b m => hT b (mem_insert_of_mem m)) (sub_nonneg.2 l)
    have same (b) (m : b ∈ s) : Function.update ν a (F a) b = ν b := by grind
    refine ⟨Function.update ν a (F a), τ, fun b => by grind, ?_, by grind, ?_⟩ <;> simp +contextual only [sum_insert out, same, Function.update_self]
    · linarith
    · rw [max_eq_left (by grind)]
      linarith

open Classical in
structure IsComb [Fintype α] (Φ : N.Point n → ℝ) (δ k : ℝ) (x : α → N.Point n) (ν : α → ℝ) : Prop where
  nonneg (a) : 0 ≤ ν a
  sum_le : ∑ a, ν a ≤ k
  far (a) : ¬Within (2 * δ) (x a) 0
  near (u) : ∑ a with Within (2 * δ) u (x a), ν a ≤ Φ u

theorem Estimates.summable (E : Estimates c C h) (A : Atoms c N) (hX : 2 ≤ X) (NX : N.size ≤ X) (hτ : τ ∈ c.times N.mod) (m : Moderate X (c.ball N τ))
    (φ : Test (Fin n) ℝ) : Summable fun a => φ (N.point (A.addr a)) * A.age τ a := by
  refine ((summable_of_sum_le (fun a => div_nonneg (A.age_nonneg τ a) (by positivity)) (E.sum_age_le A hX NX hτ m)).mul_left (φ.seminorm C)).of_norm_bounded fun a => ?_
  have := A.age_nonneg τ a
  grw [← φ.le_seminorm C (N.point (A.addr a)), norm_mul, norm_of_nonneg this, Window.point, 𝔸.real_vec]
  exact le_of_eq (by field_simp)

theorem Estimates.comb_le [Fintype α] (E : Estimates c C h) (A : Atoms c N) {x : α → N.Point n} {ν} (H : IsComb Φ δ k x ν) (hδ : 0 < δ)
    (hτ : τ ∈ c.times N.mod) (sp : spread c τ ≤ δ) (m : A.Misses τ (2 * δ) 0) (sum : Summable fun a => Φ (A.addr a) * A.age τ a) (l : τ ≤ y) :
    ∑ i, ν i * (y - entry c N 1 δ (x i)) - k * y ≤ ∑' a, Φ (A.addr a) * A.age τ a - k * τ + k * (C * c.z) := by
  classical
  let f (i) (a : A) := if Within (2 * δ) (A.addr a) (x i) then A.age τ a else 0
  have pos (i a) : 0 ≤ f i a := ite_nonneg (A.age_nonneg τ a) le_rfl
  have S (i) : Summable (f i) := summable_of_hasFiniteSupport <| (A.finite_early hτ (‖(x i).1‖ + 2 * δ)).subset fun a z => by
    obtain ⟨near, z⟩ := ite_ne_right_iff.1 z
    exact ⟨fun _ => (A.of_age_ne z).2.1, by linarith [near.2, norm_le_insert' (A.addr a).1 (x i).1]⟩
  have one (i) : y - entry c N 1 δ (x i) ≤ (∑' a, f i a) + (y - τ + C * c.z) := by
    have le : τ - ∑' a, f i a ≤ τ := sub_le_self _ (tsum_nonneg (pos i))
    have := E.le_entry A one_ne_zero hδ (fun t l => c.isLowerSet_times _ (l.le.trans le) hτ) (m.mono le le_rfl) (fun a ne near => ?_) (H.far i)
    · rw [cap_eq hδ ((spread_mono c le).trans sp), fibreWeight_one] at this
      linarith
    · exact sub_le_comm.1 (le_trans (by simp [f, near, Atoms.age, ne]) ((S i).le_tsum a fun _ _ => pos ..))
  have all : ∑ i, ν i * ∑' a, f i a ≤ ∑' a, Φ (A.addr a) * A.age τ a := hasSum_le (fun a => le_trans (by simp [f, sum_filter, sum_mul])
    (mul_le_mul_of_nonneg_right (H.near _) (A.age_nonneg τ a))) (hasSum_sum fun i _ => (S i).hasSum.mul_left (ν i)) sum.hasSum
  grw [sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (one i) (H.nonneg i)]
  simp only [mul_add _ (tsum _), sum_add_distrib, ← sum_mul]
  linarith [mul_le_mul_of_nonneg_right H.sum_le (add_nonneg (sub_nonneg.2 l) (mul_nonneg C.cast_nonneg c.z_nonneg))]

def Atoms.AtomsSeparated (A : Atoms c N) (y w : ℝ) : Prop :=
  ∀ a a', (a ≠ 0 → A.time a ≤ y) → (a' ≠ 0 → A.time a' ≤ y) → Within w (A.addr a) (A.addr a') → a = a'

theorem Atoms.AtomsSeparated.far {A : Atoms c N} (L : A.AtomsSeparated y (4 * δ)) {a : A} (ne : a ≠ 0) (l : A.time a ≤ y) : ¬Within (2 * δ) (A.addr a) 0 :=
  fun near => ne (L a 0 (fun _ => l) (by simp) (by rw [map_zero]; exact ⟨near.1, by linarith [near.2, (norm_nonneg _).trans near.2]⟩))

theorem Atoms.AtomsSeparated.misses {A : Atoms c N} (L : A.AtomsSeparated y (4 * δ)) (l : τ ≤ y) : A.Misses τ (2 * δ) 0 :=
  fun _ ne near => l.trans (le_of_not_ge (L.far ne · near))

theorem Estimates.exists_comb (E : Estimates c C h) (A : Atoms c N) (hδ : 0 < δ) (δ1 : δ ≤ 1) (hy : y ∈ c.times N.mod) (sp : spread c y ≤ δ)
    (L : A.AtomsSeparated y (4 * δ)) (hk : 0 ≤ k) (pos : ∀ x, 0 ≤ F x) (supp : ∀ x, F x ≠ 0 → ‖x.1‖ ≤ X) (le : ∀ u x, Within (2 * δ) u x → F x ≤ Φ u) :
    ∃ (α : Type) (_ : Fintype α) (x : α → N.Point n) (ν : α → ℝ), IsComb Φ δ k x ν ∧ (∀ i, ‖(x i).1‖ ≤ X) ∧ ∃ τ ≤ y,
      ∑' a, F (A.addr a) * A.age τ a - k * τ ≤ ∑ i, ν i * (y - entry c N 1 δ (x i)) - k * y + k * (C * (c.z + δ * h)) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset A, ∀ a, a ∈ s ↔ a ≠ 0 ∧ A.time a ≤ y ∧ ‖(A.addr a).1‖ ≤ X :=
    ⟨(A.finite_early hy X).toFinset.erase 0, by simp +contextual⟩
  obtain ⟨ν, τ, mem, sum, e, eq⟩ := exists_greedy s (fun a => pos (A.addr a)) (fun a m => ((hs a).1 m).2.1) hk
  have l : τ ≤ y := by grind
  have H (a : s) := (hs a).1 a.2
  refine ⟨s, inferInstance, fun a => A.addr a, fun a => ν a, ⟨fun a => (mem a).1, by rwa [sum_coe_sort], fun a => L.far (H a).1 (H a).2.1, fun u => ?_⟩,
    fun a => (H a).2.2, τ, l, ?_⟩
  · rw [sum_filter]
    by_cases! ex : ∃ a : s, Within (2 * δ) u (A.addr a)
    swap
    · simpa only [ex, ite_false, sum_const_zero] using (pos u).trans (le u u (by simp [Within, hδ.le]))
    obtain ⟨a, near⟩ := ex
    rw [Fintype.sum_eq_single a fun b ne => ite_eq_right fun near' => ne (Subtype.ext (L _ _ (fun _ => (H b).2.1) (fun _ => (H a).2.1) ?_)), ite_eq_left near]
    · exact (mem a).2.trans (le _ _ near)
    · exact ⟨near'.1.symm.trans near.1, by linarith [near.2, near'.2, norm_sub_rev u.1 (A.addr b).1, norm_sub_le_norm_sub_add_norm_sub (A.addr b).1 u.1 (A.addr a).1]⟩
  rw [tsum_eq_sum (s := s) fun a out => by_contra fun z => out ?_, sum_congr rfl fun a m => by rw [Atoms.age, ite_eq_right ((hs a).1 m).1], eq,
    sum_coe_sort s fun a => ν a * (y - entry c N 1 δ (A.addr a)), sub_add_eq_add_sub, sub_le_sub_iff_right]
  swap
  · obtain ⟨ne, l', -⟩ := A.of_age_ne (right_ne_zero_of_mul z)
    exact (hs a).2 ⟨ne, l'.trans l, supp _ (left_ne_zero_of_mul z)⟩
  have := E.pos
  have := c.z_nonneg
  grw [← sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun a m => (mul_le_mul_of_nonneg_left ?_ (mem a).1).trans_eq (mul_add ..)
  obtain ⟨ne, l, -⟩ := (hs a).1 m
  have := E.entry_le A (d := 1) (fun _ => rfl) hδ (by simpa) (L.misses l) (.atom ne le_rfl) fun near => L.far ne l ⟨near.1, by linarith [near.2]⟩
  grw [cap_le, posLog_spread_le hδ le_rfl ((spread_mono c l).trans sp), log_div_self, Nat.cast_one] at this
  linarith

variable {P : Type} [Places n P]

open Ample.Inner in
theorem compact_sum_mul {I T : Type} {f : I → P → ℝ} {g : T → P → ℝ} (hf : Compact f) (hk : 0 < k)
    (H : ∀ t, ∃ (α : Type) (_ : Fintype α) (x : α → I) (ν : α → ℝ), (∀ a, 0 ≤ ν a) ∧ ∑ a, ν a ≤ k ∧ ∀ p, g t p = ∑ a, ν a * f (x a) p) : Compact g := by
  obtain ⟨K, hK, e⟩ := hf.smul (c := fun _ => k) fun _ => le_rfl
  choose v mem e using e
  refine ⟨closure (convexHull ℝ (insert 0 K)), (totallyBounded_convexHull.2 (hK.insert 0).totallyBounded).closure.isCompact_of_isClosed isClosed_closure, fun t => ?_⟩
  obtain ⟨α, _, x, ν, pos, le, eq⟩ := H t
  refine ⟨∑ a : Option α, a.elim (1 - (∑ a, ν a) / k) (ν · / k) • a.elim 0 fun a => v (x a), subset_closure ((convex_convexHull ..).sum_mem ?_ ?_ ?_), fun p => ?_⟩
  · simpa [Option.forall, div_le_one hk, le] using fun a => div_nonneg (pos a) hk.le
  · simp [sum_div]
  · exact fun a _ => subset_convexHull _ _ (by cases a <;> simp [mem])
  · simp only [Fintype.sum_option, Option.elim, smul_zero, zero_add, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sum_mul,
      mul_assoc, ← e, eq]
    exact sum_congr rfl fun _ _ => by field_simp

variable (N) in
open Ample.Inner in
theorem exists_sup_combs {y : P → ℝ} (hy : IsConvex fun p => -y p) (hk : 0 < k) (pos : ∀ x, 0 ≤ Φ x) (δ X : ℝ) : ∃ H : P → ℝ, IsConvex H ∧ ∀ p t, H p ≤ t ↔
    ∀ (α : Type) [Fintype α] (x : α → N.Point n) (ν), IsComb Φ δ k x ν → (∀ i, ‖(x i).1‖ ≤ X) → ∑ i, ν i * (y p - entry (chain p) N 1 δ (x i)) - k * y p ≤ t := by
  let K : Set (N.Point n) := Metric.closedBall 0 X ×ˢ .univ
  have : CompactSpace K := isCompact_iff_compactSpace.1 ((isCompact_closedBall ..).prod isCompact_univ)
  let T := {g : P → ℝ // ∃ (α : Type) (_ : Fintype α) (x : α → N.Point n) (ν : α → ℝ), IsComb Φ δ k x ν ∧ (∀ i, ‖(x i).1‖ ≤ X) ∧
    g = fun p => ∑ i, ν i * (y p - entry (chain p) N 1 δ (x i))}
  have c₁ : Compact fun (x : K) (p : P) => -entry (chain p) N 1 δ x := .of_continuous (fun _ => isConvex_neg_entry one_ne_zero ..) fun x η hη =>
    ((eventually_nhds_subtype_iff K x _).2 (sizeContinuousOn_entry (P := P) one_ne_zero δ K x x.2 η hη)).mono fun _ h p => by
      rw [neg_sub_neg, abs_sub_comm]; exact h p
  have c₂ : Compact fun g : T => g.1 := compact_sum_mul (((Compact.const hy.exists_size).smul (c := fun _ => -1) fun _ => le_rfl).add c₁) hk
    fun ⟨g, α, _, x, ν, H, le, e⟩ => ⟨α, _, fun a => ⟨x a, by simp [K, le]⟩, ν, H.1, H.2, by simp [e, sub_eq_add_neg]⟩
  have c₃ := c₂.add (.const (hy.const_mul hk.le).exists_size)
  have : Nonempty T := ⟨⟨_, Empty, inferInstance, 0, 0, ⟨by simp, by simp [hk.le], by simp, by simp [pos]⟩, by simp, rfl⟩⟩
  have bdd (p) : BddAbove (Set.range fun g : T => g.1 p + k * -y p) := by
    obtain ⟨s, H⟩ := c₃.exists_finset one_pos
    obtain ⟨M, hM⟩ := (s.finite_toSet.image fun g => g.1 p + k * -y p + 1 * majorant p).bddAbove
    exact ⟨M, Set.forall_mem_range.2 fun g => (H g).elim fun g' h => (h.2 p).trans (hM ⟨g', h.1, rfl⟩)⟩
  refine ⟨fun p => ⨆ g : T, g.1 p + k * -y p, .of_nets ?_ (fun p => isLUB_ciSup (bdd p)) fun ε hε =>
    (c₃.exists_finset hε).imp fun s H g p => (H g).imp fun _ h => ⟨h.1, h.2 p⟩, fun p t => (ciSup_le_iff (bdd p)).trans ⟨fun h α _ x ν H le => ?_, ?_⟩⟩
  · rintro ⟨_, α, _, x, ν, H, -, rfl⟩
    refine ((IsConvex.sum (s := univ) fun a _ => (isConvex_neg_entry one_ne_zero δ (x a)).const_mul (H.1 a)).add (hy.const_mul (sub_nonneg.2 H.2))).congr fun p => ?_
    simp only [mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib, ← sum_mul]
    ring
  · simpa [sub_eq_add_neg] using h ⟨_, α, _, x, ν, H, le, rfl⟩
  · rintro h ⟨_, α, _, x, ν, H, le, rfl⟩
    simpa [sub_eq_add_neg] using h α x ν H le

end Grand.Entry
