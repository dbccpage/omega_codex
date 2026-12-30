import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.PositiveSemidefiniteForms
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace P
theorem ee {i j k l : Fin n} : e1 i + e1 j = e1 k + e1 l ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  refine ⟨fun h => ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [add_comm]⟩
  have := congrFun h i; have := congrFun h j; have := congrFun h k
  simp only [e1, Pi.add_apply, Pi.single_apply] at *; split_ifs at * <;> omega
theorem e_inj {i j : Fin n} : e1 i = e1 j ↔ i = j := ⟨fun h => by simpa [e1, Pi.single_apply] using congrFun h i, congrArg _⟩
variable {B : Br} {r t : B.A} {u v : B.E}
def HasConstantSign (r : B.A) : Prop := 0 ≤ B.b.repr r ∨ 0 ≤ B.b.repr (-r)
theorem HasConstantSign.neg (h : HasConstantSign r) : HasConstantSign (-r) := h.symm.imp_right fun h => (neg_neg r).symm ▸ h
theorem nn (r t : B.A) : B.ip (-r) (-t) = B.ip r t := by rw [B.basedInner_neg_left, B.ipc, B.basedInner_neg_left, neg_neg, B.ipc]
theorem hasConstantSign_mul (p : 0 ≤ B.b.repr r) (h : ∃ u, t = B.b u ∨ t = -B.b u) : HasConstantSign (r * t) := by
  obtain ⟨u, rfl | rfl⟩ := h
  exacts [.inl (B.pos_mul p (B.pos_b u)), .inr (by rw [mul_neg, neg_neg]; exact B.pos_mul p (B.pos_b u))]
theorem sg_sub_sum_signed_basis {I : Type} {s : Finset I} {f : I → B.A} (h : HasConstantSign r) (k : ∀ i ∈ s, (∃ u, f i = B.b u ∨ f i = -B.b u) ∧ B.ip (r - ∑ i ∈ s, f i) (f i) = 0) : HasConstantSign (r - ∑ i ∈ s, f i) := by
  have : ∀ u, B.b.repr (r - ∑ i ∈ s, f i) u = 0 ∨ B.b.repr (r - ∑ i ∈ s, f i) u = B.b.repr r u := fun u => or_iff_not_imp_left.2 fun z => by
    rw [map_sub, map_sum, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero fun i m => ?_, sub_zero]
    obtain ⟨⟨v, e⟩, c⟩ := k i m
    have : v ≠ u := by
      rintro rfl
      rcases e with e | e <;> rw [e] at c
      exacts [z (B.ipb _ _ ▸ c), z (by rwa [B.ipc, B.basedInner_neg_left, neg_eq_zero, B.ipc, B.ipb] at c)]
    rcases e with e | e <;> simp [e, this]
  refine h.imp (fun h u => ?_) fun h u => ?_ <;> have := h u <;> have := this <;> simp only [map_neg, Finsupp.neg_apply, Finsupp.zero_apply] at * <;> rcases ‹∀ u, _ ∨ _› u with e | e <;> omega
variable (p : 0 ≤ B.b.repr r) (q : 0 ≤ B.b.repr t)
include p q
theorem sum_repr_mul_le_inner (s : Finset B.E) : ∑ u ∈ s, B.b.repr r u * B.b.repr t u ≤ B.ip r t :=
  (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun u _ _ => mul_nonneg (p u) (q u)).trans_eq
    ((Finset.sum_subset Finset.subset_union_right fun u _ m => by rw [Finsupp.notMem_support_iff.1 m, mul_zero]).symm.trans (B.innerProductStructure r t).symm)
theorem card_le {s : Finset B.E} (h : ∀ u ∈ s, 1 ≤ B.b.repr r u ∧ 1 ≤ B.b.repr t u) : s.card ≤ B.ip r t :=
  le_trans (by simpa using Finset.card_nsmul_le_sum s _ 1 fun u m => one_le_mul_of_one_le_of_one_le (h u m).1 (h u m).2) (sum_repr_mul_le_inner p q s)
theorem one (h : B.ip r t = 1) : ∃ u, 1 ≤ B.b.repr r u ∧ 1 ≤ B.b.repr t u := by
  obtain ⟨u, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((B.innerProductStructure r t).symm.trans h).trans_ne one_ne_zero)
  exact ⟨u, (p u).lt_of_ne' (left_ne_zero_of_mul e), (q u).lt_of_ne' (right_ne_zero_of_mul e)⟩
theorem le1 (h : 1 ≤ B.b.repr t u) : B.b.repr r u ≤ B.ip r t := (le_mul_of_one_le_right (p u) h).trans (by simpa using sum_repr_mul_le_inner p q {u})
omit p in
theorem HasConstantSign.pos (h : HasConstantSign r) (e : B.ip r t = 1) : 0 ≤ B.b.repr r := h.resolve_right fun p => by simpa [B.basedInner_neg_left, e] using sum_repr_mul_le_inner p q ∅
omit p q
structure PairingsAroundMissingPoint {I : Type} (K : Finset I) (a : I) (S Y : I → B.A) (w : B.A) : Prop where
  sg : ∀ i ∈ K, HasConstantSign (S i) ∧ HasConstantSign (Y i) ∧ B.ip (S a) (Y i) = 1 ∧ B.ip (S i) (Y a) = 1 ∧ B.ip (Y i) w = 1 ∧ (i ≠ a → B.ip (S a) (S i) = 1) ∧
    ∀ j ∈ K, (i ≠ j → B.ip (Y i) (Y j) = 1) ∧ (i ≠ a → j ≠ a → B.ip (S i) (Y j) = 0)
  nm : B.ip (S a) (S a) = K.card
  zw : B.ip (S a) w = 0
variable {I : Type} {K : Finset I} {a : I} {S Y : I → B.A}
theorem star0 (m : a ∈ K) (h : PairingsAroundMissingPoint K a S Y (B.b v)) : ∃ u, (∀ i ∈ K, B.ip (S i) (B.b u) = 1) ∧ ∀ r, HasConstantSign r → B.ip r (Y a) = 0 → B.ip r (B.b u) = 0 := by
  have y := fun i k => (h.sg i k).2.1.pos (B.pos_b v) (h.sg i k).2.2.2.2.1
  have s := fun i k => (h.sg i k).1.pos (y a m) (h.sg i k).2.2.2.1
  have := Nonempty.intro v
  choose! u c d using fun i k => one (s a m) (y i k) (h.sg i k).2.2.1
  have yv := fun i k => ((B.ipb _ v).symm.trans (h.sg i k).2.2.2.2.1).ge
  have inj : Set.InjOn u K := fun i k j l e => by_contra fun z => by
    have := card_le (y i k) (y j l) (s := {u i, v}) (by simp [d i k, yv i k, yv j l, e ▸ d j l])
    rw [Finset.card_pair fun e => by have := c i k; rw [e, ← B.ipb, h.zw] at this; omega, ((h.sg i k).2.2.2.2.2.2 j l).1 z] at this; omega
  refine ⟨u a, fun i k => (B.ipb _ _).trans (((le1 (s i k) (y a m) (d a m)).trans_eq (h.sg i k).2.2.2.1).antisymm ?_), fun r g z => ?_⟩
  · by_cases e : i = a
    · exact e ▸ c a m
    obtain ⟨x, f, g⟩ := one (s a m) (s i k) ((h.sg i k).2.2.2.2.2.1 e)
    obtain ⟨j, l, rfl⟩ : ∃ j ∈ K, u j = x := Finset.mem_image.1 (by_contra fun z => by
      have := card_le (s a m) (s a m) (s := insert x (K.image u)) (by simpa [f] using c)
      rw [Finset.card_insert_of_notMem z, Finset.card_image_of_injOn inj, h.nm] at this; omega)
    by_cases o : j = a
    · exact o ▸ g
    · have := (g.trans (le1 (s i k) (y j l) (d j l))).trans_eq (((h.sg i k).2.2.2.2.2.2 j l).2 e o); omega
  · rcases g with g | g <;> have := le1 g (y a m) (d a m) <;> have := g (u a) <;> simp only [B.ipb, B.basedInner_neg_left, map_neg, Finsupp.neg_apply, Finsupp.zero_apply] at * <;> omega
theorem star (m : a ∈ K) (h : PairingsAroundMissingPoint K a S Y t) (k : ∃ v, t = B.b v ∨ t = -B.b v) :
    ∃ U, (∃ u, U = B.b u ∨ U = -B.b u) ∧ (∀ i ∈ K, B.ip (S i) U = 1) ∧ ∀ r, HasConstantSign r → B.ip r (Y a) = 0 → B.ip r U = 0 := by
  obtain ⟨v, rfl | rfl⟩ := k
  · exact (star0 m h).elim fun u k => ⟨_, ⟨u, .inl rfl⟩, k⟩
  · obtain ⟨u, c, d⟩ := star0 (S := fun i => -S i) (Y := fun i => -Y i) (v := v) m (neg_neg (B.b v) ▸
      ⟨fun i k => by simp only [nn]; exact ⟨(h.sg i k).1.neg, (h.sg i k).2.1.neg, (h.sg i k).2.2⟩, (nn _ _).trans h.nm, (nn _ _).trans h.zw⟩)
    exact ⟨_, ⟨u, .inr rfl⟩, fun i k => by rw [← nn, neg_neg, c i k], fun r g z => by rw [← nn, neg_neg, d _ g.neg ((nn _ _).trans z)]⟩
end P
end UnramifiedPlaces.BasedRingRigidity
