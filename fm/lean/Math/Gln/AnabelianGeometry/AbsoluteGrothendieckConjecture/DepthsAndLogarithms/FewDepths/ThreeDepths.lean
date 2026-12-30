import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.FewDepths.Restriction

namespace AbsoluteGrothendieck.ConfigurationProductFibres.FewDepths
open AbsoluteGrothendieck.ConfigurationProductFibres

def isDepthTripleConstSum {m : ℕ} (a b d : Fin m → Fin m → ℝ) (c : ℝ) : Prop :=
  Depth a ∧ Depth b ∧ Depth d ∧ ∀ i j, i ≠ j → a i j + b i j + d i j = c

theorem depth_ne_and_eq_zero_of_pos {m : ℕ} {a : Fin m → Fin m → ℝ} (h : Depth a) {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k)
    (hp : 0 < a i j) (h0 : a i k = 0) : j ≠ k ∧ a j k = 0 := by
  have hjk : j ≠ k := fun e => by rw [e, h0] at hp; exact lt_irrefl _ hp
  refine ⟨hjk, le_antisymm ?_ (h.2.1 _ _ hjk)⟩
  have := h.2.2.2 i j k hij hjk hik
  rw [h0] at this
  exact (min_le_iff.1 this).resolve_left (not_le.2 hp)

theorem depth_pos_trans {m : ℕ} {a : Fin m → Fin m → ℝ} (h : Depth a) {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hp : 0 < a i j) (hq : 0 < a i k) : 0 < a j k :=
  (lt_min (by rwa [h.1]) hq).trans_le (h.2.2.2 j i k hij.symm hik hjk)

theorem depth_eq_abs_sub_of_triple {m : ℕ} {a b d : Fin m → Fin m → ℝ} {c : ℝ} (h : isDepthTripleConstSum a b d c) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hp : 0 < a i j) (h0 : a i k = 0) (h0' : a j k = 0) :
    a i j = |b i k - b j k| := by
  obtain ⟨-, hb, hd, hs⟩ := h
  have e1 := hs i j hij
  have e2 := hs i k hik
  have e3 := hs j k hjk
  have b1 := hb.2.2.2 i j k hij hjk hik
  have b2 := hb.2.2.2 j i k hij.symm hik hjk
  have b3 := hb.2.2.2 i k j hik hjk.symm hij
  have d1 := hd.2.2.2 i j k hij hjk hik
  have d2 := hd.2.2.2 j i k hij.symm hik hjk
  have d3 := hd.2.2.2 i k j hik hjk.symm hij
  rw [hb.1 j i] at b2
  rw [hb.1 k j] at b3
  rw [hd.1 j i] at d2
  rw [hd.1 k j] at d3
  rw [min_le_iff] at b1 b2 b3 d1 d2 d3
  rcases lt_trichotomy (b i k) (b j k) with h | h | h
  · rw [abs_of_neg (sub_neg.2 h)]
    rcases b1 with b1 | b1 <;> rcases b3 with b3 | b3 <;> rcases d2 with d2 | d2 <;>
      rcases d3 with d3 | d3 <;> linarith
  · rcases b3 with b3 | b3 <;> rcases d3 with d3 | d3 <;> linarith
  · rw [abs_of_pos (sub_pos.2 h)]
    rcases b2 with b2 | b2 <;> rcases b3 with b3 | b3 <;> rcases d1 with d1 | d1 <;>
      rcases d3 with d3 | d3 <;> linarith

theorem abs_sub_cases_of_ne {x y : ℝ} (h : x ≠ y) : (|x - y| = x - y ∧ y < x) ∨ (|x - y| = y - x ∧ x < y) := by
  rcases lt_or_gt_of_ne h with a | a
  · exact Or.inr ⟨by rw [abs_of_neg (sub_neg.2 a), neg_sub], a⟩
  · exact Or.inl ⟨abs_of_pos (sub_pos.2 a), a⟩

theorem midpoint_of_ultrametric_abs_sub {x y z : ℝ} (h1 : min |x - y| |y - z| ≤ |x - z|) (h2 : min |x - y| |x - z| ≤ |y - z|)
    (h3 : min |x - z| |y - z| ≤ |x - y|) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x + y = 2 * z ∨ x + z = 2 * y ∨ y + z = 2 * x := by
  rw [min_le_iff] at h1 h2 h3
  rcases abs_sub_cases_of_ne hxy with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases abs_sub_cases_of_ne hxz with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
    rcases abs_sub_cases_of_ne hyz with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;>
    first | (left; linarith) | (right; left; linarith) | (right; right; linarith)

theorem depth_triple_ne_and_midpoint {m : ℕ} {a b d : Fin m → Fin m → ℝ} {c : ℝ} (h : isDepthTripleConstSum a b d c) {i j l k : Fin m}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hik : i ≠ k) (hjk : j ≠ k) (hlk : l ≠ k)
    (p1 : 0 < a i j) (p2 : 0 < a i l) (p3 : 0 < a j l) (z1 : a i k = 0) (z2 : a j k = 0) (z3 : a l k = 0) :
    (b i k ≠ b j k ∧ b i k ≠ b l k ∧ b j k ≠ b l k) ∧
      (b i k + b j k = 2 * b l k ∨ b i k + b l k = 2 * b j k ∨ b j k + b l k = 2 * b i k) := by
  have e1 := depth_eq_abs_sub_of_triple h hij hik hjk p1 z1 z2
  have e2 := depth_eq_abs_sub_of_triple h hil hik hlk p2 z1 z3
  have e3 := depth_eq_abs_sub_of_triple h hjl hjk hlk p3 z2 z3
  have n1 : b i k ≠ b j k := sub_ne_zero.1 (abs_pos.1 (e1 ▸ p1))
  have n2 : b i k ≠ b l k := sub_ne_zero.1 (abs_pos.1 (e2 ▸ p2))
  have n3 : b j k ≠ b l k := sub_ne_zero.1 (abs_pos.1 (e3 ▸ p3))
  refine ⟨⟨n1, n2, n3⟩, midpoint_of_ultrametric_abs_sub ?_ ?_ ?_ n1 n2 n3⟩ <;> rw [← e1, ← e2, ← e3]
  · exact h.1.2.2.2 i j l hij hjl hil
  · have := h.1.2.2.2 j i l hij.symm hil hjl
    rwa [h.1.1 j i] at this
  · have := h.1.2.2.2 i l j hil hjl.symm hij
    rwa [h.1.1 l j] at this

theorem no_top_class_four_points {m : ℕ} {a b d : Fin m → Fin m → ℝ} {c : ℝ} (h : isDepthTripleConstSum a b d c) {i j l n : Fin m}
    (hij : i ≠ j) (hil : i ≠ l) (hin : i ≠ n) (hjl : j ≠ l) (hjn : j ≠ n) (hln : l ≠ n)
    (p1 : 0 < a i j) (p2 : 0 < a i l) (p3 : 0 < a i n) : False := by
  obtain ⟨k, hik, z1⟩ := depth_exists_ne_eq_zero h.1 i
  obtain ⟨hjk, z2⟩ := depth_ne_and_eq_zero_of_pos h.1 hij hik p1 z1
  obtain ⟨hlk, z3⟩ := depth_ne_and_eq_zero_of_pos h.1 hil hik p2 z1
  obtain ⟨hnk, z4⟩ := depth_ne_and_eq_zero_of_pos h.1 hin hik p3 z1
  have p4 := depth_pos_trans h.1 hij hil hjl p1 p2
  have p5 := depth_pos_trans h.1 hij hin hjn p1 p3
  have p6 := depth_pos_trans h.1 hil hin hln p2 p3
  obtain ⟨⟨n1, n2, n3⟩, m1⟩ := depth_triple_ne_and_midpoint h hij hil hjl hik hjk hlk p1 p2 p4 z1 z2 z3
  obtain ⟨⟨-, n4, n5⟩, m2⟩ := depth_triple_ne_and_midpoint h hij hin hjn hik hjk hnk p1 p3 p5 z1 z2 z4
  obtain ⟨⟨-, -, n6⟩, m3⟩ := depth_triple_ne_and_midpoint h hil hin hln hik hlk hnk p2 p3 p6 z1 z3 z4
  rcases m1 with m1 | m1 | m1 <;> rcases m2 with m2 | m2 | m2 <;> rcases m3 with m3 | m3 | m3 <;>
    first | exact n1 (by linarith) | exact n2 (by linarith) | exact n3 (by linarith)
          | exact n4 (by linarith) | exact n5 (by linarith) | exact n6 (by linarith)

end AbsoluteGrothendieck.ConfigurationProductFibres.FewDepths
