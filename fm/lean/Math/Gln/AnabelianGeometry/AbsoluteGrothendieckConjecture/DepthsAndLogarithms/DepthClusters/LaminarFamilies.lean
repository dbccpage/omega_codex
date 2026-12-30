import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.DepthClusters.Complement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.DepthClusters.QuadraticForm

namespace AbsoluteGrothendieck.ConfigurationProductFibres.TA

theorem exists_isLaminarWeightedFamily {e m : ℕ} {ι : Type} [Fintype ι] (col : ι → Fin e) (I : ι → Finset (Fin m))
    (a : ι → ℝ) (c : ℝ) (hm : 2 ≤ m) (hc : 0 < c) (ha : ∀ k, 0 ≤ a k) (h2 : ∀ k, 2 ≤ (I k).card)
    (h3 : ∀ k, I k ≠ Finset.univ)
    (hl : ∀ k k', col k = col k' → Disjoint (I k) (I k') ∨ I k ⊆ I k' ∨ I k' ⊆ I k)
    (hp : ∀ i j, i ≠ j → jointMembershipWeight I a i j = c) :
    ∃ (I' : ι → Finset (Option (Fin m))) (lam : Option (Fin m) → ℝ), IsLaminarWeightedFamily col I' a lam := by
  classical
  let lam : Option (Fin m) → ℝ := fun y => y.elim c (fun i => jointMembershipWeight I a i i - c)
  refine ⟨fun k => smallerOfSelfCompl ((I k).map Function.Embedding.some), lam, ha, ?_, ⟨none, hc⟩, ?_, ?_, ?_⟩
  · intro y
    cases y with
    | none => exact hc.le
    | some i =>
      have := Fin.nontrivial_iff_two_le.2 hm
      obtain ⟨j, hj⟩ := exists_ne i
      show 0 ≤ jointMembershipWeight I a i i - c
      rw [← hp i j hj.symm]
      have : jointMembershipWeight I a i j ≤ jointMembershipWeight I a i i := Finset.sum_le_sum fun k _ => by
        split_ifs with h h'
        · exact le_rfl
        · exact absurd ⟨h.1, h.1⟩ h'
        · exact ha k
        · exact le_rfl
      linarith
  · intro k
    have hlt := (Finset.card_lt_iff_ne_univ _).2 (h3 k)
    simp only [Fintype.card_fin] at hlt
    have := fl_card_bounds ((I k).map Function.Embedding.some) (by rw [Finset.card_map]; exact h2 k)
      (by rw [Finset.card_map, Fintype.card_option, Fintype.card_fin]; omega)
    exact this
  · intro k k' h
    apply fl_disjoint_or_subset
    rcases hl k k' h with h | h | h
    · exact Or.inl ((Finset.disjoint_map _).2 h)
    · exact Or.inr (Or.inl ((Finset.map_subset_map).2 h))
    · exact Or.inr (Or.inr ((Finset.map_subset_map).2 h))
  · intro z z' hz hz'
    have e1 : ∀ k, (∑ y ∈ smallerOfSelfCompl ((I k).map Function.Embedding.some), z y) *
        ∑ y ∈ smallerOfSelfCompl ((I k).map Function.Embedding.some), z' y =
        (∑ i ∈ I k, z (some i)) * ∑ i ∈ I k, z' (some i) := by
      intro k
      rw [fl_sum_mul_sum _ z z' hz hz', Finset.sum_map, Finset.sum_map]
      rfl
    simp_rw [e1]
    rw [sum_mul_sum_mul_sum_eq_jointMembershipWeight]
    have hA : ∀ i j, jointMembershipWeight I a i j = c + if i = j then jointMembershipWeight I a i i - c else 0 := by
      intro i j
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, hp i j h]; ring
    have hz0 : z none = -∑ i, z (some i) := by rw [Fintype.sum_option] at hz; linarith
    have hz0' : z' none = -∑ i, z' (some i) := by rw [Fintype.sum_option] at hz'; linarith
    calc ∑ i, ∑ j, z (some i) * z' (some j) * jointMembershipWeight I a i j
        = ∑ i, ∑ j, (c * (z (some i) * z' (some j)) +
            if i = j then (jointMembershipWeight I a i i - c) * (z (some i) * z' (some j)) else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hA i j]; split_ifs <;> ring
      _ = c * ((∑ i, z (some i)) * ∑ j, z' (some j)) +
            ∑ i, (jointMembershipWeight I a i i - c) * (z (some i) * z' (some i)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
            Finset.mul_sum]
      _ = ∑ y, lam y * (z y * z' y) := by
          rw [Fintype.sum_option, hz0, hz0']
          simp only [lam, Option.elim]
          ring

end AbsoluteGrothendieck.ConfigurationProductFibres.TA
