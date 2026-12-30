import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Dichotomy.VertexInvariants

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem rank_bounds_false_of_large_rank {a r d : ℕ} {γ ρ al : Fin a → ℕ} (hS : 2 * ∑ i : Fin a, γ i + ∑ i : Fin a, al i + 2 * d ≤ r + 2 * a)
    (hN : (Finset.univ.filter fun i : Fin a => al i = 0).card ≤ d) (h0 : ∀ i : Fin a, al i = 0 → ρ i ≤ 2 * γ i)
    (h1 : ∀ i : Fin a, 1 ≤ al i → ρ i + 1 ≤ 2 * γ i + al i ∧ 2 ≤ 2 * γ i + al i) (w : Fin a) (hw : r + 2 ≤ ρ w) :
    False := by
  have le : ∀ i ∈ Finset.univ, 2 + (if i = w then r + 1 else 0) ≤
      2 * γ i + al i + 2 * (if al i = 0 then 1 else 0) := fun i _ => by
    have a0 := h0 i
    have a1 := h1 i
    by_cases q : i = w
    · subst q; split_ifs <;> omega
    · rw [if_neg q]; split_ifs <;> omega
  have s := Finset.sum_le_sum le
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, Finset.sum_const, Finset.card_fin,
    smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at s
  omega
theorem rank_bounds_false_of_le_add_one {a r d : ℕ} {γ ρ : Fin a → ℕ} (hS : 2 * ∑ i : Fin a, γ i + 2 * d ≤ r + 2 * a) (hG : a ≤ d + 1)
    (hB : r + a + 1 ≤ ∑ i : Fin a, ρ i + d) (h : ∀ i : Fin a, ρ i + 1 ≤ 2 * γ i ∨ (γ i = 0 ∧ ρ i = 0)) : False := by
  by_cases q : ∀ i : Fin a, ρ i = 0
  · simp only [q, Finset.sum_const_zero] at hB
    omega
  · obtain ⟨w, hw⟩ := not_forall.1 q
    have s : ∑ i : Fin a, ρ i < ∑ i : Fin a, 2 * γ i := Finset.sum_lt_sum (fun i _ => by have := h i; omega)
      ⟨w, Finset.mem_univ _, by have := h w; omega⟩
    rw [← Finset.mul_sum] at s
    omega
theorem rank_image_ge_and_image_eq_of_le (hR : OpenSubgroupRank p) [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {g : ℕ}
    {α β : Fin g → π.ker} (hH : IsClosedSurfaceWeightExtension p π α β x) {W : Subgroup π.ker} (ho : IsOpen (Im p N W : Set π.ker)) {ρ : ℕ}
    (h : HasCharacterRank p (Op p N) (Im p N W) ρ) : N.index * (2 * g + n - 2) + 2 ≤ ρ ∧
      (ρ ≤ N.index * (2 * g + n - 2) + 2 → Im p N W = N) := by
  have := LevelTreeComparison.CharacterCounting₂.compactSpace_ker_of_continuous p hH.2.1
  have k := (hR _ g n α β x N _ hH.2.2.2.1 hH.2.2.2.2.1 hH.2.2.2.2.2.1 ho (proPResidual_le_stabiliserImage N W) (stabiliserImage_le N W)).1
  have e : ρ = _ := Nat.pow_right_injective (Fact.out : p.Prime).two_le (h.symm.trans k)
  have := (Im p N W).quotient_finite_of_isOpen ho
  have i0 : (Im p N W).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [← Subgroup.relIndex_mul_index (stabiliserImage_le N W)] at e i0
  have i1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul i0)
  have i2 : 0 < N.index * (2 * g + n - 2) := Nat.mul_pos (Nat.pos_of_ne_zero (right_ne_zero_of_mul i0))
    (by have := hH.2.2.2.2.1; omega)
  rw [mul_assoc] at e
  refine ⟨by nlinarith, fun l => le_antisymm (stabiliserImage_le N W) (Subgroup.relIndex_eq_one.1 ?_)⟩
  by_contra ne
  have : 2 ≤ (Im p N W).relIndex N := by omega
  nlinarith

end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy
