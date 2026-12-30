import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.Rationality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors.RiemannInequality

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem transcendental_of_adjoin_simple_eq_top {g : F} (h : k⟮g⟯ = ⊤) : Transcendental k g := by
  intro ha
  obtain ⟨c, hc⟩ := const_of_algebraic ha
  obtain ⟨f, hf⟩ := exists_transcendental_function (k := k) (F := F)
  have hb : k⟮g⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, hc]
    exact IntermediateField.algebraMap_mem _ c
  have : f ∈ (⊥ : IntermediateField k F) := by rw [← hb, h]; exact IntermediateField.mem_top
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.1 this
  exact hf (by rw [← hc']; exact isAlgebraic_algebraMap c')

theorem adjoin_simple_eq_of_mem_of_mem {f g : F} (h1 : f ∈ k⟮g⟯) (h2 : g ∈ k⟮f⟯) : k⟮f⟯ = k⟮g⟯ :=
  le_antisymm (IntermediateField.adjoin_simple_le_iff.2 h1) (IntermediateField.adjoin_simple_le_iff.2 h2)

theorem ne_zero_of_adjoin_simple_eq_top {g : F} (h : k⟮g⟯ = ⊤) : g ≠ 0 := fun h0 => transcendental_of_adjoin_simple_eq_top h (h0 ▸ isAlgebraic_zero)

theorem exists_unique_simple_pole_of_adjoin_eq_top {g : F} (h : k⟮g⟯ = ⊤) : ∃ Z : Place k F, ord Z g = -1 ∧ ∀ V, V ≠ Z → 0 ≤ ord V g := by
  classical
  have ht := transcendental_of_adjoin_simple_eq_top h
  obtain ⟨-, hP⟩ := poleDivisorDegree_holds k F g ht
  have h1 : Module.finrank k⟮g⟯ F = 1 := by
    rw [h]; exact IntermediateField.finrank_top
  rw [h1, Nat.cast_one] at hP
  have hfin : (Function.support fun V : Place k F => max 0 (-ord V g)).Finite := finite_support_pole_order₂ g
  have hnn : ∀ V : Place k F, 0 ≤ max 0 (-ord V g) := fun V => le_max_left _ _
  obtain ⟨Z, hZ⟩ : ∃ Z : Place k F, max 0 (-ord Z g) ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [finsum_eq_zero_of_forall_eq_zero hc] at hP
    exact one_ne_zero hP
  have hle : ∀ V, max 0 (-ord V g) ≤ 1 := fun V => hP ▸ single_le_finsum V hfin hnn
  have hZ1 : ord Z g = -1 := by
    have := hle Z
    have h0 : 0 < max 0 (-ord Z g) := lt_of_le_of_ne (hnn Z) (Ne.symm hZ)
    rcases le_total 0 (-ord Z g) with h' | h'
    · rw [max_eq_right h'] at this h0; omega
    · rw [max_eq_left h'] at h0; exact absurd h0 (lt_irrefl 0)
  refine ⟨Z, hZ1, fun V hV => ?_⟩
  by_contra hneg
  push Not at hneg
  have hV0 : max 0 (-ord V g) = -ord V g := max_eq_right (by omega)
  have hZ0 : max 0 (-ord Z g) = 1 := by rw [hZ1]; norm_num
  rw [finsum_eq_sum_of_support_subset _ (Set.Finite.coe_toFinset hfin).symm.subset] at hP
  have hsub : ({V, Z} : Finset (Place k F)) ⊆ hfin.toFinset := by
    intro W hW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    rcases hW with rfl | rfl
    · rw [hV0]; omega
    · rw [hZ0]; exact one_ne_zero
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun W _ _ => hnn W)
  rw [Finset.sum_pair hV, hV0, hZ0, ← hP] at this
  omega

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
