import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def hasOnlySimplePoleAt (Pi : Place k F) (g : F) : Prop := ord Pi g = -1 ∧ ∀ V : Place k F, V ≠ Pi → 0 ≤ ord V g

variable {Pi : Place k F} {g : F}

theorem simplePole_ne_zero (h : hasOnlySimplePoleAt Pi g) : g ≠ 0 := fun h0 => by have := h.1; rw [h0, ord_zero] at this; omega

theorem simplePole_ne_const (h : hasOnlySimplePoleAt Pi g) (c : k) : g ≠ algebraMap k F c := fun h0 => by
  have := h.1; rw [h0, ord_const] at this; omega

theorem simplePole_transcendental (h : hasOnlySimplePoleAt Pi g) : Transcendental k g := fun ha => by
  obtain ⟨c, hc⟩ := const_of_algebraic ha; exact simplePole_ne_const h c hc

theorem simplePole_sub_const (h : hasOnlySimplePoleAt Pi g) (c : k) : hasOnlySimplePoleAt Pi (g - algebraMap k F c) := by
  have hc : ∀ V : Place k F, -algebraMap k F c = 0 ∨ 0 ≤ ord V (-algebraMap k F c) := fun V =>
    Or.inr (by rw [ord_neg, ord_const])
  refine ⟨?_, fun V hV => ?_⟩
  · rw [sub_eq_add_neg]
    refine (ord_add_of_lt Pi (simplePole_ne_zero h) ?_).2.trans h.1
    rcases eq_or_ne c 0 with rfl | hc0
    · left; simp
    · right; rw [ord_neg, ord_const, h.1]; norm_num
  · rw [sub_eq_add_neg]
    rcases ord_add_ge V (Or.inr (h.2 V hV)) (hc V) with h0 | h0
    · rw [h0, ord_zero]
    · exact h0

theorem simplePole_const_mul (h : hasOnlySimplePoleAt Pi g) {c : k} (hc : c ≠ 0) : hasOnlySimplePoleAt Pi (algebraMap k F c * g) := by
  have hc' : algebraMap k F c ≠ 0 := by simpa using hc
  refine ⟨?_, fun V hV => ?_⟩
  · rw [ord_mul Pi hc' (simplePole_ne_zero h), ord_const, h.1, zero_add]
  · rw [ord_mul V hc' (simplePole_ne_zero h), ord_const, zero_add]; exact h.2 V hV

theorem simplePole_adjoin_eq_top (h : hasOnlySimplePoleAt Pi g) : k⟮g⟯ = ⊤ := by
  have hP := (poleDivisorDegree_holds k F g (simplePole_transcendental h)).2
  rw [finsum_eq_single _ Pi (fun V hV => max_eq_left (by linarith [h.2 V hV])), h.1] at hP
  norm_num at hP
  exact IntermediateField.finrank_eq_one_iff_eq_top.1 hP

theorem simplePole_zero_unique (h : hasOnlySimplePoleAt Pi g) {V W : Place k F} (hV : V.1.valuation g < 1) (hW : W.1.valuation g < 1) :
    V = W := by
  classical
  by_contra hne
  have htr : Transcendental k g⁻¹ := fun ha => by
    obtain ⟨c, hc⟩ := const_of_algebraic ha
    apply simplePole_ne_const h c⁻¹
    rw [← inv_inv g, hc, map_inv₀]
  have htop : k⟮g⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← simplePole_adjoin_eq_top h]
    exact IntermediateField.adjoin_simple_le_iff.2 (by
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k g⁻¹))
  have hP := (poleDivisorDegree_holds k F g⁻¹ htr).2
  rw [IntermediateField.finrank_eq_one_iff_eq_top.2 htop] at hP
  simp only [ord_inv, neg_neg, Nat.cast_one] at hP
  have hv : 1 ≤ ord V g := ((val_lt_one_iff V g).1 hV).resolve_left (simplePole_ne_zero h)
  have hw : 1 ≤ ord W g := ((val_lt_one_iff W g).1 hW).resolve_left (simplePole_ne_zero h)
  let φ := fun U : Place k F => max 0 (ord U g)
  have hs : (Function.support φ).Finite := (ord_finite g).subset fun U hU h0 => hU (by simp [φ, h0])
  have hpos : ∀ U, 1 ≤ ord U g → φ U ≠ 0 := fun U hU =>
    (lt_of_lt_of_le one_pos (le_trans hU (le_max_right _ _))).ne'
  have hsub : ({V, W} : Finset (Place k F)) ⊆ hs.toFinset := by
    intro U hU
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact hpos _ hv
    · rw [Finset.mem_singleton.1 hU]; exact hpos _ hw
  have e2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ => le_max_left 0 (ord U g))
  rw [Finset.sum_pair hne, ← finsum_eq_sum φ hs] at e2
  have e3 : φ V + φ W ≤ 1 := by rw [hP]; exact e2
  have e4 : ord V g ≤ φ V := le_max_right _ _
  have e5 : ord W g ≤ φ W := le_max_right _ _
  omega

end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
