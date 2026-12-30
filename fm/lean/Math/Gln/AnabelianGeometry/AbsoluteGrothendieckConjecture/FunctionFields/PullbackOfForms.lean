import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.CoveringStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

section
variable {F' : Type} [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

variable (F') in
theorem exists_place_comap_eq₃ (V : Place k F) : ∃ V' : Place k F', V'.1.comap (algebraMap F F') = V.1 := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have h := ((fund (k := k) (F := F) F').2 V t ht).2.2
  by_contra hn
  have he : {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun V' hV' => hn ⟨V', hV'⟩
  rw [he, finsum_mem_empty] at h
  have : 0 < Module.finrank F F' := Module.finrank_pos
  omega

variable (F F') in
theorem dx_algebraMap_X_ne_zero : dx k F' (algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X)) ≠ 0 := by
  obtain ⟨V⟩ := exists_place (k := k) (F := F)
  obtain ⟨V', hV'⟩ := exists_place_comap_eq₃ F' V
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have h1 := ((fund (k := k) (F := F) F').2 V t ht).2.1 V' hV'
  have h2 := (ordw_dx_eq_ord_sub_one V' (f := algebraMap F F' t) (by omega)).1
  intro h
  rw [dx_algebraMap_chain_rule₂, h, mul_zero] at h2
  exact h2 rfl

theorem regular_form_iff_pullback_regular (a : F) : a ∈ WW (0 : Dv k F) ↔
    algebraMap F F' a * dx k F' (algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X)) ∈ WW (0 : Dv k F') := by
  by_cases ha : a = 0
  · exact iff_of_true (Or.inl ha) (Or.inl (by rw [ha, map_zero, zero_mul]))
  obtain ⟨h1, h2⟩ := fund (k := k) (F := F) F'
  constructor
  · intro h
    refine Or.inr fun V' => ?_
    obtain ⟨V, hV⟩ := h1 V'
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    have h3 := (h2 V t ht).2.1 V' hV
    have h4 : 0 ≤ formOrder₂ V a := h.resolve_left ha V
    rw [formOrder_pullback hV ht ha]
    have := mul_nonneg (show 0 ≤ ord V' (algebraMap F F' t) by omega) h4
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  · intro h
    refine Or.inr fun V => ?_
    obtain ⟨V', hV⟩ := exists_place_comap_eq₃ F' V
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    have h3 := (h2 V t ht).2.1 V' hV
    have h4 : 0 ≤ formOrder₂ V' _ := h.resolve_left (mul_ne_zero ((map_ne_zero _).mpr ha) (dx_algebraMap_X_ne_zero F F')) V'
    rw [formOrder_pullback hV ht ha] at h4
    show 0 ≤ formOrder₂ V a
    by_contra hn
    nlinarith
end

theorem pull : PullbackProperties k F := by
  intro F' _ _ _ _ _ _ _ _ f v
  rw [regular_form_iff_pullback_regular (F' := F'), dx_algebraMap_chain_rule₂ v, map_mul, mul_assoc]

theorem same : CurveUniqueness k F := by
  intro F' _ _ _ _ _ _ _ _
  constructor
  · have := finiteDimensional_WS (0 : Dv k F')
    let φ : F →ₗ[k] F' := LinearMap.mulRight k (dx k F' (algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X))) ∘ₗ
      (IsScalarTower.toAlgHom k F F').toLinearMap
    have hφ : ∀ a ∈ FormSubspaceOfDivisor (0 : Dv k F), φ a ∈ FormSubspaceOfDivisor (0 : Dv k F') := fun a ha =>
      (mem_formSubspaceOfDivisor_iff _ _).mpr ((regular_form_iff_pullback_regular a).mp ((mem_formSubspaceOfDivisor_iff _ _).mp ha))
    show Module.finrank k (FormSubspaceOfDivisor (0 : Dv k F)) ≤ Module.finrank k (FormSubspaceOfDivisor (0 : Dv k F'))
    refine LinearMap.finrank_le_finrank_of_injective (f := φ.restrict hφ) fun a b h => Subtype.ext ?_
    exact (algebraMap F F').injective (mul_right_cancel₀ (dx_algebraMap_X_ne_zero F F') (congrArg Subtype.val h))
  · intro hg hgg
    obtain ⟨h1, h2⟩ := fund (k := k) (F := F) F'
    choose π hπ using h1
    choose t ht using fun V : Place k F => exists_isUnif_thm V
    have he : ∀ (V' : Place k F') (V : Place k F) (s : F), V'.1.comap (algebraMap F F') = V.1 → IsUnif V s →
        ord V' (algebraMap F F' (t (π V'))) = ord V' (algebraMap F F' s) := by
      intro V' V s h hs
      have hV : V = π V' := Subtype.ext (h.symm.trans (hπ V'))
      subst hV
      rw [ord_algebraMap_eq_ramification_mul h (ht _) s, ord_unif _ hs, mul_one]
    have h3 := (rh (k := k) (F := F) F' _ he).2
    have h4 : 0 ≤ ∑ᶠ V' : Place k F', (ord V' (algebraMap F F' (t (π V'))) - 1) :=
      finsum_nonneg fun V' => sub_nonneg.mpr ((h2 (π V') _ (ht _)).2.1 V' (hπ V'))
    have h5 : 0 < Module.finrank F F' := Module.finrank_pos
    rw [hgg] at h3
    have h6 : (2 : ℤ) ≤ gen k F := by exact_mod_cast hg
    by_contra hn
    have h7 : (2 : ℤ) ≤ Module.finrank F F' := by omega
    nlinarith

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
