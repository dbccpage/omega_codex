import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.GeneralPosition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.TorsionFinite

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {M' : Type} [Field M']
  [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M']
  {ι : M →+* M'} {act : (k' ≃ₐ[k] k') →* RingAut M'}

theorem principalDivisor_one : dv k' (1 : M') = 0 := by
  ext V
  rw [principal_divisor_apply_eq_ord, ord_one]
  rfl

theorem eq_of_effective_of_linearly_equivalent {X Y : Dv k' M'} (hX : 0 ≤ X) (hY : hasOnlyConstantSections Y) {w : M'} (hw : w ≠ 0)
    (h : X = Y + dv k' w) : X = Y := by
  obtain ⟨c, hc⟩ := hY w (Or.inr fun V => by
    have h1 : (0 : ℤ) ≤ X V := hX V
    rw [h] at h1
    have h2 : (0 : ℤ) ≤ Y V + ord V w := h1
    omega)
  have hc0 : c ≠ 0 := by rintro rfl; exact hw (by rw [hc, map_zero])
  have h0 : ∀ (V : Place k' M') (a : k'), a ≠ 0 → 0 ≤ ord V (algebraMap k' M' a) := fun V a ha => by
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    have h1 := ord_spec V ht ((map_ne_zero (algebraMap k' M')).mpr ha)
    have h2 := (V.1.valuation_le_one_iff _).mpr (V.2.1 a)
    rw [h1, ← zpow_zero (V.1.valuation t), or_le V ht] at h2
    exact h2
  have h3 : dv k' w = 0 := (eq_of_le_of_deg (D := 0) (E := dv k' w)
    (fun V => by rw [principal_divisor_apply_eq_ord, hc]; exact h0 V c hc0) (by rw [deg_principal_divisor_eq_zero₂, deg_zero])).symm
  rw [h, h3, add_zero]

theorem constantActDivisor_nonneg (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') {X : Dv k' M'} (hX : 0 ≤ X) : 0 ≤ constantActDivisor act σ X :=
  fun V => by rw [constantActDivisor_apply H]; exact hX _

theorem isAlgebraic_of_translates_pTorsion (p : ℕ) [Fact p.Prime] (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k') (T : Finset k') (X : Dv k' M')
    (hX : 0 ≤ X) (hc : hasOnlyConstantSections X)
    (h : ∀ τ : k' ≃ₐ[k] k', fixesAlgebraicOver (T : Set k') τ → ∃ u : M', u ≠ 0 ∧ (p : ℤ) • (constantActDivisor act τ X - X) = dv k' u)
    (φ : M →ₐ[k] k') (hφ : X (embeddingPlace H.ext φ) ≠ 0) : IsAlgebraic (IntermediateField.adjoin k (T : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X)) := by
  classical
  obtain ⟨R, hR⟩ := finite_torsion_divisor_classes (k := k') (M := M') p
  let Or : Set (Dv k' M') := {Y | ∃ τ : k' ≃ₐ[k] k', fixesAlgebraicOver (T : Set k') τ ∧ constantActDivisor act τ X = Y}
  have h1 : ∀ Y ∈ Or, ∃ A0 ∈ R, ∃ w : M', w ≠ 0 ∧ Y - X = A0 + dv k' w := by
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨u, hu, h2⟩ := h τ hτ
    exact hR _ u hu h2
  choose! c hcR w hw0 hw using h1
  have hfin : Or.Finite := by
    refine Set.Finite.of_injOn (f := c) (t := (R : Set (Dv k' M'))) (fun Y hY => hcR Y hY) ?_ R.finite_toSet
    intro Y hY Z hZ hYZ
    have e1 := hw Y hY
    have e2 := hw Z hZ
    obtain ⟨τ, -, hτ⟩ := id hY
    obtain ⟨σ, -, hσ⟩ := id hZ
    refine eq_of_effective_of_linearly_equivalent (hτ ▸ constantActDivisor_nonneg H τ hX) (hσ ▸ Cst_D H σ hc)
      (div_ne_zero (hw0 Y hY) (hw0 Z hZ)) ?_
    rw [principalDivisor_div (hw0 Y hY) (hw0 Z hZ)]
    rw [hYZ] at e1
    ext V
    have a1 := DFunLike.congr_fun e1 V
    have a2 := DFunLike.congr_fun e2 V
    simp only [Finsupp.add_apply, Finsupp.sub_apply] at a1 a2 ⊢
    omega
  refine isAlgebraic_of_finite_place_orbit H B T φ (⋃ Y ∈ Or, (Y.support : Set (Place k' M')))
    (hfin.biUnion fun Y _ => Y.support.finite_toSet) fun τ hτ => ?_
  refine Set.mem_biUnion (x := constantActDivisor act τ X) ⟨τ, hτ, rfl⟩ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff, constantActDivisor_constantActPlace H]
  exact hφ

theorem embeddingDivisor_apply_ne_zero (hι : IsConstExt k k' ι) {n : ℕ} (φ : Fin n → (M →ₐ[k] k')) (i : Fin n) :
    embeddingDivisor (M' := M') hι φ (embeddingPlace hι (φ i)) ≠ 0 := by
  have h1 : Finsupp.single (embeddingPlace hι (φ i)) (1 : ℤ) ≤ embeddingDivisor (M' := M') hι φ :=
    Finset.single_le_sum (f := fun j => Finsupp.single (embeddingPlace hι (φ j)) (1 : ℤ))
      (fun j _ => Finsupp.single_nonneg.mpr zero_le_one) (Finset.mem_univ i)
  have h2 := h1 (embeddingPlace hι (φ i))
  rw [Finsupp.single_eq_same] at h2
  omega

theorem false_of_stabiliser_fixes_point (p : ℕ) [Fact p.Prime] (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k')
    (φ : Fin (gen k' M') → (M →ₐ[k] k')) (hφ : isIndependentEmbeddings φ) (Q : Dv k' M') (hQ : 0 ≤ Q) (hd : deg Q = gen k' M')
    (h : ∀ τ : k' ≃ₐ[k] k', constantActDivisor act τ Q = Q →
      ∃ u : M', u ≠ 0 ∧ (p : ℤ) • (constantActDivisor act τ (embeddingDivisor H.ext φ) - embeddingDivisor H.ext φ) = dv k' u)
    (W : Place k' M') (hW : Q W ≠ 0)
    (hf : ∀ τ : k' ≃ₐ[k] k', fixesAlgebraicOver (coordinateValuesOfDivisor H.ext (Q - Finsupp.single W 1) : Set k') τ → constantActPlace act τ W = W) :
    False := by
  have h1 := card_coordinates_le_deg H.ext (divisor_sub_single_nonneg hQ hW)
  rw [deg_sub, deg_single, hd] at h1
  have h2 := le_card_of_algebraicIndependent_of_isAlgebraic _ hφ (coordinateValuesOfDivisor H.ext (Q - Finsupp.single W 1)) fun i =>
    isAlgebraic_of_translates_pTorsion p H B _ _ (embeddingDivisor_nonneg H.ext φ) (gen_cst H B φ hφ) (fun τ hτ => h τ (by
      have h3 := divisor_action_eq_self_of_coordinateValues_subset H hτ _ subset_rfl
      rw [constantActDivisor_sub H, constantActDivisor_single, hf τ hτ] at h3
      exact sub_left_injective h3)) (φ i) (embeddingDivisor_apply_ne_zero H.ext φ i)
  omega

end
end AbsoluteGrothendieck.CurveSurfaceGroup
