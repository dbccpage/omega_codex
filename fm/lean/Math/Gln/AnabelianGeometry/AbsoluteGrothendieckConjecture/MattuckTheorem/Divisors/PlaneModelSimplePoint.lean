import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Divisors.NonspecialDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Divisors.BivariatePolynomials

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k}

theorem exists_transcendental_finrank_eq_card_zeros (Z : Place k X.F) : ∃ (u : X.F) (S : Finset (Place k X.F)), Z ∈ S ∧ u ≠ 0 ∧ Transcendental k u ∧
    (∀ V ∈ S, Val V u 0) ∧ FiniteDimensional k⟮u⟯ X.F ∧ Module.finrank k⟮u⟯ X.F = S.card := by
  classical
  have := infinite_places (k := k) (F := X.F)
  obtain ⟨T, t1, t2⟩ := Infinite.exists_superset_card_eq ({Z} : Finset (Place k X.F)) (2 * gen k X.F + 1) (by simp)
  have hZ : Z ∈ T := t1 (Finset.mem_singleton_self Z)
  have h1 := (riemann_roch_of_large_deg (D := finsetPlaceDivisor T) (by rw [deg_finsetPlaceDivisor, t2]; push_cast; omega)).2
  have h2 := (riemann_roch_of_large_deg (D := finsetPlaceDivisor (T.erase Z)) (by
    rw [deg_finsetPlaceDivisor, Finset.card_erase_of_mem hZ, t2]; push_cast; omega)).2
  rw [deg_finsetPlaceDivisor, t2] at h1
  rw [deg_finsetPlaceDivisor, Finset.card_erase_of_mem hZ, t2] at h2
  obtain ⟨f, hf, hn⟩ := exists_mem_not_mem_of_dm_lt_dm (D := finsetPlaceDivisor (T.erase Z)) (E := finsetPlaceDivisor T) (by push_cast at h1 h2; omega)
  rw [mem_riemannRochSpace_iff₆] at hn
  push Not at hn
  obtain ⟨h0, V, hV⟩ := hn
  have h4 := ((mem_riemannRochSpace_iff₆ _ _).1 hf).resolve_left h0
  have hfZ : ord Z f < 0 := by
    have h5 := h4 V
    rw [finsetPlaceDivisor_apply] at hV h5
    by_cases e : V = Z
    · subst e
      rw [if_neg (Finset.notMem_erase V T)] at hV
      omega
    · simp only [Finset.mem_erase, ne_eq, e, not_false_eq_true, true_and] at hV
      omega
  have tr : ∀ w : X.F, ord Z w ≠ 0 → Transcendental k w := fun w hw ha => by
    obtain ⟨c, rfl⟩ := const_of_algebraic ha
    exact hw (ord_const Z c)
  have e : k⟮f⁻¹⟯ = k⟮f⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self k f)))
    (IntermediateField.adjoin_simple_le_iff.2 (inv_mem_iff.1 (IntermediateField.mem_adjoin_simple_self k f⁻¹)))
  obtain ⟨p1, p2⟩ := poleDivisorDegree_holds₂ (k := k) (F := X.F) f (tr f hfZ.ne)
  refine ⟨f⁻¹, T.filter fun V => ord V f < 0, Finset.mem_filter.2 ⟨hZ, hfZ⟩, inv_ne_zero h0,
    tr _ (by rw [ord_inv]; omega), fun V hV => place_val_zero_iff.2 (Or.inr ?_), e ▸ p1, ?_⟩
  · have := (Finset.mem_filter.1 hV).2
    rw [ord_inv]; omega
  · rw [e]
    have h6 : (fun V : Place k X.F => max 0 (-ord V f)) = fun V => finsetPlaceDivisor (T.filter fun V => ord V f < 0) V := by
      funext V
      have h5 := h4 V
      rw [finsetPlaceDivisor_apply] at h5 ⊢
      by_cases b : ord V f < 0
      · have a : V ∈ T := by
          by_contra a
          rw [if_neg a] at h5
          omega
        rw [if_pos a] at h5
        rw [if_pos (Finset.mem_filter.2 ⟨a, b⟩)]
        omega
      · have a : V ∉ T.filter fun V => ord V f < 0 := fun h => b (Finset.mem_filter.1 h).2
        rw [if_neg a]
        clear h5
        omega
    rw [h6, ← deg_eq_finsum, deg_finsetPlaceDivisor] at p2
    exact_mod_cast p2

variable (X) in
theorem placeIsSimplePointOfPlaneModel_holds : PlaceIsSimplePointOfPlaneModel X := by
  classical
  intro Z
  obtain ⟨u, S, hZ, hu0, hu, hv, fd, hd⟩ := exists_transcendental_finrank_eq_card_zeros Z
  obtain ⟨c0, hc0⟩ := Set.countable_iff_exists_injOn.1 S.countable_toSet
  obtain ⟨c, hc, hcZ⟩ : ∃ c : Place k X.F → k, Set.InjOn c S ∧ c Z = 0 :=
    ⟨fun V => (c0 V : k) - c0 Z, fun a ha b hb h => hc0 ha hb (Nat.cast_injective (sub_left_injective h)), sub_self _⟩
  obtain ⟨y, hy⟩ := approx S (fun V => algebraMap k X.F (c V)) (fun _ => 1)
  have hyv : ∀ V ∈ S, Val V y (c V) := fun V hV => (val_lt_one_iff V _).2 (Or.inr (hy V hV).2.ge)
  obtain ⟨G, g1, g2, g3⟩ := exists_bivariate_relation_natDegree_eq_minpoly hu y
  have hr : ∀ V ∈ S, (G.map (evalRingHom 0)).IsRoot (c V) := fun V hV => by
    have h := val_aevalAeval_evalEval (hv V hV) (hyv V hV) G
    rw [g1] at h
    rw [IsRoot, map_evalRingHom_eval]
    exact place_val_unique₃ h (place_val_zero V)
  have h1 : S.card ≤ (G.map (evalRingHom 0)).roots.toFinset.card := by
    rw [← Finset.card_image_of_injOn hc]
    refine Finset.card_le_card fun a ha => ?_
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 ha
    exact Multiset.mem_toFinset.2 ((mem_roots g2).2 (hr V hV))
  have h2 := Multiset.toFinset_card_le (G.map (evalRingHom 0)).roots
  have h3 := card_roots' (G.map (evalRingHom 0))
  have h4 : (G.map (evalRingHom 0)).natDegree ≤ G.natDegree := natDegree_map_le
  have h5 := minpoly.natDegree_le (A := k⟮u⟯) y
  have h6 : k⟮u⟯⟮y⟯ = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq _ y).2 (by omega)
  have h7 : (G.map (evalRingHom 0)).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.1 (by omega)
  refine ⟨u, y, hv Z hZ, hcZ ▸ hyv Z hZ, hu0, fun f => exists_mul_aevalAeval_eq_of_mem_adjoin_pair ?_, G, g1, fun h => ?_⟩
  · rw [← IntermediateField.adjoin_simple_adjoin_simple, h6]
    trivial
  · have h8 := Multiset.nodup_iff_count_le_one.1 h7 0
    rw [count_roots] at h8
    refine absurd ((one_lt_rootMultiplicity_iff_isRoot g2).2 ⟨hcZ ▸ hr Z hZ, ?_⟩) (not_lt.2 h8)
    rw [IsRoot, derivative_map, map_evalRingHom_eval, h]

end
end AbsoluteGrothendieck.CurvePlaceCharts
