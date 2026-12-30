import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.CoversOfLine.UnbranchedInertia

namespace AbsoluteGrothendieck.CurveGroupType.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup Polynomial
open AbsoluteGrothendieck.GenusZeroProLGluing (Out)
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsScalarTower (RatFunc k) M Ω] [IsGalois M Ω] [IsGalois (RatFunc k) Ω]
  [IsAlgClosed Ω] {m : ℕ} {y : Fin m → k} {D : Finset k} {S : Finset (Place k M)}

theorem ratFunc_X_sub_C_ne_zero₂ (a : k) : (RatFunc.X - RatFunc.C a : RatFunc k) ≠ 0 := by
  rw [← algebraMap_X_sub_C_ratFunc]
  exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a)

theorem exists_place_comap_of_centred_at {O : ValuationSubring Ω} {a : k} (h : LocalLinesDensityOne.IsPlaceOverPoint k O (algebraMap k Ω a)) :
    ∃ V : Place k M, O.comap (algebraMap M Ω) = V.1 := by
  refine ⟨⟨O.comap (algebraMap M Ω), fun c => ?_, fun e => ?_⟩, rfl⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact h.2.1 c
  · have h2 := h.2.2
    rw [ValuationSubring.mem_nonunits_iff, ← algebraMap_ratFunc_X_sub_C, valuation_lt_one_iff_inv_not_mem₃ O ((_root_.map_ne_zero _).2 (ratFunc_X_sub_C_ne_zero₂ a)), ← map_inv₀,
      IsScalarTower.algebraMap_apply (RatFunc k) M Ω, ← ValuationSubring.mem_comap, e] at h2
    exact h2 trivial

theorem isUniformizer_X_sub_C_of_liesOver {V : Place k (RatFunc k)} {a : k} (h : LiesOver V (X - C a)) :
    IsUnif V (RatFunc.X - RatFunc.C a) := by
  unfold LiesOver at h
  rw [algebraMap_X_sub_C_ratFunc] at h
  have h1 : V.1.valuation (RatFunc.X - RatFunc.C a) < 1 := h
  have h2 := (in_one_le_iff V (ratFunc_X_sub_C_ne_zero₂ a)).2 ⟨(V.1.valuation_le_one_iff _).1 h1.le, (valuation_lt_one_iff_inv_not_mem₃ V.1 (ratFunc_X_sub_C_ne_zero₂ a)).1 h1⟩
  exact isUnif_of_ord _ (in_zero (c := a) h2).1

theorem inertiaOutsidePoints_conj {δ : Ω ≃ₐ[RatFunc k] Ω} (h : Out k y δ) (g : Ω ≃ₐ[RatFunc k] Ω) : Out k y (g * δ * g⁻¹) := by
  obtain ⟨O, a, h1, h2, h3⟩ := h
  refine ⟨valuationSubringImage₃ g O, a, ⟨h1.1, fun c => ?_, ?_⟩, h2, mem_geometricGroup_ratFunc _, fun z => ?_⟩
  · rw [mem_valuationSubringImage, algEquiv_fixes_constant]
    exact h1.2.1 c
  · rw [ValuationSubring.mem_nonunits_iff]
    refine (comap_valuation_lt_one_iff₆ _ O _).2 ?_
    show O.valuation (g.symm _) < 1
    rw [map_sub, AlgEquiv.commutes, mem_geometricGroup_ratFunc g.symm a h1.1, ← ValuationSubring.mem_nonunits_iff]
    exact h1.2.2
  · show g.symm z ∈ O ↔ g.symm (g (δ (g.symm z))) ∈ O
    rw [AlgEquiv.symm_apply_apply]
    exact h3.2 _

theorem mem_and_exists_place_of_inertiaOutsidePoints (hl : IsBranchLocusOverLine D S) (hy : ∀ a : k, a ∈ D ↔ ∃ c : Fin m, y c = a) (H : Subgroup (Ω ≃ₐ[RatFunc k] Ω))
    (hH : IsOpen (H : Set (Ω ≃ₐ[RatFunc k] Ω))) (hM : ∀ γ : Ω ≃ₐ[M] Ω, γ.restrictScalars (RatFunc k) ∈ H)
    {δ : Ω ≃ₐ[RatFunc k] Ω} (h : Out k y δ) : δ ∈ H ∧ ∃ (V : Place k M) (O : ValuationSubring Ω), V ∉ S ∧
      O.comap (algebraMap M Ω) = V.1 ∧ stabilisesValuationRing O δ := by
  obtain ⟨O, a, h1, h2, h3⟩ := h
  obtain ⟨a, rfl⟩ := minpoly.degree_eq_one_iff.mp
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h1.1.isIntegral))
  have ha : a ∉ D := fun h => by
    obtain ⟨c, rfl⟩ := (hy a).1 h
    exact h2 c rfl
  obtain ⟨V, hV⟩ := exists_place_comap_of_centred_at (M := M) h1
  obtain ⟨V0, hV0⟩ := exists_place_comap_of_centred_at (M := RatFunc k) h1
  have l1 : LiesOver V (X - C a) := (liesOver_X_sub_C_iff_mem_nonunits hV a).2 h1.2.2
  refine ⟨mem_of_stabilises_of_unramified hV0 hV (isUniformizer_X_sub_C_of_liesOver ((liesOver_X_sub_C_iff_mem_nonunits hV0 a).2 h1.2.2)) (hl.2.2.1 a V ha l1) H hH hM h3.2, V, O, fun hS => ?_,
    hV, h3.2⟩
  rcases (hl.2.1 V).1 hS with h | ⟨a', h4, h5⟩
  · exact ClassGroupPTorsion.C.places_not_infty_of_liesOver V (monic_X_sub_C a) (irreducible_X_sub_C a) l1 h
  · have h6 := ClassGroupPTorsion.C.liesOver_unique_thm V (monic_X_sub_C a) (irreducible_X_sub_C a) (monic_X_sub_C a')
      (irreducible_X_sub_C a') l1 h5
    exact ha (C_injective (sub_right_injective h6) ▸ h4)

theorem inertiaOutsidePoints_restrictScalars (hl : IsBranchLocusOverLine D S) (hy : ∀ a : k, a ∈ D ↔ ∃ c : Fin m, y c = a) {V : Place k M} {O : ValuationSubring Ω}
    {γ : Ω ≃ₐ[M] Ω} (hV : V ∉ S) (h : Ine V O γ) : Out k y (γ.restrictScalars (RatFunc k)) := by
  have h1 : ¬ LiesOverInfty V := fun h1 => hV ((hl.2.1 V).2 (Or.inl h1))
  rw [ClassGroupPTorsion.C.liesOverInfty_iff_thm, not_not] at h1
  obtain ⟨p, p1, p2, p3⟩ := h1
  have hp : p = X - C (-p.coeff 0) := by
    rw [C_neg, sub_neg_eq_add]
    exact p1.eq_X_add_C (natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible k p2))
  rw [hp] at p3
  refine ⟨O, algebraMap k Ω (-p.coeff 0), ⟨isAlgebraic_algebraMap _, fun c => ?_, (liesOver_X_sub_C_iff_mem_nonunits h.1 _).1 p3⟩,
    fun c hc => hV ((hl.2.1 V).2 (Or.inr ⟨_, (hy _).2 ⟨c, ((algebraMap k Ω).injective hc).symm⟩, p3⟩)), mem_geometricGroup_ratFunc _, h.2⟩
  rw [IsScalarTower.algebraMap_apply k M Ω, ← ValuationSubring.mem_comap, h.1]
  exact V.2.1 c

end
end AbsoluteGrothendieck.CurveGroupType.Cv
