import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.SuperspecialStep
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.HeckeBaseChange
section
noncomputable section
namespace MiddleDegreeVanishing

theorem finFib_holds : FinFib := fun O K _ _ _ _ n A c p hfin => finFib_core O K n A c p hfin

end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
open FullLocalisation LocalisedClassEvaluation
theorem wtCC_holds (Λ : Type) [CommRing Λ] : CorrespondenceOperatorWeights Λ := by
  intro κ _ _ X f c x m hW hfin μ hsupp hsum
  refine ⟨hsupp, ?_⟩
  rintro hx S hS h y z ⟨w, hw1, hw2⟩
  classical
  have sq1 := IsPullback.of_hasPullback c.c₂ x.1
  obtain ⟨φ1, hb⟩ := exists_isBC sq1 c.φ (DerivedArrowOver.u (pullback.fst c.c₂ x.1)) (DerivedArrowOver.cartesianArrow x.1 c.P) (DerivedArrowOver.cst_isCartesianOfDegree _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨τ1, hτ1⟩ := hb.wtTau c.τ
  obtain ⟨w', hw'⟩ := exists_isLocalisedClass_of_full (full_univ (Sp κ)) ((lo (le_pt x hx) (DerivedArrowOver.cartesianArrow x.1 c.P)).act w 0)
  have hwt := hW φ1 (DerivedArrowOver.cartesianArrow x.1 c.P) hb τ1 hτ1 0 w'
  have hT := eval_tau c x hx hw2 hw' τ1 hτ1
  have hfs : Finite {b : Sp κ ⟶ c.C // b ≫ c.c₂ = x.1} := hfin.to_subtype
  have := Fintype.ofFinite {b : Sp κ ⟶ c.C // b ≫ c.c₂ = x.1}
  have := Fintype.ofEquiv _ (baseChangeSectionEquiv sq1).symm
  let π : {b : Sp κ ⟶ c.C // b ≫ c.c₂ = x.1} → RationalPointOver₂ f := fun b => ⟨b.1 ≫ c.c₁, by
    rw [Category.assoc, c.ov, ← Category.assoc, b.2, x.2]⟩
  have hμ : ∀ x', μ x' = ∑ᶠ b : {b : {b : Sp κ ⟶ c.C // b ≫ c.c₂ = x.1} // π b = x'}, m b.1.1 := fun x' => by
    rw [hsum x']
    exact (finsum_comp_equiv (f := fun b : {z : Sp κ ⟶ c.C // z ≫ c.c₂ = x.1 ∧ z ≫ c.c₁ = x'.1} => m b.1)
      ({ toFun := fun b => ⟨b.1.1, b.1.2, congrArg Subtype.val b.2⟩
         invFun := fun b => ⟨⟨b.1, b.2.1⟩, Subtype.ext b.2.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : {b : {b : Sp κ ⟶ c.C // b ≫ c.c₂ = x.1} // π b = x'} ≃
        {z : Sp κ ⟶ c.C // z ≫ c.c₂ = x.1 ∧ z ≫ c.c₁ = x'.1})).symm
  refine Eq.trans ?_ (grpSum π (fun b => m b.1) (fun x' => evL (ClosedPair.cl S hS) x' y) μ hμ)
  refine isLocalisedClass_unique (full_univ (Sp κ)) hT ?_
  rw [hwt, finsum_eq_sum_of_fintype, ← (baseChangeSectionEquiv sq1).symm.sum_comp]
  have hs : ∀ b : {b : Sp κ ⟶ c.C // b ≫ c.c₂ = x.1}, ((baseChangeSectionEquiv sq1).symm b).1 ≫ pullback.fst c.c₂ x.1 = b.1 :=
    fun b => congrArg Subtype.val ((baseChangeSectionEquiv sq1).apply_symm_apply b)
  have hev : ∀ b : {b : Sp κ ⟶ c.C // b ≫ c.c₂ = x.1}, IsLocalisedClass (ClosedPair.univ (Sp κ))
      ((DerivedArrowOver.u ((baseChangeSectionEquiv sq1).symm b).1).act (φ1.act w' 0) 0) (evL (ClosedPair.cl S hS) (π b) y) := by
    intro b
    have ha := ((baseChangeSectionEquiv sq1).symm b).2
    have hβ : ((DerivedArrowOver.u ((baseChangeSectionEquiv sq1).symm b).1).comp φ1 (𝟙 _) 0 ha).comp (DerivedArrowOver.cartesianArrow x.1 c.P) x.1 0 =
        (DerivedArrowOver.u b.1).comp c.φ x.1 0 b.2 := by
      rw [DerivedArrowOver.comp_assoc _ φ1 _ ha hb.sq.w.symm (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0), hb.w,
        ← DerivedArrowOver.comp_assoc _ _ c.φ rfl rfl (by rw [hs b]; exact b.2) (add_zero 0) (add_zero 0) (add_zero 0), DerivedArrowOver.cst_comp]
      have key : ∀ (q : Sp κ ⟶ c.C) (e : q = b.1) (h1 : q ≫ c.c₂ = x.1),
          (DerivedArrowOver.u q).comp c.φ x.1 0 h1 = (DerivedArrowOver.u b.1).comp c.φ x.1 0 b.2 := by
        rintro _ rfl _; rfl
      exact key _ (hs b) _
    have h1 := eval_phi c x hx h hw1 hw' b.1 b.2 (π b).2 _ hβ
    have h2 : (DerivedArrowOver.u ((baseChangeSectionEquiv sq1).symm b).1).act (φ1.act w' 0) 0 =
        ((DerivedArrowOver.u ((baseChangeSectionEquiv sq1).symm b).1).comp φ1 (𝟙 _) 0 ha).act w' 0 :=
      DerivedArrowOver.act_act _ _ w' ha (zero_add 0) (zero_add 0) (add_zero 0)
    rw [h2]
    exact h1
  have hT' := isLocalisedClass_sum Finset.univ (fun b => m b.1)
    (fun b => (DerivedArrowOver.u ((baseChangeSectionEquiv sq1).symm b).1).act (φ1.act w' 0) 0) (fun b => evL (ClosedPair.cl S hS) (π b) y) hev
  refine (congrArg (fun t => IsLocalisedClass (ClosedPair.univ (Sp κ)) t _) (Finset.sum_congr rfl fun b _ => ?_)).mpr hT'
  exact congrArg (· • (DerivedArrowOver.u ((baseChangeSectionEquiv sq1).symm b).1).act (φ1.act w' 0) 0) (congrArg m (hs b))
theorem genLink_holds₂ {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] : GenLink Λ l :=
  genLink_holds finFib_holds (wtCC_holds Λ)
end MiddleDegreeVanishing
end
end
