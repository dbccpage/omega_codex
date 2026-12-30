import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.StableField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.Lift

noncomputable section
namespace ProPGrothendieck
theorem descentToCountableConstants_of_second (hB : CurvesBelowTowersStatements.ConstantDescentSecondProperty) : CurvesBelowTowersStatements.AllDescentToCountableConstants := by
  classical
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ hS T T' R hT
  obtain ⟨x, A, hA, H⟩ := hB p k Q g a b hS T
  obtain ⟨x', A', hA', H'⟩ := hB p k Q g a b hS T'
  obtain ⟨K0, k0, _, _, h1, h2, h3, h4⟩ := countableConstantsDescent_holds p k K (A ∪ A') (hA.union hA')
  obtain ⟨T0, J, hJ, hτ⟩ := H k0 (Set.subset_union_left.trans h3)
  obtain ⟨T0', J', hJ', hτ'⟩ := H' k0 (Set.subset_union_right.trans h3)
  refine ⟨K0, k0, _, _, _, _, _, h1, h2, K0.subtype, k0.subtype, T0, T0', J, J', hJ, hJ', fun B B' => ?_⟩
  obtain ⟨c, hc⟩ := hT (insert x (B.image J)) (insert x' (B'.image J'))
  obtain ⟨c0, hc0⟩ := h4 c
  refine ⟨c0, fun σ0 h0 => ?_⟩
  obtain ⟨σ, hσ, hσ0⟩ := hc0 σ0 h0
  obtain ⟨τ, τ', κ, o, o', hR⟩ := hc σ hσ
  have key : ∀ (U : BranchedGaloisCover k Q) (U0 : BranchedGaloisCover k0 Q) (I : U0.KK →+* U.KK) (y : U.KK) (D : Finset U0.KK) (t : RingAut U.KK),
      U0.Ext k0.subtype U I → U.LiesOverWithActionFixing σ t κ (insert y (D.image I)) → ∀ t0 : RingAut U0.KK, (∀ z, I (t0 z) = t (I z)) →
      U0.LiesOverWithActionFixing σ0 t0 κ D := fun U U0 I y D t hI ho t0 h => by
    refine ⟨fun e => I.injective ?_, fun d z => I.injective ?_, fun z hz => I.injective ?_⟩
    · rw [h, hI.cst, hI.cst, ho.1]; exact congrArg _ (hσ0 e)
    · rw [h, hI.eqv, hI.eqv, ho.2.1, h]
    · rw [h]; exact ho.2.2 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))
  obtain ⟨τ0, e0⟩ := hτ τ σ0.toRingEquiv (o.2.2 _ (Finset.mem_insert_self _ _)) fun e => by rw [o.1, hσ0]; rfl
  obtain ⟨τ0', e0'⟩ := hτ' τ' σ0.toRingEquiv (o'.2.2 _ (Finset.mem_insert_self _ _)) fun e => by rw [o'.1, hσ0]; rfl
  refine ⟨τ0, τ0', κ, key T T0 J x B τ hJ o τ0 e0, key T' T0' J' x' B' τ' hJ' o' τ0' e0', ?_⟩
  rw [← CurvesBelowTowersStatements.chi_eq p k0.subtype σ0.toRingEquiv σ.toRingEquiv fun e => (hσ0 e).symm]
  exact hR
theorem descent_to_countable_constants : CurvesBelowTowersStatements.AllDescentToCountableConstants := descentToCountableConstants_of_second auxiliaryHypothesis₂
end ProPGrothendieck
