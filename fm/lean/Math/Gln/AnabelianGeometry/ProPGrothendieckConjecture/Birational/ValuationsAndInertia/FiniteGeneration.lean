import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Main

noncomputable section
namespace ProPGrothendieck.Birational₂
theorem fg_k (ts : TowerGivesGroupChain) (kg : FinitelyGeneratedSubnormalStatement) (p n : ℕ) [Fact p.Prime] (k L Ω : Type) [Field k] [CharZero k] [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (T : Finset (Ω ≃ₐ[L] Ω))
    (d : (Subgroup.closure (T : Set (Ω ≃ₐ[L] Ω))).topologicalClosure = ⊤) (c : ¬ IsAlgClosed L) (b : Ba p k) (t : IsGaloisOrFiniteTower k n L) : IsGaloisOrFiniteTower k 0 L ∧ IsEmpty (k ≃+* ℚ) := by
  classical
  obtain ⟨_, _, _, _, s⟩ := ts k L Ω n t
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  have : IsAlgClosure k Ω := ⟨this, Algebra.IsAlgebraic.trans k L Ω⟩
  let r : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[k] Ω) := AlgEquiv.restrictScalarsHom k
  have hr : Continuous r := MeasureValuedCocycles.continuous_restrictScalarsHom k L Ω
  let E := (IsScalarTower.toAlgHom k L Ω).fieldRange
  let e : L ≃ₐ[k] E := .ofInjectiveField (IsScalarTower.toAlgHom k L Ω)
  have u : E.fixingSubgroup = (Subgroup.closure ((T.image r : Finset _) : Set (Ω ≃ₐ[k] Ω))).topologicalClosure := by
    rw [Finset.coe_image, ← MonoidHom.map_closure]
    refine le_antisymm (fun g m => ?_) (Subgroup.topologicalClosure_minimal _ ?_ (InfiniteGalois.fixingSubgroup_isClosed E))
    · exact image_closure_subset_closure_image hr ⟨{ g with commutes' := fun x => (E.mem_fixingSubgroup_iff g).1 m _ ⟨x, rfl⟩ }, d.ge trivial, rfl⟩
    · rintro _ ⟨g, -, rfl⟩
      refine (E.mem_fixingSubgroup_iff _).2 ?_
      rintro _ ⟨x, rfl⟩
      exact g.commutes x
  rcases kg p k Ω b _ _ _ u s with z | ⟨i, q⟩
  · have : E = ⊤ := by rw [← InfiniteGalois.fixedField_fixingSubgroup E, z, IntermediateField.fixedField_bot]
    exact (c (IsAlgClosed.of_ringEquiv Ω L (RingEquiv.ofBijective (algebraMap L Ω) ⟨(algebraMap L Ω).injective, fun x => this.ge (show x ∈ ⊤ from trivial)⟩).symm)).elim
  · rw [← IntermediateField.finrank_eq_fixingSubgroup_index, ← e.toLinearEquiv.finrank_eq] at i
    exact ⟨⟨_, Module.finite_of_finrank_pos (Nat.pos_of_ne_zero i)⟩, q⟩
theorem fg_of (ts : TowerGivesGroupChain) (kg : FinitelyGeneratedSubnormalStatement) : FinitelyGeneratedGaloisTower := fun p n _ L Ω _ _ _ _ T d c =>
  ⟨fun t => (fg_k ts kg p n ℚ L Ω T d c (.inl ⟨.refl _⟩) t).2.false (.refl _), fun t => (fg_k ts kg p n ℚ_[p] L Ω T d c (.inr ⟨.refl _⟩) t).1⟩
end ProPGrothendieck.Birational₂
