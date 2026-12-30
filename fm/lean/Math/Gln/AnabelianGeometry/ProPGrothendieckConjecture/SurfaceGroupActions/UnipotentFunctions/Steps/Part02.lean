import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.PartialCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
theorem unipotentFunctions_MI_of_RP : FamiliesFromGenerators₂ → FamilyMinorsStatement := by
  intro _ p _ X σ n _ _ _ _ ρ0 _ τ _ ρ D D0 _ hr hd _ hsc hinn
  classical
  obtain ⟨o⟩ : Nonempty n := inferInstance
  obtain ⟨s, Z, hs, hZ⟩ := hinn
  obtain ⟨Z', hZ1, hZo⟩ : ∃ Z' : Matrix n n (PS p (σ ⊕ τ)),
      (∀ q, s • D q = Z' * ρ q - ρ q * Z') ∧ Z' o o = 0 := by
    refine ⟨Z - Matrix.scalar n (Z o o), fun q => ?_, ?_⟩
    · rw [hZ q, sub_mul, mul_sub,
        (Matrix.scalar_commute (Z o o) (fun r => Commute.all _ r) (ρ q)).eq]
      abel
    · rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, sub_self]
  have hS : ({J : τ →₀ ℕ | ∃ I, s (Finsupp.sumElim I J) ≠ 0 ∨
      ∃ k l, Z' k l (Finsupp.sumElim I J) ≠ 0} : Set (τ →₀ ℕ)).Nonempty := by
    obtain ⟨K, hK⟩ := Function.ne_iff.mp hs
    refine ⟨K.comapDomain Sum.inr Sum.inr_injective.injOn,
      Set.mem_ofPred_eq.mpr ⟨K.comapDomain Sum.inl Sum.inl_injective.injOn, Or.inl ?_⟩⟩
    rw [Finsupp.comapDomain_sumElim_comapDomain]
    exact hK
  obtain ⟨J, hJS, hJ⟩ := wellFounded_lt.has_min _ hS
  have hlow : ∀ J' < J, ∀ I, s (Finsupp.sumElim I J') = 0 ∧
      ∀ k l, Z' k l (Finsupp.sumElim I J') = 0 := by
    intro J' hJ' I
    by_contra hc
    refine hJ J' (Set.mem_ofPred_eq.mpr ⟨I, ?_⟩) hJ'
    by_contra hc'
    exact hc ⟨not_not.mp fun h1 => hc' (Or.inl h1), fun k l => not_not.mp fun h1 => hc' (Or.inr ⟨k, l, h1⟩)⟩
  have hsm : ∀ J' < J, ∀ I, s (Finsupp.sumElim I J') = 0 := fun J' h I => (hlow J' h I).1
  have hρ0 : ∀ q, (ρ q).map (partialCoeff 0) = ρ0 q := fun q =>
    Matrix.ext fun k l => MvPowerSeries.ext fun I => by
      show ρ q k l (Finsupp.sumElim I 0) = ρ0 q k l I
      rw [hr q k l I, mapDomain_inl_eq_sumElim]
  have hD0 : ∀ q, (D q).map (partialCoeff 0) = D0 q := fun q =>
    Matrix.ext fun k l => MvPowerSeries.ext fun I => by
      show D q k l (Finsupp.sumElim I 0) = D0 q k l I
      rw [hd q k l I, mapDomain_inl_eq_sumElim]
  have key : ∀ q, partialCoeff J s • D0 q = Z'.map (partialCoeff J) * ρ0 q - ρ0 q * Z'.map (partialCoeff J) := by
    intro q
    have hm := map_partialCoeff_matrix_mul J Z' (ρ q) (fun J' h I k l => (hlow J' h I).2 k l)
    have e := congrArg (partialCoeff J).mapMatrix (hZ1 q)
    simp only [map_sub, AddMonoidHom.mapMatrix_apply] at e
    rw [hm.1, hm.2, hρ0] at e
    rw [← e, ← hD0 q]
    exact Matrix.ext fun k l => (partialCoeff_mul_of_lower_eq_zero J s (D q k l) hsm).symm
  refine ⟨partialCoeff J s, Z'.map (partialCoeff J), fun h0 => ?_, key⟩
  have hc : ∀ q, Z'.map (partialCoeff J) * ρ0 q = ρ0 q * Z'.map (partialCoeff J) := fun q => by
    have := key q
    rw [h0, zero_smul] at this
    exact sub_eq_zero.mp this.symm
  obtain ⟨t, ht⟩ := hsc _ hc
  have ht0 : t = 0 := by
    have := congrFun (congrFun ht o) o
    rw [Matrix.map_apply, hZo, map_zero, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at this
    exact this.symm
  rw [ht0, map_zero] at ht
  obtain ⟨I, hI⟩ := hJS
  rcases hI with h | ⟨k, l, h⟩
  · exact h (congrFun h0 I)
  · exact h (congrFun (congrFun (congrFun ht k) l) I)
end ProPGrothendieck.SurfaceGroupOuterActions.K
