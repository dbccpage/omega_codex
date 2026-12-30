import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {K Ω : Type} [NormedField K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
  (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {R : Subalgebra K Ω} (m : Ideal (integralClosure R Ω))
def StabilisesPoint (s : Ω → Ω) : Prop := ∀ y z : integralClosure R Ω, z.1 = s y → (z ∈ m ↔ y ∈ m)
def IsPotentiallyCompleteCurveFibre : Prop := ∃ k : IntermediateField K (algebraicClosure K Ω), FiniteDimensional K k ∧
  IsCompleteCurveOuterAction p fun (σ : algebraicClosure K Ω ≃ₐ[k] algebraicClosure K Ω) c => ∃ e, StabilisesPoint m (π e) ∧ (∀ y, (σ y : Ω) = π e y) ∧ ∀ q, j (c q) = e * j q * e⁻¹
def HasHodgeTateWeightsZeroOne : Prop := ∃ ι : algebraicClosure K Ω →+* ℂ_[p], (∀ c, ‖ι c‖ = spectralNorm K _ c) ∧
  ∀ (O : OpenSubgroup Q) (φ : O →* Multiplicative ℂ_[p]), Continuous φ → (fun u => (φ u).toAdd) ∈ Submodule.span ℂ_[p]
    {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ (w : ℕ) (U : OpenSubgroup E), w ≤ 1 ∧
      ∀ e ∈ U, StabilisesPoint m (π e) → ∀ σ : ℂ_[p] ≃+* ℂ_[p], Isometry σ → (∀ x y : algebraicClosure K Ω, (y : Ω) = π e x → ι y = σ (ι x)) →
        ∀ u v : O, j v = e * j u * e⁻¹ →
          ψ v = algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) ^ w * σ (ψ u)}
end
def ForAllSurfaceExtensionsOverBase (T : ∀ (_ _ : ℕ) (_ : Cardinal) (Q E : Type) [Group Q] [Group E], (Q →* E) → Subgroup E → (_ _ _ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) (R : Subalgebra K Ω)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    p ≠ 2 → F = IntermediateField.adjoin K A → R = Algebra.adjoin K A → IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π →
    Function.Surjective π → π.ker = j.range →
    (∀ m : Ideal (integralClosure R Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    T p g (Algebra.trdeg K F) Q E j ((Ge F).comap π) (∃ m : Ideal (integralClosure R Ω), m.IsMaximal ∧ IsPotentiallyCompleteCurveFibre p j π m) (∃ m : Ideal (integralClosure R Ω), m.IsMaximal ∧ HasHodgeTateWeightsZeroOne p j π m) (HasNoFiniteCyclicOrbit j) (ActsOnSecondHomologyByCharacter p j π a b) (HasOpenSymplecticImage p j π a b) (IsCompleteCurveGroup₂ p π)
def OneFibreAnyDimensionCriterion : Prop := ForAllSurfaceExtensionsOverBase fun _ _ _ _ _ _ _ _ _ o _ _ _ _ c => o → c
def WeightsZeroOneNoFiniteOrbitCriterion : Prop := ForAllSurfaceExtensionsOverBase fun _ _ _ _ _ _ _ _ _ _ w n h _ c => h → w → n → c
def DL : Prop := ForAllSurfaceExtensionsOverBase fun _ _ _ _ _ _ _ _ _ _ _ _ h s c => h → s → c
def HypothesesJointlySatisfiable : Prop := ∀ q r d : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ForAllSurfaceExtensionsOverBase fun p g t _ _ _ _ _ _ o w n h s _ => p = q → g = r → t = d → o → w → n → h → ¬ s
end ProPGrothendieck.SurfaceActionLimitTower
