import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E]
def IsCompleteCurveGroup {k κ Ω : Type} [Field k] [Field κ] [Algebra k κ] [Field Ω] [Algebra k Ω] (π : E →* (κ ≃ₐ[k] κ)) {M : IntermediateField k Ω} (θ : κ →ₐ[k] Ω) (i : (Ω ≃ₐ[M] Ω) →* E) : Prop :=
  Cv M ∅ ∧ Continuous i ∧ Function.Surjective i ∧ i.ker = (MaxProPUnramifiedKernel M ∅ p).map (Ge M).subtype ∧ ∀ s y, θ (π (i s) y) = s (θ y)
variable {F Ω Ω' : Type} [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω'] (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {M : IntermediateField F Ω'} (θ : Ω →ₐ[F] Ω') (i : (Ω' ≃ₐ[M] Ω') →* E)
def Gdr (V : ValuationSubring Ω) : Prop := ∃ (R : ValuationSubring Ω') (k Ω₀ : Type) (_ : Field k) (_ : Field Ω₀) (_ : Algebra k Ω₀) (_ : IsAlgClosed Ω₀) (r : R →+* Ω₀)
  (L : IntermediateField k Ω₀) (h : Ge L →* Q), (∀ a, θ a ∈ R ↔ a ∈ V) ∧ (∀ z, r z = 0 ↔ R.valuation z < 1) ∧ Function.Surjective r ∧
    (∀ y, y ∈ (algebraMap k Ω₀).range ↔ ∃ z : R, z.1 ∈ (algebraMap F Ω').range ∧ r z = y) ∧ (∀ y, y ∈ L ↔ ∃ z : R, z.1 ∈ M ∧ r z = y) ∧
    (∀ z ∈ M, ∃ f : F, R.valuation z = R.valuation (algebraMap F Ω' f)) ∧ Cv L ∅ ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel L ∅ p ∧
    (∀ s ∈ Ge M, (∀ z, s z ∈ R ↔ z ∈ R) → ∀ u : Ge L, (∀ z w : R, w.1 = s z → r w = u.1 (r z)) → j (h u) = i s) ∧
    ∀ e, (∀ y, π e y ∈ V ↔ y ∈ V) → ∃ s, i s = e ∧ ∀ z, s z ∈ R ↔ z ∈ R
end
def GG : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    p ≠ 2 → Cv F D → IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ U, LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    ∀ (Ω' : Type) [Field Ω'] [Algebra F Ω'] [IsAlgClosed Ω'] (M : IntermediateField F Ω') (θ : Ω →ₐ[F] Ω') (i : (Ω' ≃ₐ[M] Ω') →* E), IsCompleteCurveGroup p π θ i → ∀ V, LiesOverPointOutsideDivisor D V → Gdr p j π θ i V
def SubPadicCurveUniqueness : Prop := ∀ (p : ℕ) [Fact p.Prime] (k κ Ω Ω' E : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω']
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (π : E →* (κ ≃ₐ[k] κ)) (M : IntermediateField k Ω) (M' : IntermediateField k Ω') θ θ' (i : (Ω ≃ₐ[M] Ω) →* E) (i' : (Ω' ≃ₐ[M'] Ω') →* E),
  p ≠ 2 → IsSubPadic p k → (∃ x ∈ π.ker, ∃ y ∈ π.ker, x * y ≠ y * x) → IsCompleteCurveGroup p π θ i → IsCompleteCurveGroup p π θ' i' →
  ∃! f : M' ≃ₐ[k] M, ∃ φ : Ω' ≃ₐ[k] Ω, (∀ y, φ (θ' y) = θ y) ∧ (∀ z : M', φ z = f z) ∧ ∀ s t, (∀ x, φ (t x) = s (φ x)) → i' t = i s
end ProPGrothendieck.SurfaceActionLimitTower
