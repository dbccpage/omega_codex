import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E]
def IsCompleteCurveOuterAction {k κ : Type} [Field k] [Field κ] [Algebra k κ] (R : (κ ≃ₐ[k] κ) → (Q → Q) → Prop) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (M : IntermediateField k Ω) (θ : κ →ₐ[k] Ω) (h : Ge M →* Q),
    Cv M ∅ ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel M ∅ p ∧
    ∀ (s : Ω ≃ₐ[M] Ω) σ c, (∀ y, θ (σ y) = s (θ y)) → R σ c → ∃ q, ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → h v = q * c (h u) * q⁻¹
def IsCompleteCurveGroup₂ {k κ : Type} [Field k] [Field κ] [Algebra k κ] (π : E →* (κ ≃ₐ[k] κ)) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (M : IntermediateField k Ω) (θ : κ →ₐ[k] Ω) (i : (Ω ≃ₐ[M] Ω) →* E),
    Cv M ∅ ∧ Continuous i ∧ Function.Surjective i ∧ i.ker = (MaxProPUnramifiedKernel M ∅ p).map (Ge M).subtype ∧ ∀ s y, θ (π (i s) y) = s (θ y)
variable {K Ω : Type} [NormedField K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} (D : Set (ValuationSubring F))
  (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω))
def LiesOverPointOutsideDivisor (V : ValuationSubring Ω) : Prop := IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap F Ω) ∉ D
def FibreIsCompleteCurve (V : ValuationSubring Ω) : Prop := ∃ k : IntermediateField K (algebraicClosure K Ω), FiniteDimensional K k ∧
  IsCompleteCurveOuterAction p fun (σ : algebraicClosure K Ω ≃ₐ[k] algebraicClosure K Ω) c => ∃ e, (∀ y, π e y ∈ V ↔ y ∈ V) ∧ (∀ y, (σ y : Ω) = π e y) ∧ ∀ q, j (c q) = e * j q * e⁻¹
def CurveFibrePointsDense : Prop := ∀ f ∈ F, Transcendental K f → ∀ ε > 0, ∃ V, LiesOverPointOutsideDivisor D V ∧ FibreIsCompleteCurve p j π V ∧
  ∃ c : algebraicClosure K Ω, spectralNorm K _ c < ε ∧ V.valuation (f - c) < 1
def IsHodgeTateWeightsZeroOne (V : ValuationSubring Ω) : Prop := ∃ ι : algebraicClosure K Ω →+* ℂ_[p], (∀ c, ‖ι c‖ = spectralNorm K _ c) ∧
  ∀ (O : OpenSubgroup Q) (φ : O →* Multiplicative ℂ_[p]), Continuous φ → (fun u => (φ u).toAdd) ∈ Submodule.span ℂ_[p]
    {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ (w : ℕ) (U : OpenSubgroup E), w ≤ 1 ∧
      ∀ e ∈ U, (∀ y, π e y ∈ V ↔ y ∈ V) → ∀ σ : ℂ_[p] ≃+* ℂ_[p], Isometry σ → (∀ x y : algebraicClosure K Ω, (y : Ω) = π e x → ι y = σ (ι x)) →
        ∀ u v : O, j v = e * j u * e⁻¹ →
          ψ v = algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) ^ w * σ (ψ u)}
def HasNoFiniteCyclicOrbit [IsTopologicalGroup Q] : Prop := ∀ x : Q, x ≠ 1 → ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q,
  e * j x * e⁻¹ ∉ ((Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure).map j
variable {g : ℕ} (a b : Fin g → Q)
def ActsOnSecondHomologyByCharacter : Prop := ∀ (e : E) (c : Q → Q), (∀ x, j (c x) = e * j x * e⁻¹) → ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
  om p (c ∘ a) (c ∘ b) l m = (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) * om p a b l m
def HasOpenSymplecticImage : Prop := ∃ N : ℕ, ∀ u v : Fin g → Q,
  (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p u v l m = om p a b l m) →
  (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (u i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (v i / b i)).toAdd) →
  ∃ (e : E) (c : Q → Q), π e ∈ Ge F ∧ (∀ x, j (c x) = e * j x * e⁻¹) ∧
    ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (c (a i)) = l (u i) ∧ l (c (b i)) = l (v i)
end
def ForAllSurfaceExtensionsOverCurve (T : ∀ (_ _ : ℕ) (Q E : Type) [Group Q] [Group E], (Q →* E) → Subgroup E → (_ _ _ _ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    p ≠ 2 → Cv F D → IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ U, LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    T p g Q E j ((Ge F).comap π) (CurveFibrePointsDense p D j π) (∃ V, LiesOverPointOutsideDivisor D V ∧ FibreIsCompleteCurve p j π V) (∃ V, LiesOverPointOutsideDivisor D V ∧ IsHodgeTateWeightsZeroOne p j π V) (HasNoFiniteCyclicOrbit j) (ActsOnSecondHomologyByCharacter p j π a b) (HasOpenSymplecticImage p j π a b) (IsCompleteCurveGroup₂ p π)
def DenseFibresCriterion : Prop := ForAllSurfaceExtensionsOverCurve fun _ _ _ _ _ _ _ _ d _ _ _ _ _ c => d → c
def OneFibreCriterion : Prop := ForAllSurfaceExtensionsOverCurve fun _ _ _ _ _ _ _ _ _ o _ _ h _ c => h → o → c
def WeightsNoFiniteOrbitCriterion : Prop := ForAllSurfaceExtensionsOverCurve fun _ _ _ _ _ _ _ _ _ _ w n h _ c => h → w → n → c
def OpenImageCriterion : Prop := ForAllSurfaceExtensionsOverCurve fun _ _ _ _ _ _ _ _ _ _ _ _ h s c => h → s → c
def OpenImageImpliesWeights : Prop := ForAllSurfaceExtensionsOverCurve fun _ _ _ _ _ _ _ _ _ _ w n h s _ => h → s → w ∧ n
def FV : Prop := ForAllSurfaceExtensionsOverCurve fun _ _ _ _ _ _ _ _ d o w n h _ c => c → d ∧ o ∧ w ∧ n ∧ h
def NonInnerSurfaceExtensionExamples : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → ¬ ForAllSurfaceExtensionsOverCurve fun p g _ _ _ _ j G d o w n h _ _ => p = q → g = r → d → o → w → n → h → ∀ e ∈ G, ∃ u, ∀ y, e * j y * e⁻¹ = j (u * y * u⁻¹)
end ProPGrothendieck.SurfaceActionLimitTower
