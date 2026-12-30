import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower NumberField Module
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable {p : ℕ} [Fact p.Prime] {K Ω Ω' Γ : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra Ω Ω'] [Group Γ] [TopologicalSpace Γ] {r : ℕ}
def IsFrobeniusPower₃ (N : ℕ) (g : Ω ≃ₐ[K] Ω) : Prop := ∃ (w : Ideal (𝓞 Ω)) (q : ℕ), w.IsMaximal ∧ (N : 𝓞 Ω) ∉ w ∧ 1 < q ∧ ∀ x, g • x - x ^ q ∈ w
def IsSmoothCurveAction₂ (C : Fin r → IntermediateField Ω Ω') (π : Γ → Ω → Ω) (ρ : Γ →* End ℂ_[p] (CurveHomProduct p C)) : Prop := ∃ (σ : Γ →* Equiv.Perm (Fin r)) (a : Γ → Fin r → RingAut Ω'),
  (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧ ∀ e, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e)
variable {P E : Type} [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) 0 r P E)
def HasAbelianLayersFromCurves : Prop := ∀ O : OpenSubgroup P, (∃ U : OpenSubgroup E, IsCompleteCurveQuotient p {x : O | x.1 ∈ ⋃₀ CuspidalInertiaGroups X.S} fun g c => ∃ e ∈ U, X.π e = g ∧ ∀ x, X.j (c x) = e * X.j x * e⁻¹) ∧
  HasRationalFrobeniusTraces p {x : O | x.1 ∈ ⋃₀ CuspidalInertiaGroups X.S} fun g c => ∃ e, X.π e = g ∧ ∀ x, X.j (c x) = e * X.j x * e⁻¹
end
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω Γ V : Type) [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ_[p] V],
    (Γ →* Ω ≃ₐ[K] Ω) → (Γ →* End ℂ_[p] V) → Set (End ℂ_[p] V) → Prop) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K Ω Ω' Γ : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Group Γ] [TopologicalSpace Γ] [Pf Γ]
    (r : ℕ) (C : Fin r → IntermediateField Ω Ω') (π : Γ →* Ω ≃ₐ[K] Ω) ρ, Continuous π → IsOpen (π.range : Set (Ω ≃ₐ[K] Ω)) → IsSmoothCurveAction₂ C (π ·) ρ → T p K Ω Γ (CurveHomProduct p C) π ρ (CurveCorrespondenceOperators p C)
variable (p : ℕ) [Fact p.Prime]
def RationalCorrespondenceTraces : Prop := AV (fun p _ _ _ _ V _ _ _ _ _ _ _ π ρ S => ∀ B ∈ S, ∃ N ≠ 0, ∀ e, IsFrobeniusPower₃ N (π e) → ∃ t : ℚ, (ρ e⁻¹ * B).trace ℂ_[p] V = t) p
def SemisimpleAndTateProperty : Prop := AV (fun p _ _ _ _ V _ _ _ _ _ _ _ _ ρ S => (∀ W : Submodule ℂ_[p] V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W') ∧
  ∀ B, (∀ e, Commute B (ρ e)) → B ∈ Submodule.span ℂ_[p] S) p
def CorrespondenceRingSmoothAction : Prop := AV (fun p _ _ _ _ V _ _ _ _ _ _ _ _ ρ S => FiniteDimensional ℂ_[p] V ∧ (∀ B, Continuous fun e => (ρ e * B).trace ℂ_[p] V) ∧ ∀ (Z : Subfield ℂ_[p]), ∀ B ∈ Submodule.span Z S,
  (∀ B' ∈ Submodule.span Z S, B * B' ∈ Submodule.span Z S) ∧ (∀ e, ρ e * B * ρ e⁻¹ ∈ Submodule.span Z S) ∧ IsOpen {e | Commute B (ρ e)}) p
def ProjectorCoefficientsInSubring : Prop := ∀ (Γ V H : Type) [Group Γ] [TopologicalSpace Γ] [Pf Γ] [AddCommGroup V] [Module ℂ_[p] V] [FiniteDimensional ℂ_[p] V] [AddCommGroup H] [Module ℂ_[p] H]
  (ρ : Γ →* End ℂ_[p] V) (η : Γ →* End ℂ_[p] H) (Z : Subfield ℂ_[p]) (A : Submodule Z (End ℂ_[p] V)) (𝓕 : Filter Γ) (S : V →ₗ[ℂ_[p]] H), (∀ s ∈ 𝓕, Dense s) → (∀ B, Continuous fun e => (ρ e * B).trace ℂ_[p] V) →
  (∀ B ∈ A, (∀ B' ∈ A, B * B' ∈ A) ∧ (∀ e, ρ e * B * ρ e⁻¹ ∈ A) ∧ IsOpen {e | Commute B (ρ e)} ∧ ∀ᶠ e in 𝓕, (ρ e * B).trace ℂ_[p] V ∈ Z) → (∀ᶠ e in 𝓕, (η e).trace ℂ_[p] H ∈ Z) →
  (∀ W : Submodule ℂ_[p] V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W') → (∀ B, (∀ e, Commute B (ρ e)) → B ∈ Submodule.span ℂ_[p] (A : Set (End ℂ_[p] V))) →
  Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ → S ≠ 0 → (∀ e, S ∘ₗ ρ e = η e ∘ₗ S) →
  ∃ ε ∈ A, ε * ε = ε ∧ ε ≠ 0 ∧ (∀ e, Commute ε (ρ e)) ∧ ε.range = ⨆ T ∈ {T : H →ₗ[ℂ_[p]] V | ∀ e, T ∘ₗ η e = ρ e ∘ₗ T}, T.range
def FrobeniusDensity₅ : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], ∀ N ≠ 0, Dense {g : Ω ≃ₐ[K] Ω | IsFrobeniusPower₃ N g}
def ForAllAbelianLayerModules (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω E H : Type) [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] [AddCommGroup H] [Module ℂ_[p] H] (Γ : Subgroup E),
    (E → Ω ≃ₐ[K] Ω) → (Γ →* End ℂ_[p] H) → Subfield ℂ_[p] → Prop) : Prop := ForAllGenusZeroExtensions fun p _ _ K Ω P E _ _ _ _ _ _ _ X => HasAbelianLayersFromCurves X →
  ∀ (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H), IsLocallyConstant ψ →
    (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, X.j y = e * X.j x * e⁻¹ ∧ ψ y = ψ x) →
    (∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspidalInertiaGroups X.S} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) →
    (∀ (e : Γ) (l : H) (x y : ψ.ker), X.j y.1 = e.1 * X.j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ → T p K Ω E H Γ X.π η (Subfield.closure (Set.range ψ))
def FrobeniusTracesOnLayerModule : Prop := ForAllAbelianLayerModules fun p _ _ _ E H _ _ _ _ _ _ _ Γ π η Z => IsOpen (Γ : Set E) ∧ ∃ N ≠ 0, ∀ e : Γ, IsFrobeniusPower₃ N (π e) → (η e⁻¹).trace ℂ_[p] H ∈ Z
def InductionOverConjugateCurves : Prop := ForAllAbelianLayerModules fun p _ _ Ω _ H _ _ _ _ _ _ _ Γ π η _ => ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField Ω Ω')
  (ρ : Γ →* End ℂ_[p] (CurveHomProduct p C)) (S : CurveHomProduct p C →ₗ[ℂ_[p]] H), IsSmoothCurveAction₂ C (fun e : Γ => π e) ρ ∧ S ≠ 0 ∧ ∀ e, S ∘ₗ ρ e = η e ∘ₗ S
def CurveAbelianLayers : Prop := ForAllGenusZeroExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ X => RationalCorrespondenceTraces p → IsHyperbolicCurveArithmeticGroup p {p} (CuspidalInertiaGroups X.S) X.j.toMonoidHom X.π.toMonoidHom → HasAbelianLayersFromCurves X
def OfA : Prop := (CorrespondenceRingSmoothAction p → F1 p → F2 p → SemisimpleAndTateProperty p) ∧ (FrobeniusTracesOnLayerModule → InductionOverConjugateCurves) ∧ (CorrespondenceRingSmoothAction p → ProjectorCoefficientsInSubring p → FrobeniusDensity₅ → FrobeniusTracesOnLayerModule → InductionOverConjugateCurves → SemisimpleAndTateProperty p → RationalCorrespondenceTraces p → MotivesOfAbelianLayers p) ∧ (CurveAbelianLayers → CurveAtPlaceOfCurve → GeometricExtensionMotivicLayers → RationalCorrespondenceTraces p → GenusZeroConditionsNecessary p)
end ProPGrothendieck.AbsoluteGenusZero
