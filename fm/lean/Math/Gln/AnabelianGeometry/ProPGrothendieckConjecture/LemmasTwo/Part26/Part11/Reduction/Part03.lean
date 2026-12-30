import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def MotivesOverCompactGroup (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop :=
  ∀ (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H), IsLocallyConstant ψ → (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹ ∧ ψ y = ψ x) →
  (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) → (∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ →
  ∃ (Δ : Type) (_ : Group Δ) (_ : TopologicalSpace Δ) (_ : IsTopologicalGroup Δ) (_ : CompactSpace Δ) (f : Δ →* Γ), Continuous f ∧ Function.Surjective f ∧ AbsoluteGenusZero.IsCutOutOfCurves (fun e => π (f e)) (η.comp f) (Subfield.closure (Set.range ψ))
def FinitelyGeneratedGroupWeights : Prop := ∀ (p : ℕ) [Fact p.Prime] (K κ P E I : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Finite I] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) (z : I → P),
  p ≠ 2 → IsGaloisExtensionByGroup j π → (∀ V : Subgroup P, IsClosed (V : Set P) → (∀ i, z i ∈ V) → ∀ y, y ∈ V) → LayerCohomologyFromCurves p j π → ∀ ι (N : Subgroup (E × padicAbsGaloisGroup p)) (k : N →* MulAut P), ↑N = MotivicMarkedExtensions.PairsOverPlace (p := p) π ι → (∀ z d, j (k z d) = z.1.1 * j d * z.1.1⁻¹) →
    SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (k ·) (·.1.2) Set.univ
def NoFiniteOrbit₂ : Prop := CurveAtEachPlace.Z.A0 fun p _ _ n _ _ P _ _ _ _ _ _ _ _ _ X => n = 0 → LayerCohomologyFromCurves p X.j.toMonoidHom X.π.toMonoidHom → ∀ z, (∀ᶠ e in nhds 1, ∃ q : P, e * X.j z * e⁻¹ ∈ (AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc (q * z * q⁻¹)).map X.j.toMonoidHom) → z = 1
def CurveAtPlace : Prop := CurveAtEachPlace.Z.A0 fun p _ _ n _ _ _ _ _ _ _ _ _ _ _ _ X => n = 0 → LayerCohomologyFromCurves p X.j.toMonoidHom X.π.toMonoidHom → MotivesOverCompactGroup p X.j.toMonoidHom X.π.toMonoidHom → ∀ ι, MotivicMarkedExtensions.G.TripodAuxCondition X ι → IsLocalCurveAction X ι (CuspGroups₄ X.S) id
def ForallExtensionWithCharacterClause (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E], (P →* E) → (E →* (κ ≃ₐ[K] κ)) → (((κ ≃ₐ[K] κ) →* ℤ_[p]ˣ) → Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (K κ P E : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] j π (a b : Fin g → P),
    p ≠ 2 → IsGaloisExtensionByGroup j π → 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) → LayerCohomologyFromCurves p j π → R p g K κ P E j π (ActsOnSecondHomologyBy₃ · j π a b)
def SecondUnramifiedConsequence : Prop := ForallExtensionWithCharacterClause fun q _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π _ => ∀ O, ∃ c, InertiaFixesClasses q j π O c
def MultiplierWeightStatement : Prop := ForallExtensionWithCharacterClause fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => ∃ μ, h μ ∧ MotivicMarkedExtensions.X.IsTrivialOrChiOnInertia μ
def MultiplierSizeStatement : Prop := ForallExtensionWithCharacterClause fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => ∀ μ, h μ → MotivicMarkedExtensions.X.DominatesAtConjugates μ
def LC : Prop := ForallExtensionWithCharacterClause fun p _ _ K κ P E _ _ _ _ _ _ _ _ j π h => h (cy p K κ) → IsMotivicExtension p j π → ∀ ι (N : Subgroup (E × padicAbsGaloisGroup p)) (k : N →* MulAut P), ↑N = MotivicMarkedExtensions.PairsOverPlace (p := p) π ι → (∀ z d, j (k z d) = z.1.1 * j d * z.1.1⁻¹) →
  MarkedSurfaceGroups.ActsAsOnCurve p k (·.1.2) Set.univ Set.univ {{1}}
def LA : Prop := ForallExtensionWithCharacterClause fun p _ g _ _ P _ _ _ _ _ _ _ _ _ j π _ => IsMotivicExtension p j π → ∀ ι, ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (M : IntermediateField (Qb p) Ω) (h : Ge M →* P), IsFunctionFieldOfGenus (Qb p) M g ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h ∧ Lo ι h j π
def WeightImplications : Prop := (CurveUnramifiedAlmostEverywhere → SecondUnramifiedConsequence) ∧ (FinitelyGeneratedGroupWeights → MultiplierWeightStatement) ∧ (MotivicMarkedExtensions.X.CompleteCurveWeights → MultiplierSizeStatement) ∧ (CurveAtPlace → FinitelyGeneratedGroupWeights → LC) ∧ (MultiplierWeightStatement → MultiplierSizeStatement → MotivicMarkedExtensions.X.EtaNormClaim → LC → LocalExtensionStatement → LA) ∧ (C1 → LA → SecondUnramifiedConsequence → InertiaActionStatement → G0 → NecessityAuxiliaryStatement → SurfaceGroupNumberFieldStatement)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
