import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part03

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open Filter Topology Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
section
variable (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ))
def HasRelatedCurveAction (R : ∀ (_ : OpenSubgroup P) (_ : E) (V : Type) [AddCommGroup V] [Module ℂ_[p] V], End ℂ_[p] V → Prop) : Prop :=
  ∀ O : OpenSubgroup P, ∃ (Δ F : Type) (_ : Group Δ) (_ : TopologicalSpace Δ) (_ : Pf Δ) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (f : Δ →* E) (r : ℕ) (C : Fin r → IntermediateField κ F) (σ : Δ →* Equiv.Perm (Fin r))
    (a : Δ → Fin r → RingAut F) (ρ : Δ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)), Continuous f ∧ IsOpen (f.range : Set E) ∧ (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧
      ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π (f e)) (σ e) (a e) (ρ e) ∧ (∀ x : O, ∃ y : O, j y = f e * j x * (f e)⁻¹) ∧ R O (f e) _ (ρ e)
variable {p} in
def IsLayerAction {O : OpenSubgroup P} (e : E) {H : Submodule ℂ_[p] (O → ℂ_[p])} (η : End ℂ_[p] H) : Prop := ↑H = AbsoluteGenusZero.PadicComplexHoms p (∅ : Set O) ∧ ∀ l (x y : O), j y = e * j x * e⁻¹ → (η l).1 y = l.1 x
def Tq : Prop := HasRelatedCurveAction p j π fun O e _ _ _ ρ => ∀ H η, IsLayerAction j (O := O) e (H := H) η → η.trace _ _ = ρ.trace _ _
variable {p} in
def IsLayerEigenvalue (O : OpenSubgroup P) (e : E) (α : ℂ_[p]) : Prop := ∃ l ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set O), l ≠ 0 ∧ ∀ x y : O, j y = e * j x * e⁻¹ → l x = α * l y
def RootsSubsetRankDetEq : Prop := HasRelatedCurveAction p j π fun O e V _ _ ρ => (∀ α, IsLayerEigenvalue j O e α → ρ.HasEigenvalue α) ∧ ∀ H η, IsLayerAction j (O := O) e (H := H) η → finrank ℂ_[p] H = finrank ℂ_[p] V ∧ η.det = ρ.det
def HasWeightOneRootsAlmostEverywhere (R : E → ℂ_[p] → Prop) : Prop := ∀ T : Finset (RingAut κ), ∀ U ∈ 𝓝 (1 : E), ∃ c : Finset κ, ∀ A ≠ (⊤ : ValuationSubring κ), ↑c ⊆ (A : Set κ) → ∃ g : RingAut κ, ∃ q > (1 : ℕ), (∀ y ∈ A, A.valuation (g y - y ^ q) < 1) ∧
  (cyclotomicCharacter κ p g : ℤ_[p]) = q ∧ ∀ τ ∈ T, ∃ e ∈ U, (π e).toRingEquiv = τ * g * τ⁻¹ ∧ ∀ α, R e α → ∃ β : Qb p, α = β ∧ ∀ ι : Qb p →+* ℂ, ‖ι β‖ ^ 2 * q = 1
def AuxiliaryRootCondition : Prop := ∀ O, HasWeightOneRootsAlmostEverywhere p π (IsLayerEigenvalue j O)
def IsInertiaUnipotent : Prop := ∀ O, ∃ c : Finset κ, ∀ᶠ e in 𝓝 1, ∀ A : ValuationSubring κ, ↑c ⊆ (A : Set κ) → IsInertiaMap A (π e) → ∀ α : ℂ_[p], IsLayerEigenvalue j O e α → α = 1
def HasWeightsZeroOne₃ [IsTopologicalGroup E] : Prop := ∀ ι (N : Subgroup (E × padicAbsGaloisGroup p)) (k : N →* MulAut P), ↑N = MotivicMarkedExtensions.PairsOverPlace (p := p) π ι → (∀ z d, j (k z d) = z.1.1 * j d * z.1.1⁻¹) → SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (k ·) (·.1.2) Set.univ
end
def AA (R : ∀ (p : ℕ) [Fact p.Prime] (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E], (P →* E) → (E →* (κ ≃ₐ[K] κ)) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K κ P E : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] j π, p ≠ 2 → IsGaloisExtensionByGroup j π → R p K κ P E j π
def IsSurfaceGroupOfGenus (P : Type) [Group P] [TopologicalSpace P] [Pf P] (g : ℕ) : Prop := 2 ≤ g ∧ ∃ a b : Fin g → P, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P)
def IsProPSurfaceGroup₃ (p : ℕ) (P : Type) [Group P] [TopologicalSpace P] : Prop := (∀ O : OpenSubgroup P, ∃ e, O.toSubgroup.index = p ^ e) ∧ ∃ (g : ℕ) (a b : Fin g → P), IsProPSurfaceGroup p a b
def T3 : Prop := CurveAtEachPlace.Z.A0 fun p _ _ n _ _ _ _ _ _ _ _ _ _ _ _ X => n = 0 → Tq p X.j.toMonoidHom X.π.toMonoidHom → ∀ ι, MotivicMarkedExtensions.G.TripodAuxCondition X ι
def ForallPadicRepresentations (R : ∀ (p : ℕ) [Fact p.Prime] (K Ω Γ V : Type) [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ_[p] V], (Γ →* Ω ≃ₐ[K] Ω) → (Γ → End ℂ_[p] V) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Ω' Γ : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Group Γ] [TopologicalSpace Γ] [Pf Γ]
  (r : ℕ) (C : Fin (r + 1) → IntermediateField Ω Ω') (π : Γ →* Ω ≃ₐ[K] Ω) (σ : Γ →* Equiv.Perm (Fin (r + 1))) (a : Γ → Fin (r + 1) → RingAut Ω') (ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)), Continuous π →
  IsOpen (π.range : Set (Ω ≃ₐ[K] Ω)) → (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) → (∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e)) → R p K Ω Γ _ π ρ
def PairingAndCurveWeights : Prop := ForallPadicRepresentations fun p _ K Ω _ V _ _ _ _ _ _ _ π ρ => ∀ᶠ e in 𝓝 1, ∀ u, u = zC p (cy p K Ω (π e) : ℤ_[p]ˣ) → (ρ e).det ^ 2 * u ^ finrank ℂ_[p] V = 1 ∧ ∀ α, (ρ e).HasEigenvalue α → α ≠ 0 ∧ (∃ β : Qb p, α = β) ∧ (ρ e).HasEigenvalue (u * α)⁻¹
def P2 : Prop := ForallPadicRepresentations fun p _ _ _ _ _ _ _ _ _ _ _ _ π ρ => HasWeightOneRootsAlmostEverywhere p π fun e => (ρ e).HasEigenvalue
def SecondHomologyCyclotomicNearOne : Prop := AA fun p _ K κ P _ _ _ _ _ _ _ _ _ _ j π => RootsSubsetRankDetEq p j π → ∀ g (a b : Fin g → P), IsProPSurfaceGroup p a b → ∃ μ, ActsOnSecondHomologyBy₃ μ j π a b ∧ ∀ᶠ s in 𝓝 1, μ s = cy p K κ s
def ForAllLayerActionSettings (R : (_ _ _ _ _ : Prop) → Prop) : Prop := AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => (∃ g, IsSurfaceGroupOfGenus P g) ∨ IsProPSurfaceGroup₃ p P → R (Tq p j π) (RootsSubsetRankDetEq p j π) (AuxiliaryRootCondition p j π) (IsInertiaUnipotent p j π) (∀ O, ∃ c, InertiaFixesClasses p j π O c)
def LayerActionLemma1 : Prop := ForAllLayerActionSettings fun t e _ _ _ => t → e
def LayerActionLemma2 : Prop := ForAllLayerActionSettings fun _ e z u _ => e → z ∧ u
def LayerActionLemma3 : Prop := AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => ∀ g, IsSurfaceGroupOfGenus P g → Tq p j π → HasWeightsZeroOne₃ p j π
def NoMonodromyStatement : Prop := ForAllLayerActionSettings fun _ _ z u o => z → u → o
def NoInvariantClass : Prop := CurveAtEachPlace.Z.A0 fun p _ _ n _ _ P _ _ _ _ _ _ _ _ _ X => n = 0 → AuxiliaryRootCondition p X.j.toMonoidHom X.π.toMonoidHom → ∀ z, (∀ᶠ e in 𝓝 1, ∃ q : P, e * X.j z * e⁻¹ ∈ (AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc (q * z * q⁻¹)).map X.j.toMonoidHom) → z = 1
def LayerActionLemma4 : Prop := CurveAtEachPlace.Z.A0 fun p _ _ n _ _ _ _ _ _ _ _ _ _ _ _ X => n = 0 → AuxiliaryRootCondition p X.j.toMonoidHom X.π.toMonoidHom → M.MotivesOverCompactGroup p X.j.toMonoidHom X.π.toMonoidHom → ∀ ι, MotivicMarkedExtensions.G.TripodAuxCondition X ι → MotivicMarkedExtensions.IsLocalCurveAction X ι (MotivicMarkedExtensions.CuspGroups₄ X.S) id
def LA : Prop := AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => ∀ g, IsSurfaceGroupOfGenus P g → Tq p j π → IsMotivicExtension p j π → ∀ ι, ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (M : IntermediateField (Qb p) Ω) (h : Ge M →* P), IsFunctionFieldOfGenus (Qb p) M g ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h ∧ Lo ι h j π
def MonodromyFinalStatement : Prop := ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) →
  {p | ∃ _ : Fact (Nat.Prime p), Tq p j π ∧ IsMotivicExtension p j π}.Infinite → ∃ p, p.Prime ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π
def LayerActionLemma5 : Prop := (MarkedExtensions₂.WK → PairingAndCurveWeights → P2) ∧ (P2 → CurveUnramifiedAlmostEverywhere → LayerActionLemma2) ∧ (PairingAndCurveWeights → SecondHomologyCyclotomicNearOne) ∧ (LayerActionLemma1 → SecondHomologyCyclotomicNearOne → T3 → LayerActionLemma3) ∧ (LayerActionLemma4 → LayerActionLemma1 → LayerActionLemma2 → SecondHomologyCyclotomicNearOne → T3 → LayerActionLemma3 → LocalExtensionStatement → LA) ∧ (C1 → LA → LayerActionLemma1 → LayerActionLemma2 → NoMonodromyStatement → K.InertiaActionStatement → G0 → MonodromyFinalStatement)
end ProPGrothendieck.MonodromyTensorLemmas.E
