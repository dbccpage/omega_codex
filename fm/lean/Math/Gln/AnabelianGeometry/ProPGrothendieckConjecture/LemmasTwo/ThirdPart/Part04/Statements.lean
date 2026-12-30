import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Defs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function Module IntermediateField ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.MeasureValuedCocycles (Pf)
def ForallOrbitFibration (R : ∀ (G Y B : Type) [Group G] [TopologicalSpace G] [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y], (Y → B) → Set B → Prop) : Prop := ∀ (G Y B : Type) [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace B] [T2Space B] [MulAction G Y] [ContinuousSMul G Y] (π : Y → B) (U : Set B), Continuous π → Surjective π → (∀ y y', π y = π y' ↔ ∃ g : G, g • y = y') → (∀ (g : G) y, π y ∈ U → g • y = y → g = 1) → R G Y B π U
def QuotientByKernel : Prop := ForallOrbitFibration fun G Y _ _ _ _ _ _ _ _ => ∀ (H : Type) [Group H] [TopologicalSpace H] [Pf H] (ρ : G →* H), Continuous ρ → Surjective ρ → ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z) (_ : MulAction H Z) (_ : ContinuousSMul H Z) (q : Y → Z),
  Continuous q ∧ Surjective q ∧ ∀ y, (∀ g, q (g • y) = ρ g • q y) ∧ ∀ y', q y = q y' ↔ ∃ g ∈ ρ.ker, g • y = y'
def LiftsExist₂ : Prop := ForallOrbitFibration fun G Y B _ _ _ _ _ π U => ∀ (A : Type) [TopologicalSpace A], (∀ [PreconnectedSpace A] (s s' : A → Y), Continuous s → Continuous s' → π ∘ s = π ∘ s' → (∀ a, π (s a) ∈ U) → ∃ g : G, ∀ a, g • s a = s' a) ∧
  ∀ [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (f : A → B), Continuous f → (∀ a, f a ∈ U) → ∃ s, Continuous s ∧ π ∘ s = f
def OneLoopForEachPoint : Prop := ForallOrbitFibration fun G Y B _ _ _ _ _ π U => ∀ (i : ℂ → B) (S : Finset ℂ), Topology.IsOpenEmbedding i → U = i '' Sᶜ → ∀ y, ∃ g : S → G, (∀ a : S, ∃ z, π z = i a ∧ g a • z = z) ∧ ∀ h : G, JoinedIn (π ⁻¹' U) y (h • y) → h ∈ Subgroup.closure (Set.range g)
def ClassesExtendFromDenseGroup : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [Pf G] (D : Subgroup G) (O : OpenSubgroup G) (l : ℕ) [Fact l.Prime] (w : G → ℂ_[l]), D.FG → Dense (D : Set G) →
  (∀ (Q : Type) [Group Q] [Finite Q] (φ : D →* Q), ∃ t : G →* Q, IsLocallyConstant t ∧ ∀ d : D, t d = φ d) → (∀ x ∈ D ⊓ O, ∀ y ∈ D ⊓ O, w (x * y) = w x + w y) → ∃ v ∈ AbsoluteGenusZero.PadicComplexHoms l (∅ : Set O), ∀ x : O, x.1 ∈ D → v x = w x
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
def InertiaOverPoint (t : F) (a : k) (V : ValuationSubring F) : Set (F ≃ₐ[k⟮t⟯] F) := {s | IsPlaceTrivialOnConstants k V ∧ V.valuation (t - algebraMap k F a) < 1 ∧ ∀ x ∈ V, V.valuation (s x - x) < 1}
def PathJoinedEmbeddings (ι : k →+* ℂ) : (F → ℂ) → (F → ℂ) → Prop := JoinedIn {f | ∃ φ : F →+* ℂ, ⇑φ = f ∧ φ.comp (algebraMap k F) = ι}
end
def ForallComplexEmbeddedCurve (R : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], (k →+* ℂ) → Prop) : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Countable k] [Field F] [Algebra k F] [IsAlgClosed F] ι, R k F ι
def PuncturedLineGroupFree : Prop := ForallComplexEmbeddedCurve fun k F _ _ _ _ => ∀ (t : F) (S : Finset k), Transcendental k t → Algebra.IsAlgebraic k⟮t⟯ F → ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : Pf H) (ρ : (F ≃ₐ[k⟮t⟯] F) →* H) (x : S → H), Continuous ρ ∧ Surjective ρ ∧
  (∀ γ, ρ γ = 1 ↔ ∀ N : OpenNormalSubgroup _, (∀ a ∉ S, ∀ V, InertiaOverPoint t a V ⊆ N) → γ ∈ N) ∧ (∀ (Q : Type) [Group Q] [Finite Q] (ξ : S → Q), ∃! f : H →* Q, IsLocallyConstant f ∧ f ∘ x = ξ) ∧
    ∀ a ∈ S, ∃ V, ∃ y : H, ρ '' InertiaOverPoint t a V = closure (Subgroup.zpowers y)
def ComplexCurvesConnected : Prop := ForallComplexEmbeddedCurve fun k F _ _ _ ι => ∀ C : IntermediateField k F, Cv C ∅ → (∃ P : F → ℂ, PathJoinedEmbeddings ι P P) ∧ ∀ (P Q : F → ℂ) (U : OpenSubgroup (Ge C)), PathJoinedEmbeddings ι P P → PathJoinedEmbeddings ι Q Q → ∃ u ∈ U, PathJoinedEmbeddings ι Q (P ∘ u.1)
def ClassesTransferBetweenPrimes : Prop := ForallComplexEmbeddedCurve fun k F _ _ _ ι => ∀ (C : IntermediateField k F) (l m : ℕ) [Fact l.Prime] [Fact m.Prime] (μ : ℂ_[l] →+ ℂ_[m]), Cv C ∅ → ∀ v ∈ AbsoluteGenusZero.PadicComplexHoms l (MaxProPUnramifiedKernel C ∅ l : Set (Ge C)), ∃ w ∈ AbsoluteGenusZero.PadicComplexHoms m (MaxProPUnramifiedKernel C ∅ m : Set (Ge C)), ∀ P (u : Ge C), PathJoinedEmbeddings ι P (P ∘ u.1) → w u = μ (v u)
def L1 (p : ℕ) [Fact p.Prime] {K Ω Q E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (j : Q →* E) (π : E →* (Ω ≃ₐ[K] Ω)) : Prop :=
  ∀ (O : OpenSubgroup Q) (N : Subgroup E), (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField Ω Ω') (σ : N →* Equiv.Perm (Fin r)) (a : N → Fin r → RingAut Ω')
    (x : G.PrimeFreeCorrespondence C →₀ ℚ) (ε : _) (ρ : N → End ℂ_[p] (CurveHomProduct p C)) (T : Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (∅ : Set O)) →ₗ[ℂ_[p]] CurveHomProduct p C), (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ (∀ e, (∃ y : O, j y = e.1) → σ e i = i ∧ a e i z = z) ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧
    G.RealizesCorrespondenceSum x ε ∧ ε * ε = ε ∧ ε.range = T.range ∧ Injective T ∧ ∀ e : N, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e) ∧ Commute ε (ρ e) ∧ ∀ v w, (∀ x y : O, j y = e * j x * e.1⁻¹ → w.1 y = v.1 x) → T w = ρ e (T v)
def PrimeIndependenceStatement : Prop := T1.ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g n (a b : Fin g → P) (x : Fin n → P), AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b x → ∀ (p : ℕ) [Fact p.Prime], L1 p j π ↔ G.CorrespondenceCutsOutCohomology p j π
def A1 : Prop := T1.ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π ↔ L1 p j π)
def OfI : Prop := (QuotientByKernel → LiftsExist₂) ∧ (LiftsExist₂ → OneLoopForEachPoint) ∧ (QuotientByKernel → LiftsExist₂ → ComplexCurvesConnected) ∧ (QuotientByKernel → OneLoopForEachPoint → PuncturedLineGroupFree → ClassesExtendFromDenseGroup → ComplexCurvesConnected → ClassesTransferBetweenPrimes) ∧ (ClassesExtendFromDenseGroup → ComplexCurvesConnected → ClassesTransferBetweenPrimes → PrimeIndependenceStatement) ∧ (PrimeIndependenceStatement → G.A0 → A1)
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
