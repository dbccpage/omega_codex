import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
def aLV : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {g : ℕ} (a b : Fin g → Q), SurfaceLevelProPQuotients p P Q F a b
def allProSigmaSurfaceSolutionUnique : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → Q), ProSigmaSurfaceSolutionUnique p P k Q a b
def allGaloisProSigmaSurfaceSolutionOfFamily : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (g : ℕ), GaloisProSigmaSurfaceSolutionOfFamily k Q (g := g)
def allProSigmaSurfaceFamilyExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → Q) (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], ProSigmaSurfaceFamilyExists p P k Q a b K
def allProSigmaSurfaceProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → Q) (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], ProSigmaSurfaceLevelsHaveCurves p P k Q a b K
def allProSigmaPrimeProperty : Prop := ∀ (p : ℕ) [Fact p.Prime], CuspInertiaPPartSurvives p
def ProSigmaQuotientTowers : Prop := ACv fun K Ω _ _ _ _ _ L C => ∀ (P : Set ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (h : Ge L →* G), Continuous h → Function.Surjective h → NuS L C P ≤ h.ker → (CompactSpace G ∧ TotallyDisconnectedSpace G ∧
    ∀ U : OpenNormalSubgroup G, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) ∧
  (∃ T e, Rep L h T e) ∧ ∀ T e, Rep L h T e → (fx (algebraicClosure K Ω) T.af ⊤).map e = CurvesBelowTowersStatements.GeometricFunctionField L ∧
    ((∀ (O : Place (algebraicClosure K Ω) T.KK) (d : G), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1) ↔ NuS L ∅ P ≤ h.ker)
def CompleteCurveProPGroup : Prop := ACv fun K Ω _ _ _ _ _ L _ => ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (g : ℕ), Nonempty (algebraicClosure K Ω →+* Qb p) →
  IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) g → 2 ≤ g → ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G)
    (a b : Fin g → G) (h : Ge L →* G), SfS P a b ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = NuS L ∅ P
def SurfaceProPQuotientExists : Prop := ForallProSigmaSurfaceQuotients fun p _ P K Ω Q _ _ _ L _ _ _ a b h => ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
  (_ : T2Space F) (q : Q →* F) (C : Set (ValuationSubring L)), Cv L C ∧ IsProPSurfaceGroup p (q ∘ a) (q ∘ b) ∧ IsStableUnramifiedProPQuotient L C p (q.comp h) ∧
    (∀ s u, ActsOnSecondHomologyBy₂ L p a b h s u ↔ ActsOnSecondHomologyBy₂ L p (q ∘ a) (q ∘ b) (q.comp h) s u) ∧
    ∀ (M : IntermediateField K Ω) (i : Ge M →* Q), Continuous i → Function.Surjective i → i.ker = NuS M ∅ P → Cv M ∅ → (q.comp i).ker = MaxProPUnramifiedKernel M ∅ p
def MemP : Prop := ∀ (q : ℕ) (P₀ : Set ℕ) (g₀ : ℕ), q.Prime → q ≠ 2 → q ∈ P₀ → 2 ≤ g₀ → ¬ ForallProSigmaSurfaceQuotients fun p _ P K Ω _ _ _ _ L _ _ g a b h =>
  p = q → P = P₀ → g = g₀ → ∀ ι, ¬ (Lc p ι ∧ IsSubPadic p K ∧ CoS L P h ∧ InertiaInfiniteOnSecondHomology L p a b h ι ∧ (2 ∉ P → ¬ h.ker ≤ NuS L ∅ P) ∧
    ∃ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∀ s ∈ U, ActsOnSecondHomologyBy₂ L p a b h s (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ))
def SurfaceExamplesOverNumberFields : Prop := ∀ (q : ℕ) (P₀ : Set ℕ) (g₀ : ℕ), q.Prime → q ≠ 2 → q ∈ P₀ → 2 ≤ g₀ → ¬ ForallProSigmaSurfaceQuotients fun p _ P K _ _ _ _ _ L _ _ g _ _ h =>
  p = q → P = P₀ → g = g₀ → ¬ ((∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧ (2 ∉ P → ¬ h.ker ≤ NuS L ∅ P))
def MemJ : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ), p ≠ 2 → ∃ (K Ω E : Type) (_ : Field K) (_ : CharZero K) (_ : Field Ω) (_ : Algebra K Ω)
  (_ : IsAlgClosed Ω) (L : IntermediateField K Ω) (_ : Algebra.IsAlgebraic L Ω) (C : Set (ValuationSubring L)) (_ : Group E) (_ : TopologicalSpace E)
  (_ : IsTopologicalGroup E) (_ : T2Space E) (j : (Ω ≃ₐ[L] Ω) →* E) (V : ValuationSubring Ω), IsSubPadic p K ∧ L.FG ∧ Algebra.trdeg K L = 1 ∧ C.Finite ∧
    Continuous j ∧ Function.Surjective j ∧ j.ker = (NuS L C P).map (Ge L).subtype ∧ (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) ∧
    IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap L Ω) ∈ C ∧ IsDiscreteValuationRing (V.comap (algebraMap L Ω))
end ProPGrothendieck.ProSigmaSurfaceGroups
