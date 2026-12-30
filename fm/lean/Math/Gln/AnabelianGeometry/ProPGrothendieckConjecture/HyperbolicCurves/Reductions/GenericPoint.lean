import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ThreePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
section
variable {K Ω Ω' : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra Ω Ω'] (P : Set ℕ) (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) (F : IntermediateField K Ω)
  (J : Ω →+* Ω') (M : IntermediateField F Ω') (D : Set (ValuationSubring M))
def IsGenericPuncture : Prop := L ≤ F ∧ (∀ x, IsAlgebraic K x → J x = algebraMap Ω Ω' x) ∧ M = adjoin F (J '' L) ∧ Algebra.trdeg F M = 1 ∧ Algebra.IsAlgebraic M Ω' ∧ D.Finite ∧
  ∀ V, IsPlaceTrivialOnConstants F V → (V.comap (algebraMap M Ω') ∈ D ↔ (V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap L Ω) ∈ C) ∨ ∀ f ∈ L, V.valuation (J f - algebraMap Ω Ω' f) < 1)
def LiftActsTrivially (s : Ω ≃+* Ω) : Prop := ∃ τ : Ω' ≃+* Ω', (∀ x, τ (algebraMap Ω Ω' x) = algebraMap Ω Ω' (s x)) ∧ (∀ f ∈ L, τ (J f) = J f) ∧ ActsTriviallyOnProGroup P M D τ
def Cn' (n : ℕ) : Prop := ∃ V : Fin n → ValuationSubring Ω, ∀ i, IsPlaceTrivialOnConstants K (V i) ∧ (V i).comap (algebraMap L Ω) ∈ C ∧ ∀ j, ∀ u ∈ ProPGrothendieck.Ge L, (V i).comap (u : Ω →+* Ω) = V j → i = j
def Og : Prop := ∃ S : Finset Ω, (∀ x ∈ S, IsAlgebraic K x) ∧ ∀ σ : Ω ≃ₐ[K] Ω, (∀ x ∈ S, σ x = x) → ∃ s : Ω ≃ₐ[F] Ω, ∀ x, IsAlgebraic K x → s x = σ x
end
def ForAllGenericPunctures (T : ∀ (_ : ℕ) (_ : Set ℕ) (K Ω Ω' : Type) [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra Ω Ω'] (L : IntermediateField K Ω) (_ : Set (ValuationSubring L)) (F : IntermediateField K Ω)
    (_ : Ω →+* Ω') (M : IntermediateField F Ω'), Set (ValuationSubring M) → Prop) : Prop :=
  AW' fun p P K Ω _ _ _ L C => P = {p} ∨ P = Set.univ → ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] F J M D, IsGenericPuncture L C F J M D → T p P K Ω Ω' L C F J M D
def U0 : Prop := AW' fun _ _ K Ω _ _ _ L C => ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (J : Ω →+* Ω'), ∀ F : IntermediateField K Ω, L ≤ F → ∃ M D, IsGenericPuncture L C F J M D
def U4 : Prop := ForAllGenericPunctures fun p P _ _ _ _ _ _ _ _ L C _ J M D => M.FG ∧ (∀ n, Cn' L C n → Cn' M D (n + 1)) ∧ (∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p}) ∧ NuS M D {p} ≠ NuS M ∅ {p} ∧
  ∃ r : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge L, Function.Surjective r ∧ (∀ u x, u.1 (J x) = J ((r u).1 x)) ∧ (NuS M D P).map r ≤ NuS L C P
def R1' : Prop := NodalCurveReduction.ForAllValuationResidueMaps fun K _ _ _ O _ => ∀ (M : NodalCurveReduction.CoordinatisedFunctionField K) (B : Finset K), M.IsEtaleOutside B → (∀ b ∈ B, b ∈ O ∧ ∀ b' ∈ B, O.valuation (b - b') < 1 → b = b') →
  ∃ R, (∀ R', NodalCurveReduction.IsGaussValuation₂ O M 0 1 R' ↔ R' = R) ∧ (∀ θ : M.F ≃+* M.F, θ M.x = M.x → (∀ a, ∃ b, θ (M.κ a) = M.κ b ∧ (a ∈ O ↔ b ∈ O) ∧ (a ∈ O → O.valuation (b - a) < 1)) → IsGalois (RatFunc K) M.F →
    ∃! γ : M.F ≃ₐ[RatFunc K] M.F, ∀ f ∈ R, R.valuation (θ f - γ f) < 1)
def U1 : Prop := ForAllGenericPunctures fun _ P K Ω _ _ _ _ _ _ L C F J M D => ∀ (V : ValuationSubring Ω) (s : ProPGrothendieck.Ge L), IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → LiftActsTrivially P L F J M D s.1
def U2 : Prop := ForAllGenericPunctures fun _ P _ _ _ _ _ _ _ _ L C F J M D => ∀ s : ProPGrothendieck.Ge L, LiftActsTrivially P L F J M D s.1 ↔ s ∈ NuS L C P
def CommutantOfInfiniteImageLinear : Prop := AW' fun p P K Ω _ _ _ L C => NuS L C {p} ≠ NuS L ∅ {p} → HasInfiniteOuterImage₂ P L C → ∀ τ : Ω ≃+* Ω, (∀ u : ProPGrothendieck.Ge L, ∃ v w : ProPGrothendieck.Ge L, (∀ x, v.1 (τ x) = τ (u.1 x) ∧ u.1 (τ x) = τ (w.1 x)) ∧ (v ∈ NuS L C P ↔ u ∈ NuS L C P)) →
  (∀ s : Ω ≃ₐ[L] Ω, ∃ t ∈ ProPGrothendieck.Ge L, ActsTriviallyOnProGroup P L C (t.toRingEquiv * (τ * s.toRingEquiv * τ⁻¹ * s.toRingEquiv⁻¹))) → ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ ActsTriviallyOnProGroup P L C (θ.toRingEquiv * τ)
def TrivialActionOnGenericPuncture : Prop := ForAllGenericPunctures fun _ P _ Ω _ _ _ _ _ _ L C F J M D => ∀ s : Ω ≃ₐ[L] Ω, ActsTriviallyOnProGroup P L C s → LiftActsTrivially P L F J M D s
def ExistsCentralizerField : Prop := AW' fun p P K Ω _ _ _ L C => ¬ HasInfiniteOuterImage₂ P L C → ∀ [Fact p.Prime], ∃ F : IntermediateField K Ω, L ≤ F ∧ IsGaloisOverSubPadic p F ∧ Og F ∧ ∀ s : Ω ≃ₐ[F] Ω, ActsTriviallyOnProGroup P L C s
def HB' : Prop := ∀ (P : Set ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (n : ℕ) (x y : Fin n → Q) (R : (Fin n → Q) → Prop),
  (∀ z, R z ↔ ∀ (G : Type) [Group G] [Finite G], (∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) → ∀ a : Fin n → G, ∃! t : Q →* G, IsLocallyConstant t ∧ t ∘ z = a) → R x → (Subgroup.closure (Set.range y)).topologicalClosure = ⊤ → R y
def GenericPunctureDegeneration : Prop := ForAllGenericPunctures fun _ P K Ω _ _ _ _ _ _ L C F J M D => Cn' L C 2 → ∀ t E, IsThreePointSet (K := K) t E → ∃ S : Finset Ω, (∀ x ∈ S, IsAlgebraic K x) ∧ ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ S, s x = x) → ActsTriviallyOnProGroup P L C s → LiftActsTrivially P L F J M D s →
  ∃ τ : Ω ≃ₐ[K⟮t⟯] Ω, (∀ x, IsAlgebraic K x → τ x = s x) ∧ ActsTriviallyOnProGroup P _ E τ.toRingEquiv
def TB' : Prop := ForAllGenericPunctures fun _ P K _ _ _ _ _ _ _ _ _ F J _ _ => Og F → ∀ t E, IsThreePointSet (K := K) t E → HasInfiniteOuterImage₂ P _ E → ∃ E', IsThreePointSet (K := F) (J t) E' ∧ HasInfiniteOuterImage₂ P _ E'
def GenericPointImplications : Prop := SubPadicGaloisFieldClass → TrivialCentraliserInfiniteImageUp → TrivialActionPreservesCusps → U0 ∧ U4 ∧ ExistsCentralizerField ∧ TB' ∧ (R1' → U1) ∧ (U4 → U1 → U2) ∧ (NPa → CommutantOfInfiniteImageLinear) ∧ (GroupInvariantUnderConstantChange → UB' → U0 → U4 → U2 → CommutantOfInfiniteImageLinear → TrivialActionOnGenericPuncture) ∧ (U4 → U2 → HB' → GenericPunctureDegeneration) ∧ (U0 → U4 → TrivialActionOnGenericPuncture → ExistsCentralizerField → GenericPunctureDegeneration → TB' → HyperbolicInfiniteImageOfTripod) ∧ (InfiniteImageOfUnitEquation → HyperbolicInfiniteImageOfTripod → NPn → N2)
end ProPGrothendieck.HyperbolicCurves
