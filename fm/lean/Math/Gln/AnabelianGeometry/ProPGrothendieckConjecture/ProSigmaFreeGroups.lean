import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ThreePointStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField Polynomial ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)
def BelyiMapExists : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (S : Finset k), (∀ z ∈ S, IsAlgebraic ℚ z) → ∃ f g : ℚ[X], IsCoprime f g ∧
  (f.natDegree ≠ g.natDegree ∨ (f ≠ g ∧ f.leadingCoeff = g.leadingCoeff)) ∧
  ∀ z : k, z ∈ S ∨ aeval z (derivative f * g - f * derivative g) = 0 → aeval z (f * g * (f - g)) = 0
variable (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k Q F : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ)
def IsFreeProSigmaOfRank : Prop := p ≠ 2 ∧ p ∈ P ∧ (∃ a : Fin r → Q, FeS P a) ∧ ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P
def FreeLevelProPQuotients : Prop := IsFreeProSigmaOfRank p P Q r → ∀ (V : Subgroup Q) (q : V →* F), IsOpen (V : Set Q) → V.Normal → ProfiniteSurfaceGroupLocal.Up p V q → Fr p F (rk V r) ∧
  ∀ s : Q, (∀ u u' : V, (u' : Q) = s * u * s⁻¹ → q u' = q u) → s ∈ V
variable {k Q} in
def EveryFreeLevelHasCurve (T : BranchedGaloisCover k Q) : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] (V : Subgroup Q) (q : V →* F) T1 i, IsOpen (V : Set Q) → V.Normal → ProfiniteSurfaceGroupLocal.Up p V q → Quo T V q T1 i → ∃ K1, Sol T1 (rk V r) K1
variable {k Q} in
def IsLevelCurveTowerFamily (T : BranchedGaloisCover k Q) (Z : OpenNormalSubgroup Q → IntermediateField k T.KK) : Prop := Antitone Z ∧ ∀ V, (∀ d, ∀ z ∈ Z V, T.af d z ∈ Z V) ∧
  ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
    (q : V.toSubgroup →* F) (U : BranchedGaloisCover k F) (θ : U.KK →ₐ[k] T.KK), ProfiniteSurfaceGroupLocal.Up p V.toSubgroup q ∧ Max U (rk V.toSubgroup r) ∧ θ.fieldRange = Z V ∧
      ∀ v z, θ (U.af (q v) z) = T.af v (θ z)
def GaloisProSigmaFreeSolutionOfFamily : Prop := IsFreeProSigmaOfRank p P Q r → Nonempty (k →+* Qb p) → ∀ (T : BranchedGaloisCover k Q) Z, IsLevelCurveTowerFamily p r T Z → Sol T r (⨆ V, Z V)
def ProSigmaFreeSolutionUnique : Prop := IsFreeProSigmaOfRank p P Q r → Nonempty (k →+* Qb p) → ∀ (T : BranchedGaloisCover k Q) K1 K2, Sol T r K1 → Sol T r K2 → K1 = K2
def ProSigmaFreeQuotientCusps : Prop := IsFreeProSigmaOfRank p P Q r → ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
  [IsAlgClosed (algebraicClosure K Ω)] (L : IntermediateField K Ω) C (h : Ge L →* Q), Cv L C → Continuous h → Function.Surjective h → NuS L C P ≤ h.ker →
  Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, Rep L h T e → ((∃ D : Set (ValuationSubring L), D.Finite ∧ h.ker = NuS L D P) → Max T r) ∧
    ((h.ker.map (Ge L).subtype).Normal → Max T r → ∃ D : Set (ValuationSubring L), D.Finite ∧ h.ker = NuS L D P)
variable (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
def ProSigmaFreeFamilyExists : Prop := IsFreeProSigmaOfRank p P Q r → IsSubPadic p K → ∀ T : BranchedGaloisCover k Q, T.SmallAutomorphismsLiftToTowers p T K (Tr p) → EveryFreeLevelHasCurve p r T → ∃ Z, IsLevelCurveTowerFamily p r T Z
def FreeTowerSolutionExists : Prop := Fr p F r → FinitelyGeneratedFields.IsFinitelyGeneratedField K → ∀ T : BranchedGaloisCover k F, T.SmallAutomorphismsLiftToTowers p T K (Tr p) → ∃ K1, Sol T r K1
end ProPGrothendieck.ProSigmaFreeGroups
