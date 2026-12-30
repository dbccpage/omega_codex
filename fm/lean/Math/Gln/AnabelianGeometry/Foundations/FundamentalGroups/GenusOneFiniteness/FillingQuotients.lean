import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.MatchingDefs

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B HR GenusOneLevelSubgroup GenusOneFreeBasis MultiplicityOne₂ Fin1 FrattiniFrame
abbrev Fin1.FillingIndex (n : ℕ) : Type := {σ : Fin (min n 2) → Fin n // StrictMono σ ∧ ∀ j, j.1 = 0 → (σ j).1 = 0}
def Fin1.FillingQuotientPremises (l b : ℕ) {n n0 : ℕ} (sec : Fin n0 → Fin 2 → ZMod (l ^ b)) {K : Type} [Field K] (S : Set (ValuationSubring K))
    (H : Subgroup (HE.GK K)) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (E0 : FillingIndex n → Type) [∀ σ, Group (E0 σ)] [∀ σ, TopologicalSpace (E0 σ)] [∀ σ, IsTopologicalGroup (E0 σ)]
    (π0 : ∀ σ, E0 σ →* HE.GK K) (c0 : ∀ σ, Fin n0 → (π0 σ).ker) : Prop :=
  (∀ σ, Continuous (π0 σ) ∧ H ≤ (π0 σ).range ∧ GenusZeroNumberField.Keeps (π0 σ) (c0 σ) ∧ InertiaInnerOutside (π0 σ) S) ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ g ∈ H, ∀ p D : ℕ, p.Prime → 1 ≤ D → HE.Fr p g u D →
    ∃ (C : Cv l) (lab : Fin n → HPlace C.k C.L) (al : _) (ph : _) (e : E) (z : _), π e = g ∧ IsAlgClosureOfPrimeField p C.k ∧
      FrobeniusMarkingWitness π c C (Set.range lab) lab (p ^ D) al ph e ∧ FillingTriplesUnderPlace (l ^ b) C lab (p ^ D) ph z ∧ ∀ σ : FillingIndex n,
      (∀ a, ∃ s, LabelEquivalent l (min n 2) (l ^ b) a (sec s) ∧ z σ.1 a = z σ.1 (sec s)) ∧
      ∃ e0, π0 σ e0 = g ∧ F0 l (π0 σ) (c0 σ) C.k (z σ.1 ∘ sec) (p ^ D) e0
def FillingQuotientsOpenSubgroup : Prop :=
  ∀ (l n b n0 : ℕ), l.Prime → 1 ≤ n → baseN l ≤ l ^ b → ∀ sec : Fin n0 → Fin 2 → ZMod (l ^ b), IsLabelClassSection l (min n 2) (l ^ b) sec →
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), GenusFrobeniusHypotheses l 1 S π c → ∃ (E0 : FillingIndex n → Type) (_ : ∀ σ, Group (E0 σ))
    (_ : ∀ σ, TopologicalSpace (E0 σ)) (_ : ∀ σ, IsTopologicalGroup (E0 σ)) (_ : ∀ σ, CompactSpace (E0 σ)) (_ : ∀ σ, T2Space (E0 σ))
    (_ : ∀ σ, TotallyDisconnectedSpace (E0 σ)) (π0 : _) (c0 : _), FillingQuotientPremises l b sec S H π c E0 π0 c0
def TowerMapIsMatch : Prop :=
  ∀ (l n Q : ℕ), l.Prime → ∀ (G E E' : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group E']
    [TopologicalSpace E'] [IsTopologicalGroup E'] (π : E →* G) (π' : E' →* G) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
    (C C' : Cv l) lab lab' al al' ph ph' e e', FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e → FrobeniusMarkingWitness π' c' C' (Set.range lab') lab' Q al' ph' e' →
    π' e' = π e → ∀ (Th : twT C.k C.L C.A l (Set.range lab) ≃+* twT C'.k C'.L C'.A l (Set.range lab')) (th : C.L ≃+* C'.L) (si : C.k ≃+* C'.k),
    (∀ y, Th (algebraMap _ _ y) = algebraMap _ _ (th y)) → (∀ a, th (algebraMap _ _ a) = algebraMap _ _ (si a)) →
    (∀ i x, th x ∈ (lab' i).1 ↔ x ∈ (lab i).1) → (∀ y : C.L, Th (ph (algebraMap _ _ y)) = ph' (Th (algebraMap _ _ y))) →
    ∃ be, PreservesCuspGroups π π' c c' be ∧ MatchesOuterAction π π' be (π e)
def FillingQuotientsOpenSubgroupOf : Prop := GenusOneLayerWitness → (∀ n, 1 ≤ n → GenusOneOpenSubgroupExists n) → (∀ n, GenusZeroQuotient n) → FillingAnyGenus → GenusOneMatchingNumberField →
  HermiteOpenSubgroupForIndexBound → FillingQuotientsOpenSubgroup
def MatchedSubsequenceOfQuotients : Prop := FillingQuotientsOpenSubgroup → TowerMapIsMatch → GenusZeroFiniteOpenSubgroup → GenusOneMatchingTwoPrimes → LabelledCurveMatching → GenusOneMatchedSubsequence

end G
end PadicSections
