import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.MarkedCurve
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.InvolutionSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.GenusZeroDatum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.Involution
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.FunctionFieldIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Orientation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B HR GenusOneLevelSubgroup GenusOneFreeBasis MultiplicityOne₂ Fin1 FrattiniFrame
namespace Fin1
variable {l n : ℕ} {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def W1 (π : E →* G) (c : Fin n → π.ker) (C : Cv l) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (al : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* π.ker) (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)) (e : E) : Prop :=
  IsGenus C.k C.L 1 ∧ FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e
def IsLabelledLayerTriple [Fact l.Prime] (π : E →* G) (c : Fin n → π.ker) (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) (b : ℕ) (C : Cv l) (lab : Fin n → HPlace C.k C.L)
    (al : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* π.ker) (W Ws : towerPlace C.k C.L C.A l (Set.range lab))
    (Tr : Tri C.k (kernelFixedField₂ ((laM l la b).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b))) : Prop :=
  IsLayerTriple lab ((laM l la b).comp al.toMulEquiv.toMonoidHom) W Ws Tr ∧
  (∀ h : 0 < n, (twStab W).map al.toMulEquiv.toMonoidHom = GenusZeroNumberField.KernelMarkedClosure π.ker c ⟨0, h⟩) ∧
  ∀ h : 1 < n, (twStab Ws).map al.toMulEquiv.toMonoidHom = GenusZeroNumberField.KernelMarkedClosure π.ker c ⟨1, h⟩
def F0 (l : ℕ) (π : E →* G) (c : Fin n → π.ker) (k : Type) [Field k] (b : Fin n → Option k) (Q : ℕ) (e : E) : Prop :=
  PtNorm b ∧ (∀ i, Option.map (fun x => x ^ Q) (b i) = b i) ∧ ∃ al : MarkedLineGaloisGroup l b ≃ₜ* π.ker, Mark π.ker c l b al ∧
    ∃ ph : MarkedLineTower l b ≃+* MarkedLineTower l b, FixesLineCoordinate l b ph ∧ ActsAsPowOnConstants l b Q ph ∧ Rel π.ker l b ph al e
def Inr (π : E →* G) (e : E) : Prop := ∃ f ∈ π.ker, ∀ x ∈ π.ker, e * x * e⁻¹ = f * x * f⁻¹
def IsAlgClosureOfPrimeField (p : ℕ) (k : Type) [Field k] : Prop := IsAlgClosed k ∧ CharP k p ∧ PadicSections.V.IsAlgebraicOverFiniteField k
def H1 (n : ℕ) (P : ∀ (l : ℕ) [Fact l.Prime] (G E : Type) [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* G), (Fin n → π.ker) → ∀ I : Type, (I → Cv l) → (π.ker →* Multiplicative (Fin 2 → ℤ_[l])) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* G), Continuous π → Function.Surjective π → ∀ (c : Fin n → π.ker) (I : Type) (C : I → Cv l),
    Dense {g | ∃ i lab Q al ph e, π e = g ∧ W1 π c (C i) lab Q al ph e} → ∀ la, IsAdicLabelling l c la → P l G E π c I C la
end Fin1
def GenusOneLayerWitness : Prop :=
  ∀ (l n : ℕ) [Fact l.Prime] (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* G)
    (c : Fin n → π.ker) (C : Cv l) lab Q al ph e, W1 π c C lab Q al ph e → (∃ la, IsAdicLabelling l c la) ∧
    ((n = 1 ∨ n = 2) → ∀ la, IsAdicLabelling l c la → ∀ b, baseN l ≤ l ^ b → ∃ W Ws Tr, IsLabelledLayerTriple π c la b C lab al W Ws Tr)
def GenusOneOpenSubgroupExists (n : ℕ) : Prop :=
  H1 n fun l _ _ E _ _ _ _ _ π c _ _ la => ∀ b, ∃ EM : Subgroup E, (∀ e, e ∈ EM ↔ KeepsCuspGroupClasses c (l ^ b) e) ∧
    IsOpen (EM : Set E) ∧ EM.index ≤ (n * (l ^ b) ^ 2).factorial ∧ (∀ e, Inr π e → ∃ f ∈ π.ker, f * e ∈ EM) ∧
    ∀ e ∈ EM, ∀ x : π.ker, laM l la b (MulAut.conjNormal e x) = laM l la b x
def GenusZeroQuotient (n : ℕ) : Prop :=
  H1 n fun l _ G E _ _ _ _ _ π c _ C la => (n = 1 ∨ n = 2) → ∀ b, baseN l ≤ l ^ b →
  ∀ (n0 : ℕ) (sec : Fin n0 → Fin 2 → ZMod (l ^ b)), IsLabelClassSection l n (l ^ b) sec →
  ∀ EM : Subgroup E, (∀ e, e ∈ EM ↔ KeepsCuspGroupClasses c (l ^ b) e) → ∃ (E0 : Type) (_ : Group E0) (_ : TopologicalSpace E0) (_ : IsTopologicalGroup E0) (_ : CompactSpace E0)
    (_ : T2Space E0) (_ : TotallyDisconnectedSpace E0) (q : EM →* E0) (π0 : E0 →* G) (c0 : Fin n0 → π0.ker),
    Continuous π0 ∧ Function.Surjective q ∧ π0.comp q = π.comp EM.subtype ∧ GenusZeroNumberField.Keeps π0 c0 ∧
    (∀ e : EM, Inr π (e : E) → Inr π0 (q e)) ∧ ∀ i lab Q al ph (e : EM), W1 π c (C i) lab Q al ph (e : E) →
      ∀ W Ws Tr, IsLabelledLayerTriple π c la b (C i) lab al W Ws Tr → F0 l π0 c0 (C i).k (Tr.z ∘ sec) Q (q e)
def FillingAnyGenus : Prop :=
  ∀ (l n m : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* G), Continuous π → ∀ c : Fin n → π.ker, GenusZeroNumberField.Keeps π c → ∀ σ : Fin m → Fin n, Function.Injective σ →
  ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E')
    (_ : T2Space E') (_ : TotallyDisconnectedSpace E') (q : E →* E') (π' : E' →* G) (c' : Fin m → π'.ker) (r : π.ker →* π'.ker),
    Continuous π' ∧ Function.Surjective q ∧ π'.comp q = π ∧ Function.Surjective r ∧ (∀ x, (r x : E') = q x) ∧
    (∀ j, c' j = r (c (σ j))) ∧ (∀ M e, KeepsCuspGroupClasses c M e → KeepsCuspGroupClasses c' M (q e)) ∧
    (∀ la, IsAdicLabelling l c la → ∃ la', IsAdicLabelling l c' la' ∧ ∀ x, la' (r x) = la x) ∧
    ∀ (C : Cv l) lab Q al ph e, FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e → twHypS (Set.range (lab ∘ σ)) →
      ∃ al' ph', FrobeniusMarkingWitness π' c' C (Set.range (lab ∘ σ)) (lab ∘ σ) Q al' ph' (q e) ∧ ∀ s s', IsRes l s s' → al' s' = r (al s)
def GenusOneMatchingNumberField : Prop :=
  ∀ (l g₀ n : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker), GenusFrobeniusHypotheses l g₀ S π c → ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
    ∃ (C : Cv l) (lab : Fin n → HPlace C.k C.L) (al : _), IsGenus C.k C.L (g₀ : ℤ) ∧ ∀ (p D : ℕ) (e : E), p.Prime → 1 ≤ D →
      HE.Fr p (π e) u D → IsAlgClosureOfPrimeField p C.k ∧ ∃ ph, FrobeniusMarkingWitness π c C (Set.range lab) lab (p ^ D) al ph e
def HermiteOpenSubgroupForIndexBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → ∀ B : ℕ, ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧
    ∀ H' : Subgroup (HE.GK K), IsOpen (H' : Set (HE.GK K)) → H'.index ≤ B → (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
      ∀ i, HE.InertAt i u → i ∈ H') → H ≤ H'
def GenusOneMatchingTopological : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (G : Type) [Group G] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* G) (c : Fin n → π.ker)
    (k k' : Type) [Field k] [Field k'] (si : k ≃+* k'), IsAlgClosed k → (l : k) ≠ 0 → ∀ b Q e, F0 l π c k b Q e →
    F0 l π c k' (fun i => (b i).map si) Q e
def GenusZeroFiniteOpenSubgroup : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalGroup (E i)] [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker), (∀ i, Continuous (π i) ∧ H ≤ (π i).range ∧ GenusZeroNumberField.Keeps (π i) (c i) ∧
      InertiaInnerOutside (π i) S ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ g ∈ H, ∀ p D : ℕ, p.Prime → 1 ≤ D → HE.Fr p g u D →
        ∃ (k : Type) (_ : Field k) (b : Fin n → Option k) (e : E i), IsAlgClosureOfPrimeField p k ∧ π i e = g ∧ F0 l (π i) (c i) k b (p ^ D) e) →
    ∃ i j, i ≠ j ∧ ∃ ga, PreservesCuspGroups (π i) (π j) (c i) (c j) ga ∧ ∀ g ∈ H, MatchesOuterAction (π i) (π j) ga g
def GenusOneMatchingTwoPrimes : Prop :=
  ∀ (l n p : ℕ), l.Prime → p.Prime → p ≠ l → 3 ≤ n → ∀ (G : Type) [Group G] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* G)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] (π' : E' →* G) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
    (k k' : Type) [Field k] [Field k'], IsAlgClosureOfPrimeField p k → IsAlgClosureOfPrimeField p k' → ∀ b b' e e', F0 l π c k b p e → F0 l π' c' k' b' p e' → π' e' = π e →
    ∀ ga, PreservesCuspGroups π π' c c' ga → MatchesOuterAction π π' ga (π e) → ∀ (si : k ≃+* k') i, b' i = (b i).map si
def Fin1.FillingTriplesUnderPlace {l n : ℕ} (M : ℕ) (C : Cv l) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab))
    (z : (Fin (min n 2) → Fin n) → (Fin 2 → ZMod M) → Option C.k) : Prop :=
  Function.Injective lab ∧ twFrob Q ph ∧ ∃ (lam : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) →* Multiplicative (Fin 2 → ZMod M))
    (W : towerPlace C.k C.L C.A l (Set.range lab)), (∀ s s', twIsConj ph s s' → lam s' = lam s) ∧ (∃ δ, lam δ = 1 ∧ CurveTraceFormula.keeps ph δ W) ∧
    ∀ σ : Fin (min n 2) → Fin n, StrictMono σ → (∀ j, j.1 = 0 → (σ j).1 = 0) → ∃ lam' W' Obj38 Tr,
      IsLayerTriple (A := C.A) (l := l) (lab ∘ σ) lam' W' Obj38 Tr ∧ (∀ s s', IsRes l s s' → lam' s' = lam s) ∧
      TowerRestriction.Above C.k C.L C.A l W W' ∧ Tr.z = z σ
def LabelledCurveMatching : Prop :=
  ∀ (l n b Q : ℕ), l.Prime → 1 ≤ n → baseN l ≤ l ^ b → ∀ (C C' : Cv l) (lab : Fin n → HPlace C.k C.L)
    (lab' : Fin n → HPlace C'.k C'.L) ph ph' z (si : C.k ≃+* C'.k), FillingTriplesUnderPlace (l ^ b) C lab Q ph z →
    FillingTriplesUnderPlace (l ^ b) C' lab' Q ph' (fun σ a => (z σ a).map si) →
  ∃ (Th : twT C.k C.L C.A l (Set.range lab) ≃+* twT C'.k C'.L C'.A l (Set.range lab')) (th : C.L ≃+* C'.L),
    (∀ y, Th (algebraMap _ _ y) = algebraMap _ _ (th y)) ∧ (∀ a, th (algebraMap _ _ a) = algebraMap _ _ (si a)) ∧
    (∀ i x, th x ∈ (lab' i).1 ↔ x ∈ (lab i).1) ∧ ∀ y : C.L, Th (ph (algebraMap _ _ y)) = ph' (Th (algebraMap _ _ y))
def GenusZeroFiniteOpenSubgroupOf : Prop := GenusZeroFiniteAllPrimes → GenusOneMatchingTopological → GenusZeroFiniteOpenSubgroup
def GenusOneMatchedSubsequenceOf : Prop := GenusOneLayerWitness → (∀ n, 1 ≤ n → GenusOneOpenSubgroupExists n) → (∀ n, GenusZeroQuotient n) → FillingAnyGenus → GenusOneMatchingNumberField → HermiteOpenSubgroupForIndexBound →
  GenusZeroFiniteOpenSubgroup → GenusOneMatchingTwoPrimes → LabelledCurveMatching → GenusOneMatchedSubsequence

end G
end PadicSections
