import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.MarkedCurve
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.ClosureOfMatches
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.NoCuspsDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.MatchingDefs

namespace PadicSections.G
open B HR MultiplicityOne₂ Fin1 FrattiniFrame

def FinH.IsCyclicCoverOfGenusZero {l n : ℕ} (C : Cv l) (lab : Fin n → HPlace C.k C.L) (io : C.L ≃ₐ[C.k] C.L) : Prop :=
  orderOf io = l ∧ IsGenus C.k (IntermediateField.fixedField (Subgroup.zpowers io)) 0 ∧ ∀ i x, io x ∈ (lab i).1 ↔ x ∈ (lab i).1
def FinH.TowerMapLiesOver {l : ℕ} (C : Cv l) {S : Set (HPlace C.k C.L)} (io : C.L ≃ₐ[C.k] C.L)
    (jt : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S) : Prop := ∀ y, jt (algebraMap _ _ y) = algebraMap _ _ (io y)
open FinH

def GenusTwoHyperelliptic : Prop := ∀ C : Cv 2, IsGenus C.k C.L 2 → ∃ io, IsCyclicCoverOfGenusZero C (Fin.elim0 : Fin 0 → _) io
def TorsionClassFromCurve : Prop :=
  ∀ (l n : ℕ) [Fact l.Prime] (C : Cv l) (lab : Fin n → HPlace C.k C.L), Function.Injective lab → twHypS (Set.range lab) → ∀ Q (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)), twFrob Q ph → (∀ i, CurveTraceFormula.phFix ph (lab i)) →
    (∀ s s', twIsConj ph s s' → s⁻¹ * s' ∈ frattiniSeries₂ _ l 3) → ∀ et : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* towerGaloisGroup₂ C.k C.L C.A l (Set.range lab),
    (∀ i W, CurveTraceFormula.lies W (lab i) → ∃ W', CurveTraceFormula.lies W' (lab i) ∧ (twStab W).map et.toMulEquiv.toMonoidHom = twStab W') →
    (∃ d, ∀ s s', twIsConj ph s s' → twIsConj ph (et s) (d * et s' * d⁻¹)) → (∃ d, ∀ s, (⇑et)^[l] s = d * s * d⁻¹) →
    ∃ (io : C.L ≃ₐ[C.k] C.L) (jt : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)), TowerMapLiesOver C io jt ∧ io ^ l = 1 ∧
      (∀ i x, io x ∈ (lab i).1 ↔ x ∈ (lab i).1) ∧ ∀ s, twIsConj jt s (et s)
def CurveMapFixedPlaces : Prop :=
  ∀ (l n : ℕ) [Fact l.Prime] (C : Cv l) (lab : Fin n → HPlace C.k C.L), Function.Injective lab → twHypS (Set.range lab) → ∀ g r : ℕ, IsGenus C.k C.L g → 2 ≤ g → (l - 1) * (r - 2) = 2 * g → ∀ io, IsCyclicCoverOfGenusZero C lab io →
    {V : HPlace C.k C.L | ∀ x, io x ∈ V.1 ↔ x ∈ V.1}.ncard = r ∧ (∃ jt : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab), TowerMapLiesOver C io jt) ∧
    (n < r → ∃ ta : RingAut (twT C.k C.L C.A l (Set.range lab)), TowerMapLiesOver C io ta ∧ ta ^ l = 1) ∧
    ∀ ta : RingAut (twT C.k C.L C.A l (Set.range lab)), TowerMapLiesOver C io ta → ta ^ l = 1 → ∃ (W : towerPlace C.k C.L C.A l (Set.range lab)) (y : HPlace C.k C.L),
      y ∉ Set.range lab ∧ CurveTraceFormula.lies W y ∧ (∀ x, io x ∈ y.1 ↔ x ∈ y.1) ∧ (∀ W', CurveTraceFormula.keeps ta 1 W' ↔ W' = W) ∧
      ∀ (ta' : RingAut (twT C.k C.L C.A l (Set.range lab))) W', TowerMapLiesOver C io ta' → CurveTraceFormula.lies W' y → CurveTraceFormula.keeps ta' 1 W' →
        ∃ d : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab), ∀ x, ta' (d x) = d (ta x)
def RationalQuotientBranchNumber : Prop :=
  ∀ (l n : ℕ) [Fact l.Prime] (C : Cv l) (lab : Fin n → HPlace C.k C.L), Function.Injective lab → twHypS (Set.range lab) → ∀ g : ℕ, IsGenus C.k C.L g → 2 ≤ g → ∀ io, IsCyclicCoverOfGenusZero C lab io → ∃ r, 3 ≤ r ∧ n ≤ r ∧ (l - 1) * (r - 2) = 2 * g
def TowerIsTowerOfLine : Prop :=
  ∀ (l n : ℕ) [Fact l.Prime] (C : Cv l) (lab : Fin n → HPlace C.k C.L), Function.Injective lab → twHypS (Set.range lab) → 3 ≤ n → ∀ io, IsCyclicCoverOfGenusZero C lab io → (∀ V : HPlace C.k C.L, (∀ x, io x ∈ V.1 ↔ x ∈ V.1) → V ∈ Set.range lab) →
    ∃ (b : Fin n → Option C.k) (Th : MarkedLineTower l b ≃+* twT C.k C.L C.A l (Set.range lab)) (x : C.L), PtNorm b ∧ Th (tM l b) = algebraMap _ _ x ∧
      (∀ a, Th (cM l b a) = algebraMap C.L _ (algebraMap C.k C.L a)) ∧
      IntermediateField.adjoin C.k {x} = IntermediateField.fixedField (Subgroup.zpowers io) ∧ (∀ i, GenusOneLevelSubgroup.ValIs (lab i) x (b i)) ∧
      ∀ Q (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)), twFrob Q ph → (∀ i, CurveTraceFormula.phFix ph (lab i)) →
        (∀ y y' : C.L, ph (algebraMap _ _ y) = algebraMap _ _ y' → ph (algebraMap _ _ (io y)) = algebraMap _ _ (io y')) →
        ph (algebraMap _ _ x) = algebraMap _ _ x ∧ ∀ i, (b i).map (fun a => a ^ Q) = b i
def GenusZeroQuotientCharacters : Prop :=
  ∀ (l n : ℕ) [Fact l.Prime] (C : Cv l) (lab : Fin n → HPlace C.k C.L), Function.Injective lab → twHypS (Set.range lab) →
    ∀ g : ℕ, IsGenus C.k C.L g → 2 ≤ g → ∀ io jt, io ^ l = 1 → TowerMapLiesOver C io jt →
    ∀ α : MulAut (towerGaloisGroup₂ C.k C.L C.A l (Set.range lab)), (∀ s, twIsConj jt s (α s)) →
    ((io ≠ 1 ∧ IsGenus C.k (IntermediateField.fixedField (Subgroup.zpowers io)) 0) ↔
      ∀ χ : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) →* Multiplicative (ZMod (l ^ 2)), IsOpen ((χ.ker : Subgroup (towerGaloisGroup₂ C.k C.L C.A l (Set.range lab))) : Set (towerGaloisGroup₂ C.k C.L C.A l (Set.range lab))) →
        (∀ i W, CurveTraceFormula.lies W (lab i) → twStab W ≤ χ.ker) → ∀ s, ∏ i ∈ Finset.range l, χ ((α ^ i) s) = 1)


namespace FinH
variable {K E₀ E : Type} [Field K] [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {n : ℕ}
def CyclicCoverHypotheses (l g₀ : ℕ) (S : Set (ValuationSubring K)) (π : E →* HE.GK K) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ InertiaInnerOutside π S ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
    ∃ g, HE.FrobAt g u ∧ ∃ (C : Cv l) (al : _) (ph : _) (e : E), π e = g ∧ IsGenus C.k C.L (g₀ : ℤ) ∧
      FrobeniusMarkingWitness π Fin.elim0 C ∅ Fin.elim0 (GenusZeroNumberField.nrm u) al ph e ∧ ∃ io, IsCyclicCoverOfGenusZero C (Fin.elim0 : Fin 0 → _) io
def IsOpenWithInertiaOffS (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) : Prop :=
  IsOpen (W : Set (HE.GK K)) ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ i, HE.InertAt i u → i ∈ W
def PuncturedAtFixedPointsOver (l g₀ : ℕ) (S : Set (ValuationSubring K)) (π₀ : E₀ →* HE.GK K) (W : Subgroup (HE.GK K)) (π : E →* HE.GK K)
    (c : Fin n → π.ker) (nu : π.ker →* MulAut π₀.ker) : Prop :=
  Continuous π ∧ π.range = W ∧ InertiaInnerOutside π S ∧ (∀ e : E, ∃ q, ∀ x, nu (MulAut.conjNormal e x) = q * nu x * q⁻¹) ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ g ∈ W, ∀ p D : ℕ, p.Prime → 1 ≤ D → HE.Fr p g u D →
    ∃ (C : Cv l) (lab : Fin n → HPlace C.k C.L) (al : _) (ph : _) (e : E) (al₀ : _) (ph₀ : _) (e₀ : E₀), π e = g ∧ π₀ e₀ = g ∧
      IsGenus C.k C.L (g₀ : ℤ) ∧ FrobeniusMarkingWitness π c C (Set.range lab) lab (p ^ D) al ph e ∧ (∃ io, IsCyclicCoverOfGenusZero C lab io) ∧
      FrobeniusMarkingWitness π₀ Fin.elim0 C ∅ Fin.elim0 (p ^ D) al₀ ph₀ e₀ ∧ (∀ s t, IsRes l s t → nu (al s) = MulAut.conj (al₀ t)) ∧
      ∀ a b : C.L, ph (algebraMap _ _ a) = algebraMap _ _ b → ph₀ (algebraMap _ _ a) = algebraMap _ _ b
def IvO (l g₀ : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (ga : π.ker ≃ₜ* π.ker) : Prop :=
  PreservesCuspGroups π π c c ga ∧ (∀ g, ActsInnerModFrattini l 3 π g → MatchesOuterAction π π ga g) ∧ ∀ (C : Cv l) lab Q al ph e, IsGenus C.k C.L (g₀ : ℤ) →
    FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e → ActsInnerModFrattini l 3 π (π e) →
    ∃ io jt, IsCyclicCoverOfGenusZero C lab io ∧ TowerMapLiesOver C io jt ∧ ∀ s s', twIsConj jt s s' → al s' = ga (al s)
def SxO (l g₀ : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (W' : Subgroup (HE.GK K)) (s : W' →* E) : Prop :=
  Continuous s ∧ (∀ g, π (s g) = g ∧ ActsInnerModFrattini l 3 π g) ∧ (∀ e, (∀ x ∈ π.ker, e * x = x * e) → ∃ g, s g = e) ∧
  ∀ (C : Cv l) lab Q al ph g, IsGenus C.k C.L (g₀ : ℤ) → FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph (s g) →
    ∃ y, y ∉ Set.range lab ∧ (∃ io, IsCyclicCoverOfGenusZero C (Fin.snoc lab y : Fin (n + 1) → _) io) ∧ ∃ V, CurveTraceFormula.lies V y ∧ CurveTraceFormula.keeps ph 1 V
def IsIndexPrimeInGenusZeroKernel (l : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (π' : E₀ →* HE.GK K) (c' : Fin n → π'.ker) (j : π.ker →* π'.ker) : Prop :=
  Continuous j ∧ Function.Injective j ∧ j.range.Normal ∧ j.range.index = l ∧
  (∀ i, (GenusZeroNumberField.KernelMarkedClosure π.ker c i).map j = GenusZeroNumberField.KernelMarkedClosure π'.ker c' i ⊓ j.range ∧ c' i ∉ j.range) ∧
  (∀ e, ActsInnerModFrattini l 3 π (π e) → ∃ e', π' e' = π e ∧ ∀ x, j (MulAut.conjNormal e x) = MulAut.conjNormal e' (j x)) ∧
  ∀ z, (∀ x y, j y = z * j x * z⁻¹ → x⁻¹ * y ∈ frattiniSeries₂ π.ker l 3) → z ∈ j.range
end FinH

def CyclicCoverFiniteness : Prop :=
  ∀ (l g₀ : ℕ), l.Prime → 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)] (π : ∀ i, E i →* HE.GK K), (∀ i, CyclicCoverHypotheses l g₀ S (π i)) → ∃ i j, i ≠ j ∧ ∃ Ps : E i ≃ₜ* E j, ∀ e, π j (Ps e) = π i e
def GenusTwoFiniteness : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → Fin0.ContainsPlacesOverPrime 2 S →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)] (π : ∀ i, E i →* HE.GK K), (∀ i, GenusFrobeniusHypotheses 2 2 S (π i) (Fin.elim0 : Fin 0 → _)) → ∃ i j, i ≠ j ∧ ∃ Ps : E i ≃ₜ* E j, ∀ e, π j (Ps e) = π i e
def CyclicCoverFinitenessBase : Prop :=
  ∀ (l g₀ : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K), CyclicCoverHypotheses l g₀ S π → PuncturedAtFixedPointsOver l g₀ S π ⊤ π Fin.elim0 MulAut.conj
def CyclicCoverFirstStep : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E₀ : Type) [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀] [CompactSpace E₀] [T2Space E₀] [TotallyDisconnectedSpace E₀]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π₀ : E₀ →* HE.GK K) W (π : E →* HE.GK K) (c : Fin n → π.ker) nu, IsOpenWithInertiaOffS S W → PuncturedAtFixedPointsOver l g₀ S π₀ W π c nu → ∃ ga, IvO l g₀ π c ga
def CyclicCoverSecondStep : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E₀ : Type) [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀] [CompactSpace E₀] [T2Space E₀] [TotallyDisconnectedSpace E₀]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π₀ : E₀ →* HE.GK K) W (π : E →* HE.GK K) (c : Fin n → π.ker) nu, IsOpenWithInertiaOffS S W → PuncturedAtFixedPointsOver l g₀ S π₀ W π c nu → ∀ ga, IvO l g₀ π c ga → ∀ r, (l - 1) * (r - 2) = 2 * g₀ → n < r →
  ∀ W₃ : Subgroup (HE.GK K), (∀ g, g ∈ W₃ ↔ ActsInnerModFrattini l 3 π g) → ∃ W' s, IsOpenWithInertiaOffS S W' ∧ W'.relIndex W₃ ≤ r ∧ SxO l g₀ π c W' s
def LevelPullback : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E₀ : Type) [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀] [CompactSpace E₀] [T2Space E₀] [TotallyDisconnectedSpace E₀]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π₀ : E₀ →* HE.GK K) W (π : E →* HE.GK K) (c : Fin n → π.ker) nu, IsOpenWithInertiaOffS S W → PuncturedAtFixedPointsOver l g₀ S π₀ W π c nu → LevelStepAt n → ∀ W' s, IsOpenWithInertiaOffS S W' → SxO l g₀ π c W' s →
  ∃ (E₁ : Type) (_ : Group E₁) (_ : TopologicalSpace E₁) (_ : IsTopologicalGroup E₁) (_ : CompactSpace E₁) (_ : T2Space E₁)
    (_ : TotallyDisconnectedSpace E₁) (π₁ : E₁ →* HE.GK K) (c₁ : Fin (n + 1) → π₁.ker) (nu₁ : _), PuncturedAtFixedPointsOver l g₀ S π₀ W' π₁ c₁ nu₁
def UniformIndexBound : Prop :=
  ∀ (l g₀ n : ℕ), l.Prime → ∃ B : ℕ, ∀ (C : Cv l) (lab : Fin n → HPlace C.k C.L), IsGenus C.k C.L (g₀ : ℤ) →
    twHypS (Set.range lab) → (frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l (Set.range lab)) l 3).index ≤ B
def CyclicCoverThirdStep : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E₀ : Type) [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀] [CompactSpace E₀] [T2Space E₀] [TotallyDisconnectedSpace E₀]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π₀ : E₀ →* HE.GK K) W (π : E →* HE.GK K) (c : Fin n → π.ker) nu, IsOpenWithInertiaOffS S W → PuncturedAtFixedPointsOver l g₀ S π₀ W π c nu → (l - 1) * (n - 2) = 2 * g₀ → ∀ ga, IvO l g₀ π c ga →
  ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
    (_ : TotallyDisconnectedSpace E') (π' : E' →* HE.GK K) (c' : Fin n → π'.ker) (j : _), IsIndexPrimeInGenusZeroKernel l π c π' c' j ∧ Continuous π' ∧ GenusZeroNumberField.Keeps π' c' ∧
    InertiaInnerOutside π' S ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ g, ActsInnerModFrattini l 3 π g → ∀ p D : ℕ, p.Prime → 1 ≤ D →
      HE.Fr p g u D → ∃ (k : Type) (_ : Field k) (b : Fin n → Option k) (e : E'), IsAlgClosureOfPrimeField p k ∧ π' e = g ∧ F0 l π' c' k b (p ^ D) e
def CyclicCoverPairDescent : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (K : Type) [Field K] (E E' : Bool → Type) [∀ b, Group (E b)] [∀ b, TopologicalSpace (E b)]
    [∀ b, IsTopologicalGroup (E b)] [∀ b, CompactSpace (E b)] [∀ b, T2Space (E b)] [∀ b, Group (E' b)] [∀ b, TopologicalSpace (E' b)]
    [∀ b, IsTopologicalGroup (E' b)] [∀ b, T2Space (E' b)] (π : ∀ b, E b →* HE.GK K) (c : ∀ b, Fin n → (π b).ker)
    (π' : ∀ b, E' b →* HE.GK K) (c' : ∀ b, Fin n → (π' b).ker) (j : ∀ b, (π b).ker →* (π' b).ker),
    (∀ b, Continuous (π b) ∧ IsIndexPrimeInGenusZeroKernel l (π b) (c b) (π' b) (c' b) (j b)) → ∀ ga', PreservesCuspGroups (π' true) (π' false) (c' true) (c' false) ga' →
    (∀ z, z ∈ (j true).range ↔ ga' z ∈ (j false).range) → ∃ ga, PreservesCuspGroups (π true) (π false) (c true) (c false) ga ∧
      ∀ g, (∀ b, ActsInnerModFrattini l 3 (π b) g) → MatchesOuterAction (π' true) (π' false) ga' g → MatchesOuterAction (π true) (π false) ga g
def CyclicCoverFinitenessDescent : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E₀ : Type) [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀] [CompactSpace E₀] [T2Space E₀] [TotallyDisconnectedSpace E₀]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π₀ : E₀ →* HE.GK K) W (π : E →* HE.GK K) (c : Fin n → π.ker) nu, IsOpenWithInertiaOffS S W → PuncturedAtFixedPointsOver l g₀ S π₀ W π c nu → Continuous π₀ → Function.Surjective π₀ →
  ∀ (D₀ : Type) [Group D₀] [TopologicalSpace D₀] [IsTopologicalGroup D₀] [CompactSpace D₀] [T2Space D₀] [TotallyDisconnectedSpace D₀]
    (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
    (ρ₀ : D₀ →* HE.GK K) W' (ρ : D →* HE.GK K) (d : Fin n → ρ.ker) mu, PuncturedAtFixedPointsOver l g₀ S ρ₀ W' ρ d mu → Continuous ρ₀ →
  ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → H ≤ W ⊓ W' → ∀ ga, PreservesCuspGroups π ρ c d ga → (∀ g ∈ H, MatchesOuterAction π ρ ga g) →
    ∃ ga₀, ∀ g ∈ H, MatchesOuterAction π₀ ρ₀ ga₀ g
def CyclicCoverFirstStepReduction : Prop := (∀ n, M1LimAt n) → FrattiniRigidityAnyCusps → TorsionClassFromCurve → GenusZeroQuotientCharacters → CurveMapFixedPlaces → RationalQuotientBranchNumber → CyclicCoverFirstStep
def CyclicCoverSecondStepReduction : Prop := FrattiniRigidityAnyCusps → CurveMapFixedPlaces → CyclicCoverSecondStep
def CyclicCoverThirdStepReduction : Prop := FrattiniRigidityAnyCusps → CurveMapFixedPlaces → TowerIsTowerOfLine → CyclicCoverThirdStep
def FinCOf : Prop := (∀ n, LevelStepAt n) → CyclicCoverFinitenessBase → CyclicCoverFirstStep → CyclicCoverSecondStep → LevelPullback → UniformIndexBound → RationalQuotientBranchNumber → CyclicCoverThirdStep →
  CyclicCoverPairDescent → CyclicCoverFinitenessDescent → HermiteOpenSubgroupForIndexBound → GenusZeroFiniteOpenSubgroup → Fin1UpAt 0 → CyclicCoverFiniteness
def GenusTwoFinitenessOf : Prop := GenusTwoHyperelliptic → CyclicCoverFiniteness → GenusTwoFiniteness

end PadicSections.G
