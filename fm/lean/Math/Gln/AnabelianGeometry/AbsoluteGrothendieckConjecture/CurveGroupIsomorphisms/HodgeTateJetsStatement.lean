import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LocalEquivalenceStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.ExtensionStatements

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms
open NumberField IsDedekindDomain AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ConfigurationProductFibres (Big)
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat IsImageOfUnit Val IsDegreeOrHalfDegree)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Eps Pre0 IsCyclotomicMarking Dcl)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll IsOpenNormalInExtension Quo ListsCuspDoubleCosets Img HypW IsQuotE)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsLineGroupMarkedAtInfinity IsEmbeddingOverBase)
open AbsoluteGrothendieck.ProLQuotientsDensityOne (prT Same ThreeCuspCharactersOccur IsCyclotomicLevel IsAdmissibleDegreeOnePlace)
noncomputable section

section
variable (p : ℕ) [Fact p.Prime]
section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def HodgeTateJetHypothesesAt (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) (U : Subgroup π.ker) : Prop :=
  ∃ (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1) (_ : IsTopologicalGroup E1) (_ : CompactSpace E1)
    (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1) (π1 : E1 →* Γ1) (Q : EU →* E1)
    (q : U →* π1.ker) (n1 : ℕ) (y : Fin n1 → π1.ker) (cb : Fin n1 → Fin n)
    (tb : Fin n1 → π.ker) (ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ1 →* MulAut π1.ker), Quo p π U EU π1 Q q ∧ ListsCuspDoubleCosets x U cb tb ∧
    Img x q cb tb y ∧ ClosedSurfaceGroups.IsSectionConjOverInertia p π1 ρ ∧ openSubgroupHomologyHodgeTate p (ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ1) π1.ker ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π1 y
def CofinalHodgeTateJetHypotheses (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) : Prop :=
  ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, IsOpenNormalInExtension p π U ∧ HodgeTateJetHypothesesAt p π x U
end
def WeightConditionFromJets : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (U : Subgroup π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x → MkAll p π x →
    IsOpenNormalInExtension p π U → (HodgeTateJetHypothesesAt p π x U ↔ HypW p π x U)
def LocalTheoremJets : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x → MkAll p π x →
    CofinalHodgeTateJetHypotheses p π x → IsQuotE p π.ker.subtype π x g False
def LocalTheoremJetsEquivalence : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x → MkAll p π x →
    (CofinalHodgeTateJetHypotheses p π x ↔ IsQuotE p π.ker.subtype π x g True)
end

section
variable {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E)
def DegreeOnePlaceJetConditions (v : HeightOneSpectrum (𝓞 k)) (p : ℕ) [Fact p.Prime] [Algebra k ℚ_[p]] : Prop :=
  p ≠ 2 ∧ Imm v ℚ_[p] Padic.mulValuation ∧ Ideal.absNorm v.asIdeal = p ∧
  ∃ (ι : Kb k →+* Qb p) (x' : Fin (m + 3) → (prT pr p ι).ker),
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) ∧
    Same pr x p ι x' ∧ CofinalHodgeTateJetHypotheses p (prT pr p ι) x' ∧ ∀ M : ℕ+, IsCyclotomicLevel p M → ThreeCuspCharactersOccur pr ε x p ι M
end
def LocalStepJets (p : ℕ) [Fact p.Prime] : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k)
    (ε : ℕ+ → Kb k) (m : ℕ) (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (v : HeightOneSpectrum (𝓞 k)),
    Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x → (DegreeOnePlaceJetConditions pr ε x v p ↔ IsAdmissibleDegreeOnePlace pr ε x v p)
def GlobalTheoremJets : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (e : ℕ) (P : Set (HeightOneSpectrum (𝓞 k)))
    (d : Fin (m + 2) → Fin (m + 2) → Hat k),
    IsDegreeOrHalfDegree k e → Big e (m + 3) → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    Dcl pr ε x d → (∀ i j : Fin (m + 2), i < j → Val (d i j)) → NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra k ℚ_[p]), DegreeOnePlaceJetConditions pr ε x v p) →
    ∃ z : Fin (m + 2) → k, z 0 = 0 ∧ z 1 = 1 ∧ Function.Injective z ∧
      (∀ i j : Fin (m + 2), i < j → ∃ u : kˣ, (u : k) = z j - z i ∧ IsImageOfUnit (d i j) u) ∧
      ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → IsLineGroupMarkedAtInfinity l pr ε x z ι

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms
