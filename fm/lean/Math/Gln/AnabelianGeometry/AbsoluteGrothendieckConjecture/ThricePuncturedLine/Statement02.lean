import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Defs

namespace AbsoluteGrothendieck.ThricePuncturedLineNumberField
open NumberField IsDedekindDomain AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Eps Pre0 IsCyclotomicMarking Mark L0d Frm)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsMarkedMapWithInfinity IsLineGroupMarkedAtInfinity IsEmbeddingOverBase)
open AbsoluteGrothendieck.ProLQuotientsDensityOne (prT Same CofinalWeightConditions ThreeCuspCharactersOccur)
noncomputable section

def DegreeOnePlaceWeightConditions {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E)
    (v : HeightOneSpectrum (𝓞 k)) (p : ℕ) [Fact p.Prime] [Algebra k ℚ_[p]] : Prop :=
  p ≠ 2 ∧ Imm v ℚ_[p] Padic.mulValuation ∧ Ideal.absNorm v.asIdeal = p ∧
  ∃ (ι : Kb k →+* Qb p) (x' : Fin (m + 3) → (prT pr p ι).ker),
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) ∧
    Same pr x p ι x' ∧ CofinalWeightConditions pr p ι x' ∧ ∀ M : ℕ+, (M : ℕ) + 1 = p → ThreeCuspCharactersOccur pr ε x p ι M
def ZeroOnePoints (k : Type) [Field k] : Fin (0 + 2) → k := ![0, 1]

def UniformRootsOfUnityAtLeastThreeCusps : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K)
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ (⊥ : Subgroup E)),
    Eps ε → Mark pr x → Function.Injective y → L0d pr x K y ι ⊥ π →
    ∃ ε' : ℕ+ → Kb k, Eps ε' ∧ IsMarkedMapWithInfinity pr ε' x K y ∧ ∀ M : ℕ+, Frm pr ε x K ι ⊥ π M → ε' M = ε M
def LocalStepAtLeastThreeCusps (p : ℕ) [Fact p.Prime] : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (v : HeightOneSpectrum (𝓞 k)), Eps ε →
    Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x → DegreeOnePlaceWeightConditions pr ε x v p →
    ∃ (y : Fin (m + 2) → ℚ_[p]) (ε' : ℕ+ → Kb k), Function.Injective y ∧ Eps ε' ∧ IsMarkedMapWithInfinity pr ε' x ℚ_[p] y ∧
      ∀ M : ℕ+, (M : ℕ) + 1 = p → ε' M = ε M
def ThricePuncturedLineFromLocalConditions : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k)
    (x : Fin (0 + 3) → E) (P : Set (HeightOneSpectrum (𝓞 k))),
    Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra k ℚ_[p]), DegreeOnePlaceWeightConditions pr ε x v p) →
    ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → IsLineGroupMarkedAtInfinity l pr ε x (ZeroOnePoints k) ι
def DegreeOnePlaces : Prop := ∀ (k : Type) [Field k] [NumberField k],
    NumberField.Set.HasDirichletDensity {v : HeightOneSpectrum (𝓞 k) | ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra k ℚ_[p]),
      p ≠ 2 ∧ Imm v ℚ_[p] Padic.mulValuation ∧ Ideal.absNorm v.asIdeal = p} 1
def GlobalTheoremAlmostAllEmbeddings : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k)
    (x : Fin (0 + 3) → E) (S : Set (HeightOneSpectrum (𝓞 k))),
    Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x → S.Finite →
    (∀ (v : HeightOneSpectrum (𝓞 k)) (p : ℕ) [Fact p.Prime] [Algebra k ℚ_[p]], v ∉ S → p ≠ 2 →
      Imm v ℚ_[p] Padic.mulValuation → Ideal.absNorm v.asIdeal = p → DegreeOnePlaceWeightConditions pr ε x v p) →
    ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → IsLineGroupMarkedAtInfinity l pr ε x (ZeroOnePoints k) ι
def NumberFieldLineHypotheses : Prop := ∀ (k : Type) [Field k] [NumberField k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (m : ℕ) (y : Fin (m + 2) → k), Function.Injective y → IsEmbeddingOverBase k ι →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* AbsGaloisGroup₂ k)
      (ε : ℕ+ → Kb k) (x : Fin (m + 3) → E) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E)
      (P : Set (HeightOneSpectrum (𝓞 k))), PuncturedLineGroup.IsMarkedUnramifiedLineGroup pr ε x y ι π ∧
      Eps ε ∧ Continuous pr ∧ Function.Surjective pr ∧ Pre0 pr.ker x ∧ IsCyclotomicMarking pr x ∧
      NumberField.Set.HasDirichletDensity P 1 ∧
      (∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra k ℚ_[p]), ProLQuotientsDensityOne.IsAdmissibleDegreeOnePlace pr ε x v p ∧ DegreeOnePlaceWeightConditions pr ε x v p) ∧
      ∀ (v : HeightOneSpectrum (𝓞 k)) (p : ℕ) [Fact p.Prime] [Algebra k ℚ_[p]], p ≠ 2 →
        Imm v ℚ_[p] Padic.mulValuation → Ideal.absNorm v.asIdeal = p → DegreeOnePlaceWeightConditions pr ε x v p
def DegreeOnePlaceEmbedsPadic : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (p : ℕ) [Fact p.Prime],
    Ideal.absNorm v.asIdeal = p → (p : 𝓞 k) ∉ v.asIdeal ^ 2 →
    ∃ _ : Algebra k ℚ_[p], Imm v ℚ_[p] Padic.mulValuation

end
end AbsoluteGrothendieck.ThricePuncturedLineNumberField
