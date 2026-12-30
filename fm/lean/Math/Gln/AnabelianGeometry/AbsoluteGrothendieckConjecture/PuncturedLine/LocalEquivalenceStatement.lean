import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup
open NumberField IsDedekindDomain AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.ConfigurationProductFibres (Big)
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat Val IsDegreeOrHalfDegree)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Pre0 IsCyclotomicMarking Dcl Imm)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase)
noncomputable section

def CurveQuotientField (p : ℕ) [Fact p.Prime] : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (x : Fin n → π.ker) (full : Prop), Continuous π → ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π x g full →
    ∃ (KK : Type) (_ : Field KK) (_ : Algebra (Qb p) KK) (ac : E →* RingAut KK), ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p π ⊥ x g ac
def LocalTheoremEquivalence (p : ℕ) [Fact p.Prime] : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    ProfiniteSurfaceGroupLocal.PreAll α β x → ProfiniteSurfaceGroupLocal.MkAll p π x →
    ((∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U ∧ ProfiniteSurfaceGroupLocal.HypW p π x U) ↔
      ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π x g True)
def OddPrimesDensityOne : Prop := ∃ P : Set (HeightOneSpectrum (𝓞 ℚ)), NumberField.Set.HasDirichletDensity P 1 ∧
    ∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ Imm v ℚ_[p] Padic.mulValuation ∧ Ideal.absNorm v.asIdeal = p
def PuncturedRationalLineHypotheses : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [Algebra (RatFunc ℚ) Ω] [IsScalarTower ℚ (RatFunc ℚ) Ω]
    [IsAlgClosure (RatFunc ℚ) Ω] (ι : Kb ℚ →+* Ω)
    (m : ℕ) (y : Fin (m + 2) → ℚ), 1 ≤ m → Function.Injective y → IsEmbeddingOverBase ℚ ι →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* AbsGaloisGroup₂ ℚ)
      (ε : ℕ+ → Kb ℚ) (x : Fin (m + 3) → E) (π : (Ω ≃ₐ[RatFunc ℚ] Ω) →* E) (e : ℕ)
      (P : Set (HeightOneSpectrum (𝓞 ℚ))) (d : Fin (m + 2) → Fin (m + 2) → Hat ℚ), IsMarkedUnramifiedLineGroup pr ε x y ι π ∧
      IsDegreeOrHalfDegree ℚ e ∧ Big e (m + 3) ∧ Eps ε ∧ Continuous pr ∧ Function.Surjective pr ∧ Pre0 pr.ker x ∧ IsCyclotomicMarking pr x ∧
      Dcl pr ε x d ∧ (∀ i j : Fin (m + 2), i < j → Val (d i j)) ∧ NumberField.Set.HasDirichletDensity P 1 ∧
      ∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra ℚ ℚ_[p]), ProLQuotientsDensityOne.IsAdmissibleDegreeOnePlace pr ε x v p

end
end AbsoluteGrothendieck.PuncturedLineGroup
