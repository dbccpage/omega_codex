import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Assembly.HodgeTateJetsTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Main

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.ConfigurationProductFibres (Big)
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat Val IsDegreeOrHalfDegree)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Pre0 IsCyclotomicMarking Dcl)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase)

def RationalLineJetHypotheses : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [Algebra (RatFunc ℚ) Ω] [IsScalarTower ℚ (RatFunc ℚ) Ω]
    [IsAlgClosure (RatFunc ℚ) Ω] (ι : Kb ℚ →+* Ω)
    (m : ℕ) (y : Fin (m + 2) → ℚ), 1 ≤ m → Function.Injective y → IsEmbeddingOverBase ℚ ι →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* AbsGaloisGroup₂ ℚ)
      (ε : ℕ+ → Kb ℚ) (x : Fin (m + 3) → E) (π : (Ω ≃ₐ[RatFunc ℚ] Ω) →* E) (e : ℕ)
      (P : Set (HeightOneSpectrum (𝓞 ℚ))) (d : Fin (m + 2) → Fin (m + 2) → Hat ℚ), PuncturedLineGroup.IsMarkedUnramifiedLineGroup pr ε x y ι π ∧
      IsDegreeOrHalfDegree ℚ e ∧ Big e (m + 3) ∧ Eps ε ∧ Continuous pr ∧ Function.Surjective pr ∧ Pre0 pr.ker x ∧ IsCyclotomicMarking pr x ∧
      Dcl pr ε x d ∧ (∀ i j : Fin (m + 2), i < j → Val (d i j)) ∧ NumberField.Set.HasDirichletDensity P 1 ∧
      ∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra ℚ ℚ_[p]), DegreeOnePlaceJetConditions pr ε x v p

theorem GermsToIsomorphisms.rationalLineJetHypotheses_of_localStepJets (hL : ∀ (p : ℕ) [Fact p.Prime], LocalStepJets p) : RationalLineJetHypotheses := by
  intro Ω _ _ _ _ _ ι m y hm hy hι
  obtain ⟨E, _, _, _, _, _, _, pr, ε, x, π, e, P, d, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
    PuncturedLineGroup.puncturedRationalLineHypotheses_holds Ω ι m y hm hy hι
  refine ⟨E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, pr, ε, x, π, e, P, d, a1, a2, a3, a4,
    a5, a6, a7, a8, a9, a10, a11, fun v hv => ?_⟩
  obtain ⟨p, _, _, h⟩ := a12 v hv
  exact ⟨p, inferInstance, inferInstance, (hL p ℚ E pr ε m x v a5 a6 a7 a8).2 h⟩

end AbsoluteGrothendieck.CurveGroupIsomorphisms
