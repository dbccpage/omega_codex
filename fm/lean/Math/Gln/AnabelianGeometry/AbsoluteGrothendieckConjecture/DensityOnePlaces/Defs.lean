import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkAtInfinityStatements

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne
open NumberField IsDedekindDomain AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ConfigurationProductFibres (Big)
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat IsImageOfUnit Val IsDegreeOrHalfDegree)
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Eps Pre0 IsCyclotomicMarking Mark Dcl uu Line Good Gam prG Uab Tri IsGaloisFieldOverLine HasRegularEigenforms ContainsConstants L0d Frm)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsMarkedMapWithInfinity IsLineGroupMarkedAtInfinity IsEmbeddingOverBase EmbeddingDecompositionGroup Can CanI IsMarkedMap IsMarkedExtension₂ Iso IsPadicPower₂)
noncomputable section

section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (pr : E →* AbsGaloisGroup₂ k)
  (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E) (p : ℕ) [Fact p.Prime] (ι : Kb k →+* Qb p)
def prT : Gam pr p ι →* (⊤ : Subgroup (padicAbsGaloisGroup p)) := (prG pr p ι).codRestrict ⊤ fun _ => Subgroup.mem_top _
def Same (x' : Fin (m + 3) → (prT pr p ι).ker) : Prop :=
  ∀ c : Fin (m + 3), ((x' c : Gam pr p ι) : E × padicAbsGaloisGroup p).1 = x c
def CofinalWeightConditions (x' : Fin (m + 3) → (prT pr p ι).ker) : Prop := ∀ N : Subgroup (prT pr p ι).ker,
  IsOpen (N : Set (prT pr p ι).ker) → ∃ U ≤ N, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p (prT pr p ι) U ∧ ProfiniteSurfaceGroupLocal.HypW p (prT pr p ι) x' U
def ThreeCuspCharactersOccur (M : ℕ+) : Prop := ∀ l : E → ZMod M, Tri pr x M l → ∃ w : E → ℂ_[p], (∃ u ∈ Uab pr M, w u ≠ 0) ∧
  ContinuousOn w (Uab pr M : Set E) ∧ (∀ u ∈ Uab pr M, ∀ u' ∈ Uab pr M, w (u * u') = w u + w u') ∧
  (∃ W : Subgroup (Gam pr p ι), IsOpen (W : Set (Gam pr p ι)) ∧ ∀ g ∈ W, ∀ u ∈ Uab pr M,
    w ((g : E × padicAbsGaloisGroup p).1 * u * (g : E × padicAbsGaloisGroup p).1⁻¹) =
      chi p (g : E × padicAbsGaloisGroup p).2 * (g : E × padicAbsGaloisGroup p).2 • w u) ∧
  (∀ (c : Fin (m + 3)), ∀ f ∈ pr.ker, w (f * x c ^ (M : ℕ) * f⁻¹) = 0) ∧
  ∀ f ∈ pr.ker, ∀ u ∈ Uab pr M, w (f * u * f⁻¹) = algebraMap (Qb p) ℂ_[p] (ι (ε M)) ^ (l f).val * w u
end

def IsCyclotomicLevel (p : ℕ) (M : ℕ+) : Prop := (M : ℕ) + 1 = p ∨ ∃ a : ℕ, (M : ℕ) = p ^ a

section
variable {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E)
def IsAdmissibleDegreeOnePlace (v : HeightOneSpectrum (𝓞 k)) (p : ℕ) [Fact p.Prime] [Algebra k ℚ_[p]] : Prop :=
  p ≠ 2 ∧ Imm v ℚ_[p] Padic.mulValuation ∧ Ideal.absNorm v.asIdeal = p ∧
  ∃ (ι : Kb k →+* Qb p) (x' : Fin (m + 3) → (prT pr p ι).ker),
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) ∧
    Same pr x p ι x' ∧ CofinalWeightConditions pr p ι x' ∧ ∀ M : ℕ+, IsCyclotomicLevel p M → ThreeCuspCharactersOccur pr ε x p ι M
def IsMarkedLineOverExtension (p : ℕ) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K) : Prop := Function.Injective y ∧
  ∃ ε' : ℕ+ → Kb k, Eps ε' ∧ IsMarkedMapWithInfinity pr ε' x K y ∧ ∀ M : ℕ+, IsCyclotomicLevel p M → ε' M = ε M
end

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne
