import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceGluing.GroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.MarkingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.Statement02

namespace AbsoluteGrothendieck.AdicCharacterTraces
open NumberField IsDedekindDomain AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.ConfigurationProductFibres (Big)
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat IsImageOfUnit Val IsDegreeOrHalfDegree)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Geo Imm Eps Pre0 IsCyclotomicMarking Mark Dcl uu L0d Frm HasRegularEigenforms IsGaloisFieldOverLine Gam prG KilledByCharacters)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase EmbeddingDecompositionGroup Iso)
open AbsoluteGrothendieck.ProLQuotientsDensityOne (prT Same CofinalWeightConditions ThreeCuspCharactersOccur)
open AbsoluteGrothendieck.PuncturedLineGroup (MpA IsMarkedUnramifiedLineGroup FixesMaximalUnramifiedOutside)
open AbsoluteGrothendieck.ThricePuncturedLineNumberField (ZeroOnePoints)
noncomputable section

def PropI (l : ℕ) [Fact l.Prime] {k : Type} [Field k] [NumberField k] (ε : ℕ+ → Kb k) {m : ℕ} (z : Fin (m + 2) → k)
    {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω) : Prop :=
  ∀ (X : Type) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (pr : X →* AbsGaloisGroup₂ k) (x : Fin (m + 3) → pr.ker) (π : (Ω ≃ₐ[RatFunc k] Ω) →* X),
    Continuous pr → Function.Surjective pr → Pre0 pr.ker (fun c : Fin (m + 3) => (x c : X)) →
    IsCyclotomicMarking pr (fun c : Fin (m + 3) => (x c : X)) → IsMarkedUnramifiedLineGroup pr ε (fun c : Fin (m + 3) => (x c : X)) z ι π → ClassTracePreservingAutsInner l pr x

section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E)
omit [IsTopologicalGroup E] in
def HasMarkedLineMapOntoKernel (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra (RatFunc K) Ω) (_ : IsScalarTower K (RatFunc K) Ω)
    (_ : IsAlgClosure (RatFunc K) Ω) (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E), MpA pr ε x K y ι π
def IsGoodDegreeOnePlace [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (p : ℕ) [Fact p.Prime] [Algebra k ℚ_[p]] : Prop :=
  p ≠ 2 ∧ Imm v ℚ_[p] Padic.mulValuation ∧ Ideal.absNorm v.asIdeal = p ∧
  ∃ (ι : Kb k →+* Qb p) (x' : Fin (m + 3) → (prT pr p ι).ker),
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) ∧
    Same pr x p ι x' ∧ CofinalWeightConditions pr p ι x' ∧ ∀ M : ℕ+, ThreeCuspCharactersOccur pr ε x p ι M
end

def EigenbasisWeightCount (p : ℕ) [Fact p.Prime] : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (v : HeightOneSpectrum (𝓞 k)),
    Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x → IsGoodDegreeOnePlace pr ε x v p →
    ∃ y : Fin (m + 2) → ℚ_[p], Function.Injective y ∧ HasMarkedLineMapOntoKernel pr ε x ℚ_[p] y
def PuncturedLineGluing : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (P : Set (HeightOneSpectrum (𝓞 k))) (z : Fin (m + 2) → k),
    Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x → NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (w : Valuation K (WithZero (Multiplicative ℤ)))
      (y : Fin (m + 2) → K), Cardinal.mk K ≤ Cardinal.continuum ∧ Imm v K w ∧ Function.Injective y ∧
      HasMarkedLineMapOntoKernel pr ε x K y ∧ ∀ j : Fin (m + 2), uu y 0 j = algebraMap k K (z j)) →
    ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → PropI l ε z ι →
        ∃ π : (Ω ≃ₐ[RatFunc k] Ω) →* E, IsMarkedUnramifiedLineGroup pr ε x z ι π
def PuncturedLineFromLocalConditions : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (e : ℕ) (P : Set (HeightOneSpectrum (𝓞 k)))
    (d : Fin (m + 2) → Fin (m + 2) → Hat k), IsDegreeOrHalfDegree k e → Big e (m + 3) → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    Dcl pr ε x d → (∀ i j : Fin (m + 2), i < j → Val (d i j)) → NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra k ℚ_[p]), IsGoodDegreeOnePlace pr ε x v p) →
    ∃ z : Fin (m + 2) → k, z 0 = 0 ∧ z 1 = 1 ∧ Function.Injective z ∧
      (∀ i j : Fin (m + 2), i < j → ∃ u : kˣ, (u : k) = z j - z i ∧ IsImageOfUnit (d i j) u) ∧
      ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → PropI l ε z ι →
        ∃ π : (Ω ≃ₐ[RatFunc k] Ω) →* E, IsMarkedUnramifiedLineGroup pr ε x z ι π
def PuncturedLineFromAllPoints : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (e : ℕ) (P : Set (HeightOneSpectrum (𝓞 k)))
    (d : Fin (m + 2) → Fin (m + 2) → Hat k) (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι →
    (∀ z : Fin (m + 2) → k, z 0 = 0 → z 1 = 1 → Function.Injective z → PropI l ε z ι) →
    IsDegreeOrHalfDegree k e → Big e (m + 3) → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    Dcl pr ε x d → (∀ i j : Fin (m + 2), i < j → Val (d i j)) → NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra k ℚ_[p]), IsGoodDegreeOnePlace pr ε x v p) →
    ∃ (z : Fin (m + 2) → k) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E), z 0 = 0 ∧ z 1 = 1 ∧ Function.Injective z ∧
      IsMarkedUnramifiedLineGroup pr ε x z ι π
def ThricePuncturedLineFromLocalConditions : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k)
    (x : Fin (0 + 3) → E) (P : Set (HeightOneSpectrum (𝓞 k))), Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra k ℚ_[p]), IsGoodDegreeOnePlace pr ε x v p) →
    ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → PropI l ε (ZeroOnePoints k) ι →
        ∃ π : (Ω ≃ₐ[RatFunc k] Ω) →* E, IsMarkedUnramifiedLineGroup pr ε x (ZeroOnePoints k) ι π
def PuncturedLineLocalConditions (p : ℕ) [Fact p.Prime] : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (y : Fin (m + 2) → k) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E) [Algebra k ℚ_[p]] (v : HeightOneSpectrum (𝓞 k)),
    Function.Injective y → IsMarkedUnramifiedLineGroup pr ε x y ι π → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    p ≠ 2 → Imm v ℚ_[p] Padic.mulValuation → Ideal.absNorm v.asIdeal = p → IsGoodDegreeOnePlace pr ε x v p
def ExistsCompleteCurveInstance : Prop := ∀ (k : Type) [Field k] [NumberField k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (ε : ℕ+ → Kb k) (m : ℕ) (y : Fin (m + 2) → k), Function.Injective y → IsEmbeddingOverBase k ι → Eps ε →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* AbsGaloisGroup₂ k) (x : Fin (m + 3) → E) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E)
      (P : Set (HeightOneSpectrum (𝓞 k))) (d : Fin (m + 2) → Fin (m + 2) → Hat k), IsMarkedUnramifiedLineGroup pr ε x y ι π ∧
      Continuous pr ∧ Function.Surjective pr ∧ Pre0 pr.ker x ∧ IsCyclotomicMarking pr x ∧ Dcl pr ε x d ∧
      (∀ i j : Fin (m + 2), i < j → Val (d i j)) ∧ NumberField.Set.HasDirichletDensity P 1 ∧
      (∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra k ℚ_[p]), IsGoodDegreeOnePlace pr ε x v p) ∧
      (Module.finrank ℚ k = 1 → 1 ≤ m → IsDegreeOrHalfDegree k 1 ∧ Big 1 (m + 3))

def FieldToLineGroupOntoKernel (p : ℕ) [Fact p.Prime] : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (ι : Kb k →+* Qb p) (N : Subgroup E) [N.Normal]
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : Gam pr p ι →* RingAut KK) (t : KK) (y : Fin (m + 2) → ℚ_[p]),
    Mark pr x → N ≤ pr.ker →
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) →
    Function.Surjective (prG pr p ι) → IsGaloisFieldOverLine pr x p ι N ac t y →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ_[p] Ω) (_ : Algebra (RatFunc ℚ_[p]) Ω)
      (_ : IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω) (_ : IsAlgClosure (RatFunc ℚ_[p]) Ω) (ι' : Kb k →+* Ω)
      (π : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* E ⧸ N), L0d pr x ℚ_[p] y ι' N π ∧
      (∀ f ∈ pr.ker, ∃ γ ∈ Geo ℚ_[p] Ω, π γ = (f : E ⧸ N)) ∧
      ∀ (ε : ℕ+ → Kb k) (M : ℕ+), KilledByCharacters pr N M → HasRegularEigenforms pr ε x p ι ac t M → Frm pr ε x ℚ_[p] ι' N π M
def MarkedMapOfEigenforms : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K)
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ (⊥ : Subgroup E)),
    Eps ε → Mark pr x → Function.Injective y → L0d pr x K y ι ⊥ π →
    (∀ f ∈ pr.ker, ∃ γ ∈ Geo K Ω, π γ = (f : E ⧸ (⊥ : Subgroup E))) → (∀ M : ℕ+, Frm pr ε x K ι ⊥ π M) →
    HasMarkedLineMapOntoKernel pr ε x K y
def Aff_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K),
    Eps ε → Function.Injective y → HasMarkedLineMapOntoKernel pr ε x K y → HasMarkedLineMapOntoKernel pr ε x K (uu y 0)
def KernelOnGeometricGroup : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K)
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E), Cardinal.mk K ≤ Cardinal.continuum →
    Continuous pr → Pre0 pr.ker x → Function.Injective y → MpA pr ε x K y ι π →
    ∀ γ ∈ Geo K Ω, π γ = 1 ↔ FixesMaximalUnramifiedOutside K y γ
def MarkedIsoOverDecompositionGroup : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (pr : E →* AbsGaloisGroup₂ k) (pr' : E' →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → pr.ker) (x' : Fin (m + 3) → pr'.ker) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K)
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E) (π' : (Ω ≃ₐ[RatFunc K] Ω) →* E'),
    Cardinal.mk K ≤ Cardinal.continuum → Eps ε → Continuous pr → Continuous pr' →
    Pre0 pr.ker (fun c : Fin (m + 3) => (x c : E)) → Pre0 pr'.ker (fun c : Fin (m + 3) => (x' c : E')) →
    Function.Injective y → MpA pr ε (fun c : Fin (m + 3) => (x c : E)) K y ι π →
    MpA pr' ε (fun c : Fin (m + 3) => (x' c : E')) K y ι π' →
    ∃ θ : pr'.ker ≃* pr.ker, Iso (EmbeddingDecompositionGroup K ι) pr pr' x x' θ

end
end AbsoluteGrothendieck.AdicCharacterTraces
