import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Defs

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne
open NumberField IsDedekindDomain AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ConfigurationProductFibres (Big)
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat IsImageOfUnit Val IsDegreeOrHalfDegree)
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Eps Pre0 IsCyclotomicMarking Mark Dcl uu Line Good Gam prG Uab Tri IsGaloisFieldOverLine HasRegularEigenforms ContainsConstants L0d Frm)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsMarkedMapWithInfinity IsLineGroupMarkedAtInfinity IsEmbeddingOverBase EmbeddingDecompositionGroup Can CanI IsMarkedMap IsMarkedExtension₂ Iso IsPadicPower₂)
noncomputable section

def LocalStepStatement (p : ℕ) [Fact p.Prime] : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (v : HeightOneSpectrum (𝓞 k)), 1 ≤ m → Eps ε →
    Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x → IsAdmissibleDegreeOnePlace pr ε x v p →
    ∃ y : Fin (m + 2) → ℚ_[p], IsMarkedLineOverExtension pr ε x p ℚ_[p] y
def ExactPointFromLevels : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (d : Fin (m + 2) → Fin (m + 2) → Hat k)
    (v : HeightOneSpectrum (𝓞 k)) (p : ℕ) (K : Type) [Field K] [Algebra k K] (w : Valuation K (WithZero (Multiplicative ℤ)))
    (y : Fin (m + 2) → K), p.Prime → Eps ε → Mark pr x → Dcl pr ε x d → Imm v K w → Ideal.absNorm v.asIdeal = p →
    IsMarkedLineOverExtension pr ε x p K y → Good pr ε x v K w y ∧ ∀ z : Fin (m + 2) → k, z 0 = 0 →
      (∀ i j : Fin (m + 2), i < j → ∃ u : kˣ, (u : k) = z j - z i ∧ IsImageOfUnit (d i j) u) →
      ∀ j : Fin (m + 2), uu y 0 j = algebraMap k K (z j)
def GluingLocalExponents : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (P : Set (HeightOneSpectrum (𝓞 k))) (z : Fin (m + 2) → k),
    Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (w : Valuation K (WithZero (Multiplicative ℤ))) (y : Fin (m + 2) → K)
      (ε' : ℕ+ → Kb k), Imm v K w ∧ Function.Injective y ∧ Eps ε' ∧ IsMarkedMapWithInfinity pr ε' x K y ∧
      (∀ M : ℕ+, (M : ℕ) + 1 = Ideal.absNorm v.asIdeal → ε' M = ε M) ∧
      ∀ j : Fin (m + 2), uu y 0 j = algebraMap k K (z j)) →
    ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → IsLineGroupMarkedAtInfinity l pr ε x z ι
def DensityOneProLTheorem : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (e : ℕ) (P : Set (HeightOneSpectrum (𝓞 k)))
    (d : Fin (m + 2) → Fin (m + 2) → Hat k),
    IsDegreeOrHalfDegree k e → Big e (m + 3) → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    Dcl pr ε x d → (∀ i j : Fin (m + 2), i < j → Val (d i j)) → NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra k ℚ_[p]), IsAdmissibleDegreeOnePlace pr ε x v p) →
    ∃ z : Fin (m + 2) → k, z 0 = 0 ∧ z 1 = 1 ∧ Function.Injective z ∧
      (∀ i j : Fin (m + 2), i < j → ∃ u : kˣ, (u : k) = z j - z i ∧ IsImageOfUnit (d i j) u) ∧
      ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → IsLineGroupMarkedAtInfinity l pr ε x z ι

def Uni_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K)
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ (⊥ : Subgroup E)),
    1 ≤ m → Eps ε → Mark pr x → Function.Injective y → L0d pr x K y ι ⊥ π →
    ∃ ε' : ℕ+ → Kb k, Eps ε' ∧ IsMarkedMapWithInfinity pr ε' x K y ∧ ∀ M : ℕ+, Frm pr ε x K ι ⊥ π M → ε' M = ε M
variable (p : ℕ) [Fact p.Prime]
def Gm_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (ι : Kb k →+* Qb p)
    (x' : Fin (m + 3) → (prT pr p ι).ker), Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) → Same pr x p ι x' →
    IsClosed (Gam pr p ι : Set (E × padicAbsGaloisGroup p)) ∧ Continuous (prT pr p ι) ∧ Function.Surjective (prT pr p ι) ∧
    ProfiniteSurfaceGroupLocal.PreAll (g := 0) Fin.elim0 Fin.elim0 x' ∧ ProfiniteSurfaceGroupLocal.MkAll p (prT pr p ι) x'
def Q_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (m : ℕ)
    (x : Fin (m + 3) → E) (ι : Kb k →+* Qb p)
    (x' : Fin (m + 3) → (prT pr p ι).ker), Mark pr x → Function.Surjective (prT pr p ι) → Same pr x p ι x' →
    ProfiniteSurfaceGroupLocal.IsQuotE p (prT pr p ι).ker.subtype (prT pr p ι) x' 0 False →
    ∃ (KK : Type) (_ : Field KK) (_ : Algebra (Qb p) KK) (ac : Gam pr p ι →* RingAut KK) (t : KK)
      (y : Fin (m + 2) → ℚ_[p]), ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p (prT pr p ι) ⊥ x' 0 ac ∧ IsGaloisFieldOverLine pr x p ι ⊥ ac t y
def Forms_Cut : Prop := p ≠ 2 → ∀ (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (g1 n1 : ℕ) (α β : Fin g1 → F1) (y : Fin n1 → F1)
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (af : F1 →* RingAut KK)
    (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (pd : D →* padicAbsGaloisGroup p)
    (Φ : D →* RingAut KK) (κ : D →* MulAut F1) (t : KK) (w : F1 → ℂ_[p]),
    ProP p F1 → MarkSys p α β y → 2 ≤ n1 → ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1 → ProfiniteSurfaceGroupLocal.IsArithmeticSemilinearAction p af pd Φ →
    (∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f)) → Transcendental (Qb p) t → (∀ f : F1, af f t = t) →
    w ≠ 0 → Continuous w → (∀ v v' : F1, w (v * v') = w v + w v') →
    (∃ W : Subgroup D, IsOpen (W : Set D) ∧ ∀ d ∈ W, ∀ v : F1, w (κ d v) = chi p (pd d) * pd d • w v) →
    (∀ b : Fin n1, w (y b) = 0) →
    ∃ g0 : KK, g0 ≠ 0 ∧
      (∀ (O : ValuationSubring KK) (a : Qb p), ContainsConstants p O → t - algebraMap (Qb p) KK a ∈ O.nonunits →
        g0 * (t - algebraMap (Qb p) KK a) ∈ O.nonunits) ∧
      (∀ O : ValuationSubring KK, ContainsConstants p O → t ∉ O → g0 * t ∈ O.nonunits) ∧
      ∀ (ψ : RingAut KK) (φ : MulAut F1) (c : Qb p), Continuous φ →
        (∀ s : Qb p, ψ (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK s) → ψ t = t →
        (∀ f : F1, ψ * af f * ψ⁻¹ = af (φ f)) → (∀ v : F1, w (φ v) = algebraMap (Qb p) ℂ_[p] c * w v) →
        algebraMap (Qb p) KK c * ψ g0 = g0
def EigenformsInRestrictionField : Prop := p ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (ι : Kb k →+* Qb p)
    (x' : Fin (m + 3) → (prT pr p ι).ker) (KK : Type) [Field KK] [Algebra (Qb p) KK]
    (ac : Gam pr p ι →* RingAut KK) (t : KK) (y : Fin (m + 2) → ℚ_[p]) (M : ℕ+), Mark pr x →
    IsClosed (Gam pr p ι : Set (E × padicAbsGaloisGroup p)) → Continuous (prT pr p ι) → Function.Surjective (prT pr p ι) →
    Same pr x p ι x' → ProfiniteSurfaceGroupLocal.PreAll (g := 0) Fin.elim0 Fin.elim0 x' → ProfiniteSurfaceGroupLocal.MkAll p (prT pr p ι) x' →
    ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p (prT pr p ι) ⊥ x' 0 ac → IsGaloisFieldOverLine pr x p ι ⊥ ac t y → ThreeCuspCharactersOccur pr ε x p ι M → HasRegularEigenforms pr ε x p ι ac t M

def Gen {G : Type} [Group G] (l : ℕ) [Fact l.Prime] (χ : G →* ℤ_[l]ˣ) (q : ℕ) (σ : G) : Prop :=
  ∀ h : ℤ_[l]ˣ, (∀ a : ℕ, l ^ a ∣ q - 1 → (l : ℤ_[l]) ^ a ∣ (h : ℤ_[l]) - 1) →
    (h : ℤ_[l]) ∈ closure (Set.range fun n : ℤ => ((χ σ ^ n : ℤ_[l]ˣ) : ℤ_[l]))
variable (l : ℕ) [Fact l.Prime]
def DecompositionElementsDense : Prop := ∀ (k : Type) [Field k] [NumberField k] (P : Set (HeightOneSpectrum (𝓞 k)))
    (D : HeightOneSpectrum (𝓞 k) → Subgroup (AbsGaloisGroup₂ k)), NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (w : Valuation K (WithZero (Multiplicative ℤ)))
      (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (ι : Kb k →+* Ω), Imm v K w ∧ IsEmbeddingOverBase K ι ∧ D v = EmbeddingDecompositionGroup K ι) →
    ∃ G' : Subgroup (AbsGaloisGroup₂ k), GenusZeroProLGluing.Cov l (GenusZeroProLGluing.chi l k) G' {H : Subgroup (AbsGaloisGroup₂ k) | ∃ v ∈ P, ∃ σ ∈ D v,
      H = Subgroup.zpowers σ ∧ σ ∈ G' ∧ ¬ IsOfFinOrder (GenusZeroProLGluing.chi l k σ) ∧
      Gen l (GenusZeroProLGluing.chi l k) (Ideal.absNorm v.asIdeal) σ}
def TwistByClosedCyclicGroup : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (χ : G →* ℤ_[l]ˣ)
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (pr : E →* G) (pr' : E' →* G) (n : ℕ)
    (x : Fin n → pr.ker) (x' x'' : Fin n → pr'.ker) (h : ℤ_[l]ˣ) (D : Subgroup G) (σ : G) (θ : pr'.ker ≃* pr.ker),
    Continuous χ → IsMarkedExtension₂ l χ pr' x' → (∀ c : Fin n, IsPadicPower₂ l (x' c) (h : ℤ_[l]) (x'' c)) → Iso D pr pr' x x'' θ → σ ∈ D →
    (h : ℤ_[l]) ∈ closure (Set.range fun i : ℤ => ((χ σ ^ i : ℤ_[l]ˣ) : ℤ_[l])) →
    ∃ θ' : pr'.ker ≃* pr.ker, Iso (Subgroup.zpowers σ) pr pr' x x' θ'
def Pwr_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ζ ζ' : ℕ+ → Ω),
    (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) →
    (∀ M : ℕ+, IsPrimitiveRoot (ζ' M) (M : ℕ)) → (∀ M N : ℕ+, ζ' (M * N) ^ (N : ℕ) = ζ' M) →
    ∃ h : ℤ_[l]ˣ, (∀ (a : ℕ) (M : ℕ+), l ^ a ∣ (M : ℕ) → ζ' M = ζ M → (l : ℤ_[l]) ^ a ∣ (h : ℤ_[l]) - 1) ∧
      ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : LocalLinesDensityOne.Geo K Ω →* F) (ν : LocalLinesDensityOne.Geo K Ω), ProP l F → Continuous π →
        (∀ a : Ω, Can K ζ a ν → ∃ ν' : LocalLinesDensityOne.Geo K Ω, Can K ζ' a ν' ∧ IsPadicPower₂ l (π ν) (h : ℤ_[l]) (π ν')) ∧
        (CanI K ζ ν → ∃ ν' : LocalLinesDensityOne.Geo K Ω, CanI K ζ' ν' ∧ IsPadicPower₂ l (π ν) (h : ℤ_[l]) (π ν'))

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne
