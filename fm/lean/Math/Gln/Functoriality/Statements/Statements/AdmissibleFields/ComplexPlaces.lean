import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.In
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
def cjC (φ : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := φ.map fun a => (-a.1, a.2)
def atEm (φ : Fam k) (τ : k →+* ℂ) : Multiset (ℤ × ℂ) :=
  if h : (InfinitePlace.mk τ).IsReal then restrictRealParameterToComplex (φ.re ⟨_, h⟩) else
  if τ = (InfinitePlace.mk τ).embedding then φ.co ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
  else cjC (φ.co ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩)
def tenC (φ ψ : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := φ.bind fun a => ψ.map (a + ·)
def isobaricFamily (A : AutomorphicTensorProduct.Isob k) : Fam k := ⟨fun v => LocalLanglandsCorrespondence.parI (ptV k v) A, realParameterOfSum A, coI A⟩
def IndFin (h : k ≤ k') (φ' : Fam k') (φ : Fam k) : Prop := ∀ v, φ.fin v = indFin h φ'.fin v
def IndInf (h : k ≤ k') (φ' : Fam k') (φ : Fam k) : Prop :=
  (∀ v, φ.re v = ∑ w : RP k' with w.1.comap (incl h) = v.1, φ'.re w + ∑ w : CP k' with w.1.comap (incl h) = v.1, weilInductionComplexReal (φ'.co w)) ∧
  ∀ v : CP k, φ.co v = ∑ τ : k' →+* ℂ with τ.comp (incl h) = v.1.embedding, atEm φ' τ
def ResFin (h : k ≤ k') (φ : Fam k) (φ' : Fam k') : Prop :=
  ∀ v w, PlaceLiesOver₆ h v w → φ'.fin w = resP (ptV k v) (ptV k' w) (mv (ptV k v) (ptV k' w)) (φ.fin v)
def ResInf (h : k ≤ k') (φ : Fam k) (φ' : Fam k') : Prop :=
  (∀ (v : RP k) (w : RP k'), w.1.comap (incl h) = v.1 → φ'.re w = φ.re v) ∧
  ∀ w : CP k', φ'.co w = atEm φ (w.1.embedding.comp (incl h))
def IsTensorFamily₂ (φ ψ χ : Fam k) : Prop := (∀ v, χ.fin v = tenP (φ.fin v) (ψ.fin v)) ∧
  (∀ w, χ.re w = tenP (l := locR) (φ.re w) (ψ.re w)) ∧ ∀ w, χ.co w = tenC (φ.co w) (ψ.co w)
def IsArtinInfiniteComponent {N : ℕ} (ρ : Gal k →* Mat N ℂ) (φ : Fam k) : Prop :=
  (∀ (w : RP k) (c : Gal k), IsConjAt k w.1 c → ∃ a b : ℕ, a + b = N ∧ (ρ c).trace = a - b ∧
    φ.re w = Multiset.replicate a (.inl (false, 0), 0) + Multiset.replicate b (.inl (true, 0), 0)) ∧
  ∀ w, φ.co w = Multiset.replicate N 0
end
def IsSymC (j : ℕ) (φ ψ : Multiset (ℤ × ℂ)) : Prop := ∃ a b, φ = {a, b} ∧
  ψ = (Multiset.range (j + 1)).map fun i : ℕ => (j - i) • a + i • b
def InfInd : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (B : AutomorphicTensorProduct.Isob K) (A : AutomorphicTensorProduct.Isob F),
  AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction h B A → IndInf h (isobaricFamily B) (isobaricFamily A)
def InfRes : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K),
  (∀ χ : Hecke K, UH χ → ∃ M : AutomorphicTensorProduct.Isob F, AutomorphicTensorProduct.Unit M ∧ IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric χ) M) →
  ∀ (A : AutomorphicTensorProduct.Isob F) (A' : AutomorphicTensorProduct.Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ResInf h (isobaricFamily A) (isobaricFamily A')
def TensorExactAtInfinity₂ : Prop := ∀ (k : Fld) [NumberField k] (X Z B : AutomorphicTensorProduct.Isob k), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.Unit B → IsWeakTensorProduct₂ X Z B →
  (∀ w, (∀ a ∈ realParameterOfSum X w, a.2 = 0) → realParameterOfSum B w = tenP (l := locR) (realParameterOfSum X w) (realParameterOfSum Z w)) ∧
  ∀ w, (∀ a ∈ coI X w, a.2.re = 0) → coI B w = tenC (coI X w) (coI Z w)
def ArtinExactAtInfinity : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (ρ : Gal k →* Mat N ℂ) (A : AutomorphicTensorProduct.Isob k), SolubleTowers.HasFiniteLevel₅ ρ → SolubleTowers.MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ) →
  IsArtinInfiniteComponent ρ (isobaricFamily A)
def InfAll : Prop := InfInd ∧ InfRes ∧ TensorExactAtInfinity₂ ∧ ArtinExactAtInfinity
end AdmissibleField.In
