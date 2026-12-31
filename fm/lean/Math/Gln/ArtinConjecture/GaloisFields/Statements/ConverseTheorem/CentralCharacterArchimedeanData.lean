import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTheorem.NiceTwist
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGalois.ConverseCentralCharacter

def ParFacts {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (n : ℕ) (φ : Fam F)
    (φX : AutomorphicRepresentation.Fam F φ.n) (φ₀ : TotallyRealAndCMFunctoriality.Fam k) : Prop :=
  IsSameParameterFamily φ φX ∧ (∀ v, WeilDeligneDictionary.FinPar σ v (φ.fin v) (φ₀.fin (AutomorphicRepresentationsGL.plE σ v))) ∧
  (∀ (τ : F →+* ℂ) (h : (InfinitePlace.mk τ).IsReal) (h' : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal),
    φ₀.re ⟨_, h'⟩ = φ.re (InfinitePlace.mk τ) h) ∧
  (∀ (τ : F →+* ℂ) (h : (InfinitePlace.mk τ).IsComplex), AdmissibleField.In.atEm φ₀ (τ.comp σ.toRingHom) =
    if τ = (InfinitePlace.mk τ).embedding then φ.co (InfinitePlace.mk τ) h else AdmissibleField.In.cjC (φ.co (InfinitePlace.mk τ) h)) ∧
  (∀ u, LocalLanglandsCorrespondence.SmP (φ₀.fin u) ∧ parameterDim (φ₀.fin u) = n + 1) ∧ (∀ᶠ u in cofinite, Unr (φ₀.fin u))

def TypeFacts {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (n : ℕ)
    (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (V : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.WD (LocalCorrespondence.lf v) n) : Prop :=
  (∀ v, (V v).Irr) ∧ ∀ v (ρ : Rp (GLv (Fin n) (AutomorphicRepresentationsGL.plE σ v))) (lam : ℂ) (W : LocalCorrespondence.WD (LocalCorrespondence.lf v) n), ρ.Good →
    (t (AutomorphicRepresentationsGL.plE σ v)).In ρ lam → WeilDeligneDictionary.FinPar σ v W (AutomorphicRepresentationsGL.rec' (WeilDeligneDictionary.ptOf σ v) (Fin n) ρ) → ArtinGalois.ConverseMainTheoremsReduction.UTw (V v) W

def CentralCharacterArchimedeanData : Prop := ArtinGalois.LocalGlobalInputs.Lent2 → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (k : Fld) [NumberField k] (F : Type) [Field F] [NumberField F] (σ : k ≃+* F) (n : ℕ) (φ : Fam F), φ.n = n + 1 →
  ArtinGalois.Par.Small φ → HasAutomorphicDeterminant r φ → ∀ (φX : AutomorphicRepresentation.Fam F φ.n) (φ₀ : TotallyRealAndCMFunctoriality.Fam k), ParFacts σ n φ φX φ₀ →
    ∃ (ω : Hecke k) (e : RP k → Fin (n + 1) → ℕ) (l : CP k → Fin (n + 1) → ℤ) (kk : RP k → Fin (n + 1) → ℕ)
      (c : ArchimedeanWhittakerTheory.Par k (n + 1)), UH ω ∧ ArchimedeanWhittakerTheory.UHe ω ∧
      (∀ v D, IsLocalDatumOfParameter (ptV k v) (ψv v) (φ₀.fin v) D → (D.map R).sum = φ₀.fin v → ccM (D.bind supp) = lch ω v) ∧
      ArchimedeanWhittakerTheory.R.IsDiscreteSeriesBlockData kk ∧ CyclicBaseChange.C.BlockParityCondition e kk ∧
      (∀ i, (∀ w, |((ArchimedeanWhittakerTheory.R.cn kk c).1 w i).re| < 1 / 2) ∧ ∀ w, |(c.2 w i).re| < 1 / 2) ∧
      (∀ z : IdeleGroup₃ k, (ω.χ (z.1, 1) : ℂ) = ArchimedeanWhittakerTheory.R.cZ e l (ArchimedeanWhittakerTheory.R.bp kk c) z) ∧
      (∀ w, φ₀.re w = CyclicBaseChange.C.blockRealParameter (e w) (kk w) (c.1 w)) ∧ (∀ w, φ₀.co w = CyclicBaseChange.C.prC (l w) (c.2 w))

def TwistedFunctionalEquationModelForm : Prop := ArtinGalois.LocalGlobalInputs.Lent2 → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (k : Fld) [NumberField k] (F : Type) [Field F] [NumberField F] (σ : k ≃+* F) (n : ℕ), 0 < n →
  ∀ (S : Finset (RamanujanSelberg.Pl F)) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (V : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.WD (LocalCorrespondence.lf v) n), TypeFacts σ n t V →
  ∀ (φ : Fam F), φ.n = n + 1 → ArtinGalois.Par.Small φ → HasAutomorphicDeterminant r φ → ∀ (φX : AutomorphicRepresentation.Fam F φ.n) (φ₀ : TotallyRealAndCMFunctoriality.Fam k), ParFacts σ n φ φX φ₀ →
  (∀ (τ : RamanujanSelberg.Form F) (ψ η : Fam F), τ.n = n → OfForm r τ ψ → (∀ v ∈ S, ArtinGalois.ConverseMainTheoremsReduction.UTw (V v) (ψ.fin v)) → IsTensorFamily₃ φ ψ η →
    Nice ε η ∧ ∀ v ∈ S, (η.fin v).inv = ⊥) →
  ∃ C0 : ℂ, C0 ≠ 0 ∧ ∀ (ρ : Cusp k (Fin n)) (lam : AutomorphicTensorProduct.Pl k → ℂ), TotallyRealFunctoriality.TwS (S.map (AutomorphicRepresentationsGL.plE σ).toEmbedding) t ρ lam →
    ArtinGaloisProofs.ConverseTheoremSupercuspidal.IsNiceTwist C0 (S.map (AutomorphicRepresentationsGL.plE σ).toEmbedding) (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ₀)

def Back : Prop := ArtinGalois.LocalGlobalInputs.Lent2 → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (k : Fld) [NumberField k] (F : Type) [Field F] [NumberField F] (σ : k ≃+* F) (n : ℕ) (S : Finset (RamanujanSelberg.Pl F))
    (φ : Fam F) (dat : Dat F), φ.n = n + 1 → ArtinGalois.Par.Small φ → HasAutomorphicDeterminant r φ → HasDat φ dat →
  ∀ (φX : AutomorphicRepresentation.Fam F φ.n) (φ₀ : TotallyRealAndCMFunctoriality.Fam k), ParFacts σ n φ φX φ₀ → ∀ (A : AutomorphicTensorProduct.Isob k) (D : ∀ v, Multiset (Cl (ptV k v))),
    AutomorphicTensorProduct.rank A = n + 1 → (∀ v, IsLocalDatumOfParameter _ (ψv v) (φ₀.fin v) (D v) ∧ ((D v).map R).sum = φ₀.fin v) →
    (∀ v ∉ S.map (AutomorphicRepresentationsGL.plE σ).toEmbedding, isobaricSupport A v = (D v).bind supp ∧ (UnrS (D v) → SphI A v)) →
    ∃ T : RamanujanSelberg.RealIsobaricSum F, (∀ i, ArtinGalois.Aut.Sph (T.f i).φ) ∧ EqAtAlmostAllPlaces dat (isobaricSumDatum T)

def ConverseTheoremRankOne₂ : Prop := ArtinGalois.LocalGlobalInputs.Lent2 → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops →
  AllL fun _ ε r => AllF fun F _ _ => ∀ S : Finset (RamanujanSelberg.Pl F), S.Nonempty →
  ∃ V : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.WD (LocalCorrespondence.lf v) 1, (∀ v ∈ S, (V v).Irr) ∧ ∀ (φ : Fam F) (a : Dat F), φ.n = 1 + 1 →
    ArtinGalois.Par.Small φ → HasAutomorphicDeterminant r φ → HasDat φ a →
    (∀ (σ : RamanujanSelberg.Form F) (ψ η : Fam F), σ.n = 1 → OfForm r σ ψ → (∀ v ∈ S, ArtinGalois.ConverseMainTheoremsReduction.UTw (V v) (ψ.fin v)) → IsTensorFamily₃ φ ψ η →
      Nice ε η ∧ ∀ v ∈ S, (η.fin v).inv = ⊥) →
    ∃ T : RamanujanSelberg.RealIsobaricSum F, (∀ i, ArtinGalois.Aut.Sph (T.f i).φ) ∧ EqAtAlmostAllPlaces a (isobaricSumDatum T)

end ArtinGalois.ConverseCentralCharacter
