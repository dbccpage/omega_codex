import Gln.Functoriality.Statements.ArchimedeanParameters.CharacterDefs
import Gln.Functoriality.Statements.Statements.AdmissibleFields.ComplexPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.RealPlaceInduction
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
section
variable {k : Fld} [NumberField k]
def PhR (r : BaseChangeAndInduction.UnitaryCuspFormPair k) (v : RP k) : RealParameter₃ :=
  ∑ w : RP r.K with w.1.comap (incl r.le) = v.1, tensorRealParameter₂ (r.a.f.parR w) (r.b.f.parR w) +
  ∑ w : CP r.K with w.1.comap (incl r.le) = v.1, weilInductionComplexReal (tensorComplexParameter₂ (r.a.f.parC w) (r.b.f.parC w))
def PairComplexParameter (r : BaseChangeAndInduction.UnitaryCuspFormPair k) (v : CP k) : ComplexParameter₄ :=
  ∑ t : r.K →+* ℂ with t.comp (incl r.le) = v.1.embedding, tensorComplexParameter₂ (r.a.f.parameterAtEmbedding t) (r.b.f.parameterAtEmbedding t)
end
def ArchimedeanGammaFactorByPlaces : Prop := ∀ (k : Fld) [NumberField k] (r : BaseChangeAndInduction.UnitaryCuspFormPair k) (χ : Hecke k) (q : RP k → Bool) (p : RP k → ℂ) (l : CP k → ℤ)
  (p' : CP k → ℂ), ArchimedeanWhittakerTheory.HasHeckeInfinityType χ (fun w => (q w).toNat) p l p' → ∃ (d : TotallyRealFunctoriality.Ba.InducedArchimedeanData r.K r.a.rk) (e : TotallyRealFunctoriality.Ba.InducedArchimedeanData r.K r.b.rk),
    TotallyRealFunctoriality.RealPlaceInduction.IsInducedFromArchimedeanData r.a.f d ∧ TotallyRealFunctoriality.RealPlaceInduction.IsInducedFromArchimedeanData (r.b.f.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm r.le χ)) e ∧ TotallyRealFunctoriality.Rx.IsProportional₂ (TotallyRealFunctoriality.RealPlaceInduction.gD d e) fun s =>
      (∏ v, TotallyRealFunctoriality.Rx.gW (PhR r v) (q v) (s + p v)) * ∏ v, TotallyRealFunctoriality.RealPlaceInduction.H (PairComplexParameter r v) (l v) (s + p' v)
def WeakLiftArchimedeanExactness : Prop := BaseChangeAndInduction.ForallCuspPairFamilies fun k _ _ _ _ _ p q =>
  (∀ v : RP k, (∀ a ∈ ∑ i, PhR (p i) v + ∑ j, PhR (q j) v, |a.2| < 1 / 2) → ∑ i, PhR (p i) v = ∑ j, PhR (q j) v) ∧
  ∀ v : CP k, (∀ a ∈ ∑ i, PairComplexParameter (p i) v + ∑ j, PairComplexParameter (q j) v, |a.2.re| < 1 / 2) → ∑ i, PairComplexParameter (p i) v = ∑ j, PairComplexParameter (q j) v
def realCharacterParameter (e : ℕ) (u : ℂ) : RealParameter₃ := {(.inl (decide (Odd e), u.im), u.re)}
def ResId : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K),
  (∀ χ : Hecke K, UH χ → ∃ M : AutomorphicTensorProduct.Isob F, AutomorphicTensorProduct.Unit M ∧ IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric χ) M) →
  ∀ (A : AutomorphicTensorProduct.Isob F) (A' : AutomorphicTensorProduct.Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
  ∀ (μ : Hecke K) (e : RP K → ℕ) (t : RP K → ℝ) (l : CP K → ℤ) (t' : CP K → ℝ), ArchimedeanWhittakerTheory.UHe μ →
    ArchimedeanWhittakerTheory.HasHeckeInfinityType μ e (fun w => t w * I) l (fun w => t' w * I) →
    (∀ v : RP F, ∑ w : RP K with w.1.comap (incl h) = v.1, tensorRealParameter₂ (realParameterOfSum A' w) (realCharacterParameter (e w) (t w * I)) +
        ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (tensorComplexParameter₂ (coI A' w) {(l w, t' w * I)}) =
      ∑ w : RP K with w.1.comap (incl h) = v.1, tensorRealParameter₂ (realParameterOfSum A v) (realCharacterParameter (e w) (t w * I)) +
        ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (tensorComplexParameter₂ (restrictRealParameterToComplex (realParameterOfSum A v)) {(l w, t' w * I)})) ∧
    ∀ v : CP F, ∑ w : CP K with w.1.comap (incl h) = v.1,
        (if w.1.embedding.comp (incl h) = v.1.embedding then tensorComplexParameter₂ (coI A' w) {(l w, t' w * I)}
          else tensorComplexParameter₂ (cjC (coI A' w)) {(-l w, t' w * I)}) =
      ∑ w : CP K with w.1.comap (incl h) = v.1,
        tensorComplexParameter₂ (coI A v) {(if w.1.embedding.comp (incl h) = v.1.embedding then l w else -l w, t' w * I)}
def SeparationByImaginaryParts : Prop := ∀ (ι α : Type) [Fintype ι] (X Y : ι → Multiset (α × ℝ)) (D : Set (ι → ℝ)), Dense D →
  (∀ t ∈ D, ∑ i, (X i).map (fun a => (a.1, a.2 + t i)) = ∑ i, (Y i).map fun a => (a.1, a.2 + t i)) → X = Y
def BrG : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (ρ : Gal k →* Mat N ℂ), SolubleTowers.HasFiniteLevel₅ ρ →
  ∃ (J : Type) (_ : Fintype J) (m : J → ℤ) (K : J → Fld) (_ : ∀ i, NumberField (K i)) (χ : ∀ i, Gal (K i) →* ℂˣ),
    (∀ i, k ≤ K i ∧ SolubleTowers.HasFiniteLevel₅ (χ i)) ∧ ∀ g ∈ Gal k, WeilDeligneTheory.ch ρ g = ∑ i, (m i : ℂ) * induceCharacter (Gal k) (Gal (K i)) (subgroupExtendByZero₃ fun g => (χ i g : ℂ)) g
def MackeyInducedCharacter₃ : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (χ : Gal K →* ℂˣ),
  (∀ τ : k →+* ℂ, induceCharacter (Gal k) (Gal K) (subgroupExtendByZero₃ fun g => (χ g : ℂ)) 1 =
    (Finset.univ.filter fun t : K →+* ℂ => t.comp (incl h) = τ).card) ∧
  (∀ v : RP k, (Finset.univ.filter fun t : K →+* ℂ => t.comp (incl h) = v.1.embedding).card =
    (Finset.univ.filter fun w : RP K => w.1.comap (incl h) = v.1).card +
      2 * (Finset.univ.filter fun w : CP K => w.1.comap (incl h) = v.1).card) ∧
  (∀ w : RP K, ∃ c : Gal K, IsConjAt K w.1 c) ∧
  ∀ (v : RP k) (c : Gal k) (cw : RP K → Gal K), IsConjAt k v.1 c → (∀ w, IsConjAt K w.1 (cw w)) →
    induceCharacter (Gal k) (Gal K) (subgroupExtendByZero₃ fun g => (χ g : ℂ)) c = ∑ w : RP K with w.1.comap (incl h) = v.1, (χ (cw w) : ℂ)
def ArtinEulerFactors₃ : Prop := ∀ (k : Fld) [NumberField k] (θ : G → ℂ) (A : AutomorphicTensorProduct.Isob k), SolubleTowers.MatchesAlmostEverywhere₂ A θ →
  ∀ (J : Type) [Fintype J] (m : J → ℤ) (K : J → Fld) [∀ i, NumberField (K i)] (h : ∀ i, k ≤ K i) (χ : ∀ i, Gal (K i) →* ℂˣ)
    (η : ∀ i, Hecke (K i)), (∀ i, SolubleTowers.HasFiniteLevel₅ (χ i) ∧ IsArt (χ i) (η i)) →
    (∀ g ∈ Gal k, θ g = ∑ i, (m i : ℂ) * induceCharacter (Gal k) (Gal (K i)) (subgroupExtendByZero₃ fun g => (χ i g : ℂ)) g) →
    ∀ᶠ v in cofinite, eulerPolynomial₂ (satI A v) * ∏ i, CMBaseChange.inducedEulerFactor (h i) (CMBaseChange.heckeCharIsobaric (η i)) v ^ (-m i).toNat =
      ∏ i, CMBaseChange.inducedEulerFactor (h i) (CMBaseChange.heckeCharIsobaric (η i)) v ^ (m i).toNat
end ArchimedeanWeilGroup
end
