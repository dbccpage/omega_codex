import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalLanglandsHypotheses
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.TopFieldSteps
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.SupportRestrictionCharacters ArtinGalois.DeepPlaceCyclicExtension DworkFamily.St

def StepTC (E E' : Fld) : Prop := ∃ (h : E ≤ E') (_ : NumberField E) (_ : NumberField E'),
  IsTotallyComplex E ∧ (letI := ArtinGalois.alg h; IsGalois E E' ∧ (Module.finrank E E').Prime)

def StepsTC (E E' : Fld) : Prop := Relation.ReflTransGen StepTC E E'

def UniformLocalGaloisExtension : Prop := ArtinGalois.RamifiedPlaceBounds.RamifiedBaseChangeInputs → ArtinGalois.InertialTypeConductor.FiniteInertialTypesBoundedCond → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → LocalCorrespondence.LLC →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  T.d < Tw.N → ∀ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) →
  ∃ (y : LocalCorrespondence.LF) (jw : LocalCorrespondence.Ext (LocalCorrespondence.lf w) y), NormalExt jw ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t f, Tw.Member e t f →
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n, Loc w f.φ σ →
    ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (r _ f.n σ) ∧ ∃ V : LocalCorrespondence.WD y f.n, LocalCorrespondence.WD.IsRes jw (r _ f.n σ) V ∧ IsSumOfCharacters V

def Fields : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K), ArtinGalois.FieldTowers.BaseField' k → ∀ (Z : Finset (RamanujanSelberg.Pl k)) (y : Z → LocalCorrespondence.LF)
  (jw : ∀ w : Z, LocalCorrespondence.Ext (LocalCorrespondence.lf w.1) (y w)), (∀ w, NormalExt (jw w)) →
  ∃ (k1 k1' K'' L'' : Fld) (h1 : k ≤ k1) (h2 : k1 ≤ k1') (h3 : k1' ≤ K'') (h4 : K'' ≤ L'')
    (hk' : k' ≤ k1') (hK : K ≤ K'') (_ : L ≤ L''),
    ∃ (_ : NumberField k1) (_ : IsCMField k1) (_ : NumberField k1') (_ : NumberField K'') (_ : NumberField L''),
    ArtinGalois.FieldTowers.BaseField' k1 ∧ StepsTC k k1 ∧ StepsTC k1 k1' ∧ (letI := ArtinGalois.alg hK; SolubleTowers.IsTower K K'') ∧
    FiniteDimensional ℚ L'' ∧ (letI := ArtinGalois.alg (h3.trans h4); IsGalois k1' L'') ∧
    (∀ (M'' : Fld) [NumberField M''], k1' ≤ M'' → ArtinGalois.FieldTowers.ALayer k1' L'' M'' →
      ∃ (M : Fld) (_ : NumberField M), ArtinGalois.FieldTowers.ALayer k' L M ∧ StepsTC M M'') ∧
    (letI := ArtinGalois.alg ((h1.trans h2).trans (h3.trans h4)); letI := ArtinGalois.alg (h3.trans h4);
      ∀ P : RamanujanSelberg.Pl L'', P.under (𝓞 k) ∈ Z → P.asIdeal.ramificationIdx (𝓞 k1') = 1) ∧
    (letI := ArtinGalois.alg h1; ∀ (w : Z) (v1 : RamanujanSelberg.Pl k1), v1.under (𝓞 k) = w.1 →
      ∃ (j1 : LocalCorrespondence.Ext (LocalCorrespondence.lf w.1) (LocalCorrespondence.lf v1)) (i : LocalCorrespondence.Ext (y w) (LocalCorrespondence.lf v1)), j1.Over ∧ Compat (jw w) i j1)

def SuppK1 : Prop := ArtinGalois.RamifiedPlaceBounds.RamifiedBaseChangeInputs → ArtinGalois.SupportRestrictionCharacters.SupportRestrictsAtFinitePlaces → ArtinGalois.BoundedStepLemmas.StepEx → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → LocalCorrespondence.LLC →
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  ∀ (k1 : Fld) [NumberField k1] [IsCMField k1] (h1 : k ≤ k1), ArtinGalois.FieldTowers.BaseField' k1 → StepsTC k k1 →
  ∀ e t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t → ∀ f : RamanujanSelberg.Form k, Tw.Member e t f →
  ∃ A1 : RamanujanSelberg.RealIsobaricSum k1, IsSum A1 ∧ ArtinGalois.EntirenessBoundedConductor.IsBC h1 t A1 ∧
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → letI := ArtinGalois.alg h1;
  ∀ (w : RamanujanSelberg.Pl k) (v1 : RamanujanSelberg.Pl k1), v1.under (𝓞 k) = w → ∀ j1 : LocalCorrespondence.Ext (LocalCorrespondence.lf w) (LocalCorrespondence.lf v1), j1.Over →
  ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n, Loc w f.φ σ → ∃ V1 : LocalCorrespondence.WD (LocalCorrespondence.lf v1) f.n, IsResS j1 (r _ f.n σ) V1 ∧ IsobaricHasFiniteParameter r v1 A1 V1

def Up : Prop := ArtinGalois.BoundedStepLemmas.StepEx → Step2c → LocalCorrespondence.LLC →
  ∀ (E E' : Fld) [NumberField E] [NumberField E'] (h : E ≤ E'), StepsTC E E' →
  ∀ A : RamanujanSelberg.RealIsobaricSum E, IsSum A → ∃ A' : RamanujanSelberg.RealIsobaricSum E', IsSum A' ∧ (letI := ArtinGalois.alg h; EqAtAlmostAllPlaces (isobaricSumDatum A') (res E' (isobaricSumDatum A))) ∧
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → letI := ArtinGalois.alg h;
  ∀ (v : RamanujanSelberg.Pl E) (w : RamanujanSelberg.Pl E'), w.under (𝓞 E) = v → ∀ j : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w), j.Over →
  ∀ (m : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) m), IsobaricHasFiniteParameter r v A V → IsSumOfCharacters V → ∃ V' : LocalCorrespondence.WD (LocalCorrespondence.lf w) m, IsResS j V V' ∧ IsobaricHasFiniteParameter r w A' V'

def WeakBaseChangeSatakeData : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.Dat),
  t ∈ Tw.Floor e → ∀ (E E' : Fld) [NumberField E] [NumberField E'] (hE : k ≤ E) (h : E ≤ E'),
  (∀ A : RamanujanSelberg.RealIsobaricSum E, ∀ B : RamanujanSelberg.RealIsobaricSum E', IsSum A → IsSum B → ArtinGalois.EntirenessBoundedConductor.IsBC hE t A →
    (letI := ArtinGalois.alg h; EqAtAlmostAllPlaces (isobaricSumDatum B) (res E' (isobaricSumDatum A))) → ArtinGalois.EntirenessBoundedConductor.IsBC (hE.trans h) t B) ∧
  (∀ A : RamanujanSelberg.RealIsobaricSum E, ∀ B : RamanujanSelberg.RealIsobaricSum E', IsSum A → IsSum B → ArtinGalois.EntirenessBoundedConductor.IsBC hE t A → ArtinGalois.EntirenessBoundedConductor.IsBC (hE.trans h) t B →
    (letI := ArtinGalois.alg h; EqAtAlmostAllPlaces (isobaricSumDatum B) (res E' (isobaricSumDatum A)))) ∧
  (ArtinGalois.FieldTowers.WeakBCDat hE t → ∃ A : RamanujanSelberg.RealIsobaricSum E, IsSum A ∧ ArtinGalois.EntirenessBoundedConductor.IsBC hE t A) ∧
  (∀ A : RamanujanSelberg.RealIsobaricSum E, (∀ i, Sph (A.f i).φ) → ArtinGalois.EntirenessBoundedConductor.IsBC hE t A → IsSum A)

def IsobaricSumLocalParameter : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicAnalyticInputs.Tree → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  (∀ (F : Fld) [NumberField F] (A : RamanujanSelberg.RealIsobaricSum F) (X : Fam F) (v : RamanujanSelberg.Pl F) (m : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) m),
    OfSum r A X → IsobaricHasFiniteParameter r v A V → ∃ h : X.n = m, LocalCorrespondence.WD.Iso (h ▸ X.fin v) V) ∧
  (∀ (x : LocalCorrespondence.LF) (m : ℕ) (V : LocalCorrespondence.WD x m), IsSumOfCharacters V → V.N = 0 → ∃ χ : Fin m → LocalCorrespondence.WD x 1, LocalCorrespondence.WD.IsSum χ 0 V) ∧
  (∀ (F : Fld) [NumberField F] (f : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F), Sph f.φ → ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n, Loc v f.φ σ)

def TopFieldT2 : Prop := UniformLocalGaloisExtension → Fields → SuppK1 → Up → WeakBaseChangeSatakeData → IsobaricSumLocalParameter → ArtinGalois.TopFieldLocalInputs.TopFieldT
end ArtinGalois.TopFieldSteps
