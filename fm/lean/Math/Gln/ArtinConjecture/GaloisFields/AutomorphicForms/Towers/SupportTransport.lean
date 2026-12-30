import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.RestrictionFactorisation
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.TopFieldSteps
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.topField
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.SupportRestrictionCharacters ArtinGalois.DeepPlaceCyclicExtension DworkFamily.St ArtinGalois.TopFieldSteps

theorem steps1_le {E E' : Fld} (h : Relation.TransGen StepTC E E') : E ≤ E' := by
  induction h with
  | single hs => obtain ⟨h, -⟩ := hs; exact h
  | tail _ hs ih => obtain ⟨h, -⟩ := hs; exact ih.trans h

theorem upEx (hT : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces) (hDat : WeakBaseChangeSatakeData) (hEx : ArtinGalois.BoundedStepLemmas.StepEx) {k : Fld} [NumberField k] [IsCMField k]
    (Tw : ArtinGalois.FieldTowers.Tower2 k) {e : ℕ} {t : Tw.Dat} (ht : t ∈ Tw.Floor e) {E E' : Fld} [NumberField E]
    (hs : Relation.TransGen StepTC E E') : ∀ (_ : NumberField E') (hkE : k ≤ E) (h : E ≤ E') (A : RamanujanSelberg.RealIsobaricSum E),
    IsSum A → ArtinGalois.EntirenessBoundedConductor.IsBC hkE t A → ∃ A' : RamanujanSelberg.RealIsobaricSum E', IsSum A' ∧ ArtinGalois.EntirenessBoundedConductor.IsBC (hkE.trans h) t A' := by
  induction hs with
  | single hst =>
    intro iE' hkE h A hA hBC
    obtain ⟨h0, i0, i0', htc, hgp⟩ := hst
    letI := ArtinGalois.alg h
    obtain ⟨A', hA', hAE⟩ := hEx _ _ htc hgp.1 hgp.2 A hA
    exact ⟨A', hA', (hDat hT k Tw e t ht _ _ hkE h).1 A A' hA hA' hBC hAE⟩
  | @tail b c hs hst ih =>
    intro ic hkE h A hA hBC
    obtain ⟨hbc, ib, -, htc, hgp⟩ := hst
    obtain ⟨A', hA', hBC'⟩ := ih ib hkE (steps1_le hs) A hA hBC
    letI := ArtinGalois.alg hbc
    obtain ⟨A'', hA'', hAE⟩ := hEx _ _ htc hgp.1 hgp.2 A' hA'
    exact ⟨A'', hA'', (hDat hT k Tw e t ht _ _ (hkE.trans (steps1_le hs)) hbc).1 A' A'' hA' hA'' hBC' hAE⟩

def Sup (E E' : Fld) [NumberField E] [NumberField E'] (h : E ≤ E') : Prop := letI := ArtinGalois.alg h;
  ∀ (v : RamanujanSelberg.Pl E) (w : RamanujanSelberg.Pl E'), w.under (𝓞 E) = v → ∃ j : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w), j.Over ∧
  ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.Dat), t ∈ Tw.Floor e →
  ∀ (hkE : k ≤ E) (A : RamanujanSelberg.RealIsobaricSum E) (A' : RamanujanSelberg.RealIsobaricSum E'), IsSum A → IsSum A' → ArtinGalois.EntirenessBoundedConductor.IsBC hkE t A →
  ArtinGalois.EntirenessBoundedConductor.IsBC (hkE.trans h) t A' → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (m : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) m), IsobaricHasFiniteParameter r v A V → IsSumOfCharacters V →
    ∃ V' : LocalCorrespondence.WD (LocalCorrespondence.lf w) m, IsResS j V V' ∧ IsobaricHasFiniteParameter r w A' V'

theorem upSup (hT : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces) (hDat : WeakBaseChangeSatakeData) (hEx : ArtinGalois.BoundedStepLemmas.StepEx) (hS2 : Step2c) (hSan : LocalCorrespondence.LocalDataNonempty)
    {E E' : Fld} [NumberField E] (hs : Relation.TransGen StepTC E E') :
    ∀ (iE' : NumberField E') (h : E ≤ E'), @Sup E E' _ iE' h := by
  induction hs with
  | @single c hst =>
    intro ic h
    obtain ⟨h0, i0, i0', htc, hgp⟩ := hst
    letI := ArtinGalois.alg h
    intro v w hw
    subst hw
    obtain ⟨j, hj⟩ := WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext (F := E) (K := c) w
    refine ⟨j, hj, ?_⟩
    intro k _ _ Tw e t ht hkE A A' hA hA' hBC hBC' a ε r hL m V hP hC
    have hAE := (hDat hT k Tw e t ht _ _ hkE h).2.1 A A' hA hA' hBC hBC'
    exact hS2 a ε r hL _ _ htc hgp.1 hgp.2 A A' hA hA' hAE w j hj m V hP hC
  | @tail b c hs hst ih =>
    intro ic h
    obtain ⟨hbc, ib, -, htc, hgp⟩ := hst
    have hEb : E ≤ b := steps1_le hs
    letI := ArtinGalois.alg hEb
    letI := ArtinGalois.alg hbc
    letI := ArtinGalois.alg h
    intro v w hw
    have hwb : (w.under (𝓞 b)).under (𝓞 E) = v := (under_fld hEb hbc w).trans hw
    obtain ⟨jb, hjb, hsb⟩ := ih ib hEb v (w.under (𝓞 b)) hwb
    obtain ⟨js, hjs⟩ := WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext (F := b) (K := c) w
    refine ⟨comp jb js, over_comp (F := E) (K := b) (M := c) (fun _ => rfl) jb js hjb hjs, ?_⟩
    intro k _ _ Tw e t ht hkE A A'' hA hA'' hBC hBC'' a ε r hL m V hP hC
    obtain ⟨A', hA', hBC'⟩ := upEx hT hDat hEx Tw ht hs ib hkE hEb A hA hBC
    obtain ⟨V1, hR1, hP1⟩ := hsb k Tw e t ht hkE A A' hA hA' hBC hBC' a ε r hL m V hP hC
    have hC1 : IsSumOfCharacters V1 := isSumOfCharacters_of_isResS hSan hR1 hC
    have hAE := (hDat hT k Tw e t ht _ _ (hkE.trans hEb) hbc).2.1 A' A'' hA' hA'' hBC' hBC''
    obtain ⟨V2, hR2, hP2⟩ := hS2 a ε r hL _ _ htc hgp.1 hgp.2 A' A'' hA' hA'' hAE w js hjs m V1 hP1 hC1
    exact ⟨V2, isResS_trans (fac_comp hSan jb js) hR1 hR2, hP2⟩

end ArtinGaloisProofs.topField
