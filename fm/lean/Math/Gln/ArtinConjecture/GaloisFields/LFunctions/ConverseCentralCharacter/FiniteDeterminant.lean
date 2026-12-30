import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseCentralCharacter.UnitaryHeckeCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.CuspForms
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.CharacterGroup
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseArchimedeanParameters

def FinDet : Prop := ArtinGalois.LocalGlobalInputs.Lent2 → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (k : Fld) [NumberField k] (F : Type) [Field F] [NumberField F] (σ : k ≃+* F) (v : RamanujanSelberg.Pl F) (N m : ℕ)
    (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) N) (W : LocalCorrespondence.WD (LocalCorrespondence.lf v) m) (χ : Hecke k) (P : Par (ptV k (AutomorphicRepresentationsGL.plE σ v))), m = 1 → 0 < N →
    WeilDeligneDictionary.FinPar σ v V P → WeilDeligneDictionary.FinPar σ v W (χ.cusp.par (ptV k (AutomorphicRepresentationsGL.plE σ v))) → (∀ w, (V.ρ w).det = (W.ρ w).det) →
    LocalLanglandsCorrespondence.SmP P → parameterDim P = N → ∀ D, IsLocalDatumOfParameter (ptV k (AutomorphicRepresentationsGL.plE σ v)) (ψv (AutomorphicRepresentationsGL.plE σ v)) P D → (D.map R).sum = P →
    ccM (D.bind supp) = lch χ (AutomorphicRepresentationsGL.plE σ v)

theorem re_multiset_map_sum {α : Type} (s : Multiset α) (g : α → ℂ) : ((s.map g).sum).re = (s.map fun a => (g a).re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem re_realDet_eq_zero_of_small (P : RealParameter₄) (h : SmallR P) : (detReal P).2.re = 0 := by
  unfold detReal
  simp only
  rw [re_multiset_map_sum]
  set f : SymmetricPowerDeduction.RI × ℝ → ℝ := fun c => (Sum.elim (fun b : Bool × ℝ => (c.2 : ℂ) + b.2 * I)
    (fun b : ℕ+ × ℝ => 2 * ((c.2 : ℂ) + b.2 * I)) c.1).re with hf
  have neg : ∀ c : SymmetricPowerDeduction.RI × ℝ, f (c.1, -c.2) = -f c := by
    rintro ⟨b | b, x⟩ <;> simp [hf]
  have e : (P.map f).sum = -(P.map f).sum := by
    conv_lhs => rw [← h.2, Multiset.map_map]
    rw [show f ∘ (fun c : SymmetricPowerDeduction.RI × ℝ => (c.1, -c.2)) = fun c => -f c from funext neg, Multiset.sum_map_neg]
  linarith

theorem snd_multiset_sum (s : Multiset (ℤ × ℂ)) : s.sum.2 = (s.map Prod.snd).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem fst_multiset_sum (s : Multiset (ℤ × ℂ)) : s.sum.1 = (s.map Prod.fst).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem re_complexDet_eq_zero_of_small (P : ComplexParameter₅) (h : SmallC P) : (detComplex P).2.re = 0 := by
  unfold detComplex
  rw [snd_multiset_sum, re_multiset_map_sum]
  have e : (P.map fun a => (a.2).re).sum = -(P.map fun a => (a.2).re).sum := by
    conv_lhs => rw [← h.2, Multiset.map_map]
    rw [← Multiset.sum_map_neg]
    congr 1
  linarith

theorem complexDet_conj (P : ComplexParameter₅) : detComplex (P.map fun a => (-a.1, a.2)) = (-(detComplex P).1, (detComplex P).2) := by
  unfold detComplex
  ext
  · rw [fst_multiset_sum, fst_multiset_sum, Multiset.map_map, ← Multiset.sum_map_neg]; try rfl
  · rw [snd_multiset_sum, snd_multiset_sum, Multiset.map_map]; try rfl

end ArtinGaloisProofs.ConverseArchimedeanParameters
