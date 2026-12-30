import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.Automorphy

open RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem endLift : EndLift := by
  have mn := dirichletMeanRulesImplication_holds s_chr
  have dg := s_deg mn
  have wa := cuspidalSumRulesImplication_holds mn s_chr
  have ofE := formOfEigenformImplication_holds (s_cen s_den) cuspConstantTermsVanish_holds
  refine ⟨fun F => FunctorialLifts₂.lifts (mn ℚ) (s_chr ℚ) (rationalFieldConclusion_holds F).2.1 (FunctorialLifts₂.automorphy_rat eigenformOfFormStatement_holds ofE (wa ℚ) (towerFieldConclusionImplication_holds (rationalFieldConclusion_holds F).2.1).1 F), fun F => ?_⟩
  have im := inducedMeansImplication_holds mn dg
  have wp := distinctTwistsImplication_holds mn s_chr wa
  have uq := systemUniquenessImplication_holds mn dg s_chr wa im wp (s_sep dg s_chr (s_fam s_fg))
  have chi := s_chi dg s_chr wa
  have mt := s_match mn s_chr wa wp (s_avg mn) uq chi
  have rg := s_ring dg s_chr im (s_split s_uni mn dg s_dec.2 (s_ad s_dec.1 s_dec.2) (s_abel mn dg)) (rationalParametersImplication_holds eigenformOfFormStatement_holds ofE wa)
  have fl := (towerFieldConclusionImplication_holds (rationalFieldConclusion_holds F.toFrame).2.1).1
  have gal : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → Lifts K := fun K _ _ _ i b =>
    have R := rg F.toFrame2 K fl
    have fK : AllRanksTemperedAE K := (unit_moduli_pass_along_extensions ℚ K).1 i fl
    FunctorialLifts₂.lifts (mn K) (s_chr K) ((endTower F.toFrame2).2.1 K i b).1 (FunctorialLifts₂.autK F K (mt K _ R fl fK i) fun _ => desc mn dg wa wp uq chi mt R fl fK i b)
  refine ⟨?_, gal, fun ac K _ _ _ s => ?_⟩
  · have : IsGalois ℚ GaussianRationalField := @IsCyclotomicExtension.isGalois {4} ℚ GaussianRationalField _ _ _ (by convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim _ _)
    obtain ⟨i, b⟩ := s_gauss eigenformOfFormStatement_holds s_eig dg wa rg F.toFrame2 fl
    exact gal GaussianRationalField i b
  · obtain ⟨i, b⟩ := (s_tow ac ℚ fun _ h _ => h).2.2 K s
    exact gal K i b

end GeneralLinearForms.LanglandsGroupStatements
