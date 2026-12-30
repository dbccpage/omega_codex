import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.UnitarySupportParameter
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.CommonSubquotient
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.TwistsAndDuals
open NumberField Matrix DworkFamily.St
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_eq_of_rIso class_reindex iso_of_class_eq₂ dm_class_eq_card good_cl supp dm)
open BaseChangeAndInduction (Chr ch)
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ irred_of)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.TorusCuspidalSupport
open ArtinGaloisProofs.l3b

theorem ess_t {x : LocalCorrespondence.LF} (a : LocalCorrespondence.ArtinMapFamily) (ha : LocalCorrespondence.IsArt a) (V : LocalCorrespondence.WD x 1) (t : ℝ)
    (hu : ∀ w, ‖sc V w‖ = ‖((a x w : x.Kˣ) : x.K)‖ ^ t) : V.IsEssentiallyDiscreteParameter t := by
  refine ⟨⟨1, 0, V, ⟨one_pos, fun S _ => ?_⟩, by norm_num, 1, ?_, fun w => ?_⟩, fun w => ?_⟩
  · rcases eq_or_ne S ⊥ with h | h
    · exact Or.inl h
    · obtain ⟨b, hb, h0⟩ := S.ne_bot_iff.1 h
      refine Or.inr (eq_top_iff.2 fun c _ => ?_)
      have h00 : b 0 ≠ 0 := fun q => h0 (funext fun i => by rw [Subsingleton.elim i 0, q]; rfl)
      have : c = (c 0 / b 0) • b := funext fun i => by rw [Subsingleton.elim i 0]; simp [h00]
      rw [this]; exact S.smul_mem _ hb
  · refine eq_top_iff.2 (le_trans ?_ (le_iSup _ 0))
    intro b _; exact ⟨b, by simp⟩
  · simp [LocalCorrespondence.LF.nrm]
  · rw [Matrix.det_unique]
    have h1 := hu w
    simp only [sc] at h1
    have e := (ha x).2.1 w
    have hq : (0 : ℝ) < x.q := by
      exact_mod_cast Nat.pos_of_ne_zero fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    rw [e] at h1
    rw [show (default : Fin 1) = 0 from rfl, h1, LocalCorrespondence.LF.nrm]
    rw [show ((x.q : ℂ)) = ((x.q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hq]
    rw [← Real.rpow_intCast, ← Real.rpow_mul hq.le]
    congr 1
    simp

theorem normExponent_character {x : WeilDeligneTheory.Pt} {χ : Chr x} (hc : Continuous χ) {t : ℝ} (ht : ∀ u, ‖(χ u : ℂ)‖ = ‖(u : x.K)‖ ^ t) :
    LocalHarmonicAnalysis.GeometricLemma.nx (ch χ) = t :=
  AutomorphicTensorProduct.Ex.nx (by rw [BaseChangeAndInduction.dim_charClass hc]; exact one_pos) fun u => by rw [BaseChangeAndInduction.centralChar_charClass hc, BaseChangeAndInduction.dim_charClass hc, ht]; simp

theorem exponent_character_of_norm_eq {x : WeilDeligneTheory.Pt} {χ : Chr x} (hc : Continuous χ) {t : ℝ} (ht : ∀ u, ‖(χ u : ℂ)‖ = ‖(u : x.K)‖ ^ t) :
    LocalHarmonicAnalysis.ClassTwistDual.ex (ch χ) = t :=
  (BaseChangeAndInduction.Cv.exponent_eq_normalizedExponent (by rw [BaseChangeAndInduction.dim_charClass hc]; exact one_pos)).trans (normExponent_character hc ht)

end ArtinGaloisProofs.TorusCuspidalSupport
