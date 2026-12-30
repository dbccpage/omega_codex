import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.Axioms
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.CuspConditionTransport
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.ReindexSubmodule
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.GroupRingAction
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.ResidueFieldMap
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.WittDiscreteValuation
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.FiniteDimensional

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem cover_statement_of_level_statement_of_witt (hR1 : R1) (hR1c : R1c) (hBL2 : FrobeniusLevelData.LevelSubmoduleStatementDVR) : GaloisModelSubmoduleStatement := by
  intro p _ K _ X _ hX om hom ist b y Fs th hyb hMD Kt hfdK hgal hfun hmd hSS Gt hGt rd act hu hG
    κ n0 x0 hgood n hn E' hE1 hE2
  haveI : Finite X.k := hX.1
  haveI := isLocalRing_Wkk_succ X hX om hR1 κ
  have hy : rd κ (Gt.D (κ + 1)).y = (algebraMap K Kt y) := (hG κ).2.1
  have hp0 : ((rd κ).comp (algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1))))
      (Ideal.Quotient.mk _ (p : WittRingOfSource X om)) = 0 :=
    ((hG κ).2.2.2.1 _).mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨rb, hrb, hr⟩ := exists_residueField_hom_range_eq X hX om hR1 κ (E := Kt) ((rd κ).comp (algebraMap _ _)) hp0
    (fun w a hw => (hG κ).2.2.1 w a hw)
  letI : Algebra (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt := rb.toAlgebra
  obtain ⟨eq⟩ := nonempty_residueField_truncatedWitt_equiv X hX om hR1 κ
  have hq : qq X = Nat.card (IsLocalRing.ResidueField (Wkk X om (κ + 1))) :=
    (Nat.card_congr eq.toEquiv).symm
  have hL : ((IntermediateField.adjoin (IsLocalRing.ResidueField (Wkk X om (κ + 1)))
      {rd κ (Gt.D (κ + 1)).y} : IntermediateField _ Kt) : Set Kt) =
      (IntermediateField.adjoin X.k {(algebraMap K Kt y)} : IntermediateField X.k Kt) := by
    rw [hy]; exact intermediateField_adjoin_coe_eq_of_range_eq hr _
  have hD0 := map_eval_teichmullerRootPolynomial X hX om (κ + 1) Fs (rd κ) (fun a _ => (hG κ).2.2.1 _ a rfl) (Gt.D (κ + 1)).y
  rw [hy] at hD0
  obtain ⟨tht, htht⟩ := hmd
  haveI : FiniteDimensional (IntermediateField.adjoin X.k {(algebraMap K Kt y)}) Kt := finiteDimensional_of_adjoin_pair_eq_top _ tht htht.2.2.1
  have hAx := coverLevelData_ax X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs) Fs (fun i => algebraMap K Kt (X.h i)) hX hR1 hG hGt (fun c => hrb c) hr hy hD0
    (teichmullerRootPolynomial_monic X hX om (κ + 1) Fs) (isUnit_teichmullerRootPolynomial_coeff_zero X hX om (κ + 1) Fs hMD.2.1) hfun hSS
  obtain ⟨hdvr, hirr⟩ := wittRing_isDiscreteValuationRing_and_irreducible X hX om hom hR1 hR1c
  have hDVR : (CoverLevelData X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs)).HasDVR :=
    ⟨WittRingOfSource X om, inferInstance, inferInstance, hdvr, (p : WittRingOfSource X om), hirr, RingEquiv.refl _, rfl⟩
  have hyD := coverLevelData_yD_eq_Ey X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs) Fs hy hD0
  have hgM := coverLevelData_good_of_isGoodExponent X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs) Fs (fun i => algebraMap K Kt (X.h i)) hG hr hy hyD n0 x0 hgood
  have hH : ∀ i, Gt.H (κ + 1) i = (hu (κ + 1) i : Gt.A (κ + 1)) ^ (qq X ^ κ) :=
    fun i => ((hG κ).2.2.2.2.2.2.2.2.2.2.1 i).1
  have hEf := coverLevelData_thetaFixedPoints_eq X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs) hH n0 x0
  have hE1' : ∀ m ∈ E', ∀ c, m c ∈ (CoverLevelData X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs)).LevelThetaFixedPoints n0 (fun j => x0 ((IndexEquivFin X).symm j)) := by
    rw [hEf]; exact hE1
  have hTh : (CoverLevelData X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs)).ThetaOperator₂ n0 (fun j => x0 ((IndexEquivFin X).symm j)) = LevelThetaOperator X om Gt ist κ n0 x0 :=
    funext fun i => funext fun a => coverLevelData_theta_eq_levelThetaOperator X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs) hH n0 x0 i a
  have hist' : (fun j => x0 ((IndexEquivFin X).symm j)) (CoverLevelData X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs)).ist = x0 ist := by
    show x0 ((IndexEquivFin X).symm (IndexEquivFin X ist)) = _
    rw [Equiv.symm_apply_apply]
  have hE2' : ∀ l : List ℕ, (∀ i ∈ l, i < (CoverLevelData X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs)).q ^ n0) → ∀ m ∈ E',
      (fun c => (CoverLevelData X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs)).ThetaOperator₂ n0 (fun j => x0 ((IndexEquivFin X).symm j)) ((fun j => x0 ((IndexEquivFin X).symm j)) (CoverLevelData X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs)).ist)
        (l.foldr (fun i a => (CoverLevelData X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs)).ThetaOperator₂ n0 (fun j => x0 ((IndexEquivFin X).symm j)) i a) (m c))) ∈ E' := by
    intro l hl m hm
    rw [hTh, hist']
    exact hE2 l (fun i hi => by rw [hq]; exact hl i hi) m hm
  obtain ⟨Is, hIs1, hIs2⟩ := hBL2 (CoverLevelData X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs)) hAx hDVR n0 (fun j => x0 ((IndexEquivFin X).symm j)) hgM n hn E' hE1' hE2'
  refine ⟨(fun i => fun de => i ((ScalingAutomorphismEquiv X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs) Fs (fun i => algebraMap K Kt (X.h i)) hG hr).symm de)) '' Is, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ et het
    rw [coverLevelData_galoisSumAction_eq X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs) Fs (fun i => algebraMap K Kt (X.h i)) hG hr i et]
    exact hIs1 i hi et (by rw [coverLevelData_submodule_eq_reindex X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs) hH n0 x0]; exact het)
  · intro m hm
    obtain ⟨D, hD, hcl⟩ := hIs2 m hm
    refine ⟨D, hD, AddSubmonoid.closure_mono ?_ hcl⟩
    rintro _ ⟨i, hi, a, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, a, (coverLevelData_galoisSumAction_eq X om Gt Kt (algebraMap K Kt y) ist b rd act hu κ hq hL (TeichmullerRootPolynomial X hX om (κ + 1) Fs) Fs (fun i => algebraMap K Kt (X.h i)) hG hr i a).symm⟩

end Hzk
end G
end PadicSections
