import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Lemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.IwahoriTraceDiamonds
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL localComponentGL)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel)
set_option linter.unusedSectionVars false
noncomputable section
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

namespace ArtinAllFieldsLemmas.BettiHarmonicTwistedHecke

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E]

theorem abs_det_locGL {N : ℕ} (w : Pl E) (x : AutomorphicComparison.GLv (Fin N) w) : ArtinGaloisProofs.cohn.abD (localToAdelicGL w x) = ‖x.val.det‖ := by
  have h3 : ∀ u : Pl E, AutomorphicRepresentationsGL.ev u (Matrix.GeneralLinearGroup.det (localToAdelicGL w x)).val = (localComponentGL u (localToAdelicGL w x)).val.det :=
    fun u => RingHom.map_det _ _
  rw [ArtinGaloisProofs.cohn.absDet_eq_finiteAbs_det, AutomorphicRepresentationsGL.abF, finprod_eq_single _ w fun u hu => ?_]
  · rw [h3, Classicality.LocalComponentDiagonalElements.cmp_loc]
  · rw [h3, Classicality.LocalComponentDiagonalElements.cmp_loc_ne hu]; simp

theorem phi_dbl {G G' H : Type} [Group G] [Group G'] [Group H] (e : G' ≃* G) (j : H →* G) (K : Subgroup H) (δ : H) :
    AutomorphicCohomology.CohomologyPullbackLevel.phi e (ArithmeticGroupCohomology.dbl ℂ j K δ) = ArithmeticGroupCohomology.dbl ℂ (e.symm.toMonoidHom.comp j) K δ := by
  unfold ArithmeticGroupCohomology.dbl
  rw [show ⇑(AutomorphicCohomology.CohomologyPullbackLevel.phi e) = ⇑(AutomorphicCohomology.CohomologyPullbackLevel.phi e).toAddEquiv from rfl]
  rw [AddEquiv.map_finsum]
  refine finsum_congr fun h => ?_
  rw [AddEquiv.map_finsum]
  exact finsum_congr fun _ => by
    show AutomorphicCohomology.CohomologyPullbackLevel.phi e (MonoidAlgebra.single _ _) = _
    rw [MonoidAlgebra.domCongr_single]; rfl

theorem twisted_heckeOperator_sub_mem_ideal (n : ℕ) (m : Pl E → ℕ) {T : Type} [CommRing T] [Algebra ℂ T]
    (a : (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m).Act T) (ex : ℝ) (a' : (pulledBackGeneralLinearLevel (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m)).Act T)
    (ha' : ∀ t g, (a'.op t).coeff g = (a.op t).coeff (eN E n g) *
      ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, eN E n g) : AutomorphicRepresentationsGL.GA E _)) ^ (-ex / 2) : ℝ) : ℂ))
    {S : Finset (Pl E)} (hL : ArtinGalois.RCt.IsLevelOutsideGL (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m) S) (w : Pl E) (e : Fin (n + 1) → ℤ) (t : T)
    (ht : a.op t - ThetaMeasures.ut (n + 1) m w e ∈ (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m).ideal) :
    algebraMap ℂ (MonoidAlgebra ℂ (GfN E n)) (ThetaMeasures.detNormTwistFactor ex w e) * a'.op t - ThetaMeasures.tG m w e
      ∈ (pulledBackGeneralLinearLevel (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m)).ideal := by
  obtain ⟨J, hJ, hJK, -⟩ := hL.prod
  have hab : ∀ u ∈ (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m).K, ArtinGaloisProofs.cohn.abD u = 1 := fun u hu =>
    ArtinGaloisProofs.cohn.absDet_eq_one_of_integral (fun w => (hJ.1 w).2) (hJK ▸ hu)
  have hK : ∀ u ∈ (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m).K, (ArtinGaloisProofs.cohn.nu E (n + 1) (ex / 2))⁻¹ u = 1 := fun u hu => Units.ext (by
    rw [MonoidHom.inv_apply, ArtinGaloisProofs.cohn.nu_inv_val, hab u hu]
    simp)
  have hloc : ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (n + 1) (m w), localToAdelicGL w h ∈ (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m).K := fun h hh =>
    Subgroup.mem_iInf.2 fun v => by
      show localComponentGL v (localToAdelicGL w h) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (n + 1) (m v)
      by_cases hv : v = w
      · subst hv; rw [Classicality.LocalComponentDiagonalElements.cmp_loc]; exact hh
      · rw [Classicality.LocalComponentDiagonalElements.cmp_loc_ne hv]; exact one_mem _
  have hop : a'.op t = AutomorphicCohomology.CohomologyPullbackLevel.phi (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv
      (AutomorphicCohomology.CharacterTwistCohomology.twist (ArtinGaloisProofs.cohn.nu E (n + 1) (ex / 2))⁻¹ (a.op t)) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [ha', MonoidAlgebra.coeff_domCongr]
    erw [AutomorphicCohomology.CharacterTwistCohomology.twist_coeff]
    rw [MonoidHom.inv_apply, ArtinGaloisProofs.cohn.nu_inv_val, mul_comm, neg_div]
    rfl
  have h1 := AutomorphicCohomology.CohomologyPullbackLevel.phi_ideal (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv _
    (AutomorphicCohomology.CharacterTwistCohomology.twist_ideal _ _ hK ht)
  rw [map_sub, map_sub, ← hop] at h1
  have h2 := Ideal.mul_mem_left (pulledBackGeneralLinearLevel (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m)).ideal
    (algebraMap ℂ (MonoidAlgebra ℂ (GfN E n)) (ThetaMeasures.detNormTwistFactor ex w e)) h1
  have hd : AutomorphicCohomology.CharacterTwistCohomology.twist (ArtinGaloisProofs.cohn.nu E (n + 1) (ex / 2))⁻¹ (ThetaMeasures.ut (n + 1) m w e) =
      (ThetaMeasures.detNormTwistFactor ex w e)⁻¹ • ThetaMeasures.ut (n + 1) m w e := by
    unfold ThetaMeasures.ut
    rw [WeightedShifting.HeckeDoubleCosetTwist.dbl_twist _ _ _ (fun h hh => Units.ext ?_)]
    · congr 1
      rw [MonoidHom.inv_apply, ArtinGaloisProofs.cohn.nu_inv_val, abs_det_locGL, SymplecticTransfer.norm_det_tμ, ThetaMeasures.detNormTwistFactor,
        ← Real.rpow_intCast, ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ w).le]
      rw [← Complex.ofReal_inv, ← Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ w).le]
      congr 2
      push_cast
      ring
    · rw [MonoidHom.inv_apply, ArtinGaloisProofs.cohn.nu_inv_val, hab _ (hloc h hh)]
      simp
  have hne : ThetaMeasures.detNormTwistFactor ex w e ≠ 0 := by
    rw [ThetaMeasures.detNormTwistFactor]
    exact_mod_cast (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ w) _).ne'
  rw [hd, map_smul] at h2
  unfold ThetaMeasures.ut at h2
  rw [phi_dbl, mul_sub, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul] at h2
  exact h2

end ArtinAllFieldsLemmas.BettiHarmonicTwistedHecke
