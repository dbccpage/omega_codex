import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.FrobeniusNormRelation
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.NonintegralJInvariant
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.AdicHeckeCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RankOneForms
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.ClozelConjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.HeckeAvatarWeights
open ArtinAllFieldsProofs.Top DworkFamily.St ArtinAllFieldsProofs.P3_11

theorem pt_v {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {v : RamanujanSelberg.Pl K}
    (h : v.asIdeal = P.under (NumberField.RingOfIntegers K)) : (AutomorphicRepresentationsGL.ptk K P hP).v = v :=
  IsDedekindDomain.HeightOneSpectrum.ext ((AutomorphicRepresentationsGL.ptk K P hP).ov.trans h.symm)

theorem exists_padicAvatar_of_regular_algebraic {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] (χ : AutomorphicRepresentationsGL.Hecke K)
    (h : χ.cusp.IsRegularAlgebraic) : ∃ ψ : AbsGaloisRat → (Ql p)ˣ, IsGaloisCharacter K ψ ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal), (p : Zb) ∉ P →
      χ.Unr (AutomorphicRepresentationsGL.ptk K P hP).v → ∀ f : AbsGaloisRat, IsFrob K P f →
        ι (ψ f⁻¹ : Ql p) = χ.loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨ν, hν⟩ := LocalCoefficients.Gal.rChar χ _ (LocalCoefficients.Gal.alg_of_wt ha) ι
  have nz : ∀ g, ((ν g : AutomorphyLiftingStatement.Ol p) : Ql p) ≠ 0 := fun g e => (ν g).ne_zero (Subtype.ext e)
  refine ⟨fun g => Units.mk0 _ (nz g), ⟨fun x hx y hy => Units.ext (hν.rc.1.1 x hx y hy), hν.rc.1.2.2⟩,
    fun P hP hl u f hf => TotallyRealModularity.BaseChangeInfinitesimalCharacter.frob_mu hν.rc hP hl u hf⟩

theorem pure {K : Fld} [NumberField K] (χ : AutomorphicRepresentationsGL.Hecke K) :
    ∃ s : ℝ, ∀ v : AdelicSymplecticBasics.Pl K, ‖(χ.loc v (SymplecticTransfer.unif v) : ℂ)‖ = SymplecticTransfer.qv v ^ s := by
  obtain ⟨r, hr⟩ := (AutomorphicRepresentationsGL.heckeAbs K).2 χ |>.1
  refine ⟨-r, fun v => ?_⟩
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply, hr, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, Real.inv_rpow (SymplecticTransfer.residueCard_pos₃ v).le, Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ v).le]

theorem sat_eq {K : Fld} [NumberField K] (χ : AutomorphicRepresentationsGL.Hecke K) (v : AutomorphicTensorProduct.Pl K) (s : (χ.cusp.loc v).Sph) :
    AutomorphicTensorProduct.sat (χ.cusp.loc v) = {(χ.loc v (SymplecticTransfer.unif v) : ℂ)} :=
  CyclicBaseChange.A.UnitaryCuspFormDual.sat_char AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds χ v s

theorem unr_of {K : Fld} [NumberField K] (χ : AutomorphicRepresentationsGL.Hecke K) (v : AutomorphicTensorProduct.Pl K) (s : (χ.cusp.loc v).Sph) : χ.Unr v :=
  (LocalCoefficients.BaseChangeRankOne.one_loc χ v).sph.1 s

theorem esymm_self (s : Multiset ℂ) : s.esymm s.card = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

end ArtinAllFieldsLemmas.HeckeAvatarWeights
