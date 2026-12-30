import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part08
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part09
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part10
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part24
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part25
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryTraceFormula
namespace PolarisableRepresentation
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (Ql Ol gen IsRep IsHom)
open AutomorphicRepresentationsGL (Cusp Hecke RP)
open HilbertGaloisRepresentation.ContragredientRepresentation (T T_mem T_surj T_cont T_mem_Ine_inf_Gal T_frob PrimeImageInClosure under_Pm_eq isMaximal_of_under_eq)
open WeakGaloisSubfieldModel (rho rho_cont isSemisimpleRepresentation_rho)
section
variable {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (e : F ≃+* L)
  (E : AlgebraicClosure F ≃+* Qb)
  (h : ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a))
  {l N : ℕ} [Fact l.Prime] (R : AutomorphyLiftingStatement.Rep N (Ol l))
end
end PolarisableRepresentation
include hGA1 in
open PolarisableRepresentation SelfDualSubfieldModel WeakGaloisSubfieldModel in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.galPolTR_of (g : WeakGaloisRepresentationsOfCuspForms) : GaloisRepPolarisableTotallyReal := by
  intro K _ _ _ f e χ l _ ι hr hc hrel
  obtain ⟨L, nf, eq, E, h⟩ := HilbertGaloisRepresentation.ContragredientRepresentation.exists_pair K
  have tr : IsTotallyReal L := IsTotallyReal.ofRingEquiv eq
  obtain ⟨P, hU, hs, hi⟩ := SelfDualSubfieldModel.model1 eq f
  have I : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  have hreg : ∀ τ : L →+* ℂ, Multiset.card (P.inf τ) = f.n ∧ (P.inf τ).Nodup ∧
      ∀ z ∈ P.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((f.n : ℂ) - 1) / 2 := fun τ => by
    obtain ⟨l₀, h1, h2, h3⟩ := hr (τ.comp (eq : K →+* L))
    have e1 := hi _ l₀ h1
    have e2 : (τ.comp (eq : K →+* L)).comp (eq.symm : L →+* K) = τ := by ext x; simp
    rw [e2] at e1
    rw [e1]
    exact ⟨RamanujanSelberg.ParameterCardinality.inf_card h1, h2, h3⟩
  obtain ⟨ω, uω, sω, lω⟩ := GaloisRepBaseChangeInduction.hecke_of hc.1
  obtain ⟨s, hsg⟩ := hc.2
  let ωL : AutomorphicRepresentationsGL.Hecke L := GaloisRepBaseChangeInduction.tr eq.symm ω
  have uL : ∀ x, ‖(ωL.χ x : ℂ)‖ = 1 := fun x => uω _
  have vre : ∀ w : AutomorphicRepresentationsGL.RP L, ((ωL.re w (-1) : ℂˣ) : ℂ) = s := fun w => by
    rw [GaloisRepBaseChangeInduction.tr_re]
    exact sω _ s (hsg _ _)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ∀ w : AutomorphicRepresentationsGL.RP L, ωL.re w (-1) = (-1) ^ ε := by
    by_cases hn : Nonempty (AutomorphicRepresentationsGL.RP L)
    · obtain ⟨w₀⟩ := hn
      have sq : (ωL.re w₀ (-1)) ^ 2 = 1 := by
        rw [← map_pow]
        simp
      rcases AutomorphicRepresentationsGL.sq_eq_one_iff_of_ne_zero_unit sq with e1 | e1
      · exact ⟨0, fun w => Units.ext (by rw [vre, ← vre w₀, e1]; simp)⟩
      · exact ⟨1, fun w => Units.ext (by rw [vre, ← vre w₀, e1]; simp)⟩
    · exact ⟨0, fun w => (hn ⟨w⟩).elim⟩
  have hd : P.dual.tw ωL = P := by
    have u1 : (P.dual.tw ωL).Unitary := by
      obtain ⟨v⟩ : Nonempty (AutomorphicTensorProduct.Pl L) := inferInstance
      exact ((I.glob L f.n P.dual v f.pos).2.2.2.2.2.2.2.1 ωL).2 uL hU.dual
    refine PolarisedDeformation.kb2.cusp_injective_isobaric_singleton (BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ L _ _ (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ f.pos u1) (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ f.pos hU) ?_)
    filter_upwards [(AutomorphicRepresentationsGL.plE eq.symm).symm.injective.tendsto_cofinite.eventually hrel] with w hw
    obtain ⟨a, c, s1, s2, s3⟩ := hw
    obtain ⟨p1, p2⟩ := hs _ a s1
    obtain ⟨u1', u2⟩ := lω _ c s2
    obtain ⟨t1, t2⟩ := GaloisRepBaseChangeInduction.tr_unr eq.symm u1'
    rw [Equiv.apply_symm_apply] at p1 p2 t1 t2
    have sd := BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp P f.pos hU w p1
    have st := PolarisableRepresentation.sph_tw I f.pos hU.dual sd.1 t1
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    show AutomorphicTensorProduct.sat ((P.dual.tw ωL).loc w) = AutomorphicTensorProduct.sat (P.loc w)
    have t3 : ((ωL.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = c := by
      rw [← u2]
      exact congrArg Units.val t2
    rw [st.2, sd.2, p2, t3, Multiset.map_map]
    conv_rhs => rw [← s3]
    exact Multiset.map_congr rfl fun z _ => mul_comm _ _
  obtain ⟨R, hR, hS, hF⟩ := (FurtherClosedImplications.GaloisRepImplications.BaseChangeLifting.int_tr hGA1) g ι f.pos hU hreg uL hε hd
  refine ⟨rho eq E h R hR.1, rho_cont eq E h R hR, isSemisimpleRepresentation_rho eq E h R hR.1 hS, fun v a hl ha => ?_⟩
  obtain ⟨p, q⟩ := hs v a ha
  exact loc_e eq E h R ι hR.1 e (fun w o hw hw' => hF w o hw hw') a hl p q
end UnitaryTraceFormula
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (Ql Ol gen IsRep IsHom)
open AutomorphicRepresentationsGL (Cusp Hecke CP RP)
open HilbertGaloisRepresentation.ContragredientRepresentation (T T_mem T_surj T_cont T_mem_Ine_inf_Gal T_frob PrimeImageInClosure under_Pm_eq isMaximal_of_under_eq)
open WeakGaloisSubfieldModel (rho rho_cont isSemisimpleRepresentation_rho)
section
variable {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (e : F ≃+* L)
  (E : AlgebraicClosure F ≃+* Qb)
  (h : ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a))
  {l N : ℕ} [Fact l.Prime] (R : AutomorphyLiftingStatement.Rep N (Ol l))
end
end GaloisRepBaseChangeInduction
include hGA1 in
open GaloisRepBaseChangeInduction in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.galPolCM_of (g : WeakGaloisRepresentationsOfCuspForms) : GaloisRepPolarisableCM := by
  intro K _ _ _ f e χ l _ ι hr hc hrel
  obtain ⟨L, nf, eL, E, h⟩ := HilbertGaloisRepresentation.ContragredientRepresentation.exists_pair K
  have cm : IsCMField L := GT.Tr.cm_of eL.symm
  obtain ⟨P, hU, hs, hi⟩ := WeakGaloisSubfieldModel.model1 eL f
  obtain ⟨hχ, s, hsg⟩ := hc
  obtain ⟨ω₀, u₀, s₀, S₀⟩ := hecke_of hχ
  let σ := sg eL
  let ω : AutomorphicRepresentationsGL.Hecke (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) := tr σ ω₀
  have uω : ∀ x, ‖(ω.χ x : ℂ)‖ = 1 := fun x => u₀ _
  have hk := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L
  have uψ : ∀ x, ‖((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hk ω).χ x : ℂ)‖ = 1 := fun x => uω _
  have rel : P.cj (IsCMField.complexConj L).toRingEquiv = P.dual.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hk ω) := by
    refine rel_tw f.pos hU uψ ?_
    filter_upwards [(AutomorphicRepresentationsGL.plE eL.symm).symm.injective.tendsto_cofinite.eventually hrel, LocalCoefficients.BaseChangeRankOne.unr_ae (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hk ω)] with w hw hu
    obtain ⟨a, c, s1, s2, s3⟩ := hw
    have ep : AutomorphicRepresentationsGL.plE eL.symm ((AutomorphicRepresentationsGL.plE eL.symm).symm w) = w := Equiv.apply_symm_apply _ _
    obtain ⟨p1, p2⟩ := hs _ _ s1
    rw [ep] at p1 p2
    have cj := WeakGaloisSubfieldModel.conjPl_tr eL ((AutomorphicRepresentationsGL.plE eL.symm).symm w)
    rw [ep] at cj
    obtain ⟨p3, p4⟩ := hs _ _ (s3 _ cj)
    rw [Equiv.apply_symm_apply, UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at p3 p4
    obtain ⟨u1, u2⟩ := S₀ _ _ s2
    obtain ⟨u3, u4⟩ := tr_unr σ u1
    have ue := under_eq eL ((AutomorphicRepresentationsGL.plE eL.symm).symm w)
    rw [ep] at ue
    have fd := fd_eq' (L := L) eL ((AutomorphicRepresentationsGL.plE eL.symm).symm w)
    rw [ep] at fd
    have t := BaseChangeAndInduction.tw_const (h := hk) (v := AutomorphicRepresentationsGL.plE σ _) ue.symm ω u3
    refine ⟨a, c ^ ((AutomorphicRepresentationsGL.plE eL.symm).symm w).asIdeal.inertiaDeg (𝓞 (maximalRealSubfield K)), p1, p2, p3, p4, hu, ?_⟩
    rw [t, u4, u2, fd]
  have hreg : ∀ τ, Multiset.card (P.inf τ) = f.n ∧ (P.inf τ).Nodup ∧ ∀ z ∈ P.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((f.n : ℂ) - 1) / 2 := fun τ' => by
    obtain ⟨l', h1, h2, h3⟩ := hr (τ'.comp (eL : K →+* L))
    have e1 := hi _ l' h1
    have e2 : (τ'.comp (eL : K →+* L)).comp (eL.symm : L →+* K) = τ' := by ext x; simp
    rw [e2] at e1
    rw [e1]
    exact ⟨RamanujanSelberg.ParameterCardinality.inf_card h1, h2, h3⟩
  have hre : ∀ τ, ∀ z ∈ P.inf τ, z.im = 0 := fun τ z hz => by
    obtain ⟨m, hm⟩ := (hreg τ).2.2 z hz
    have := congrArg Complex.im hm
    simpa using this
  have hne : ∀ τ, P.inf τ ≠ 0 := fun τ h0 => by
    have := (hreg τ).1
    rw [h0] at this
    have := f.pos
    simp_all
  have hp := pos_of hk f.pos uω rel hre hne
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ∀ w : AutomorphicRepresentationsGL.RP (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L), ω.re w (-1) = (-1) ^ ε := by
    have base : ∀ w : AutomorphicRepresentationsGL.RP (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L), ((ω.re w (-1) : ℂˣ) : ℂ) = s ∧ s ^ 2 = 1 := fun w => by
      have e1 := s₀ ((AutomorphicRepresentationsGL.rpE σ).symm w) s fun g => hsg _ _ g
      have e2 : (ω.re w (-1)) ^ 2 = 1 := by rw [← map_pow]; simp
      have e3 : ((ω.re w (-1) : ℂˣ) : ℂ) = s := by rw [tr_re]; exact e1
      refine ⟨e3, ?_⟩
      rw [← e3, ← Units.val_pow_eq_pow_val, e2]; rfl
    by_cases h1 : s = 1
    · exact ⟨0, fun w => Units.ext (by simp [(base w).1, h1])⟩
    · refine ⟨1, fun w => Units.ext ?_⟩
      have e4 : s = -1 := by
        have := (base w).2
        have e5 : (s - 1) * (s + 1) = 0 := by linear_combination this
        rcases mul_eq_zero.1 e5 with e6 | e6
        · exact absurd (sub_eq_zero.1 e6) h1
        · exact eq_neg_of_add_eq_zero_left e6
      simp [(base w).1, e4]
  obtain ⟨θ, θu, θc, -, θr⟩ := theta hk (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two L) ω uω ε hε hp e ∅ (by simp)
  have hQ : (P.tw θ).IsRegularAlgebraicConjSelfDual := ⟨regularAlgebraic_twist_of_half_integral hreg θc, conj_twist_eq_dual hk rel θr⟩
  obtain ⟨R, hR, hS, hF⟩ := (FurtherClosedImplications.GaloisRepImplications.GaloisRepBaseChangeInduction.core hGA1) g ι f.pos P hU θ θu e θc hQ
  refine ⟨WeakGaloisSubfieldModel.rho eL E h R hR.1, WeakGaloisSubfieldModel.rho_cont eL E h R hR, WeakGaloisSubfieldModel.isSemisimpleRepresentation_rho eL E h R hR.1 hS, fun v a hl ha => ?_⟩
  obtain ⟨p, q⟩ := hs v a ha
  exact GaloisRepBaseChangeInduction.inertia_and_frobenius_charpoly_at_place eL E h R ι hR.1 f.pos e (fun w o hw hw' => hF w o hw hw') a hl p q
end UnitaryTraceFormula
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.all_of (s : TwistedTraceFormula.TwistedTraceIdentityCMField) : GalWeak ∧ ConjSelfDualGaloisRep.GalWeak ∧ GaloisRepSelfDualTotallyReal ∧ GaloisRepPolarisableTotallyReal ∧ GaloisRepPolarisableCM :=
  have h := spec_of s
  ⟨(FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galWeak hGA1) h, (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galWeakB hGA1) h, (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galWeakTR hGA1) h, (FurtherClosedImplications.GaloisRepImplications.galPolTR_of hGA1) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) h), (FurtherClosedImplications.GaloisRepImplications.galPolCM_of hGA1) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) h)⟩
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField
noncomputable section
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.rationalityWeakReduction_holds : RationalityWeakReduction := fun I hD hR hG => RationalityImaginaryTower.ratW_of qF (FurtherClosedImplications.GaloisRepImplications.bCQ hGA1) pLC (FurtherClosedImplications.GaloisRepImplications.conjugateSelfDualPolarisation_holds hGA1) I hD hR hG
end UnitaryTraceFormula
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
namespace SpectralExpansionConsequences
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.ratD (s : TwistedSpectralExpansion) : DefiniteFormHeckeRationality := rationalityDefiniteReduction_holds ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s) (FurtherClosedImplications.GaloisRepImplications.locc' hGA1)
end SpectralExpansionConsequences
namespace SpectralExpansionConsequences
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.ratW (s : TwistedSpectralExpansion) : CuspFormHeckeRationality := (FurtherClosedImplications.GaloisRepImplications.rationalityWeakReduction_holds hGA1) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.down hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.ratD hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) s)
end SpectralExpansionConsequences
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.rat_of (s : TwistedTraceFormula.TwistedTraceIdentityCMField) : Rational := rational_of ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.ratW hGA1) (spec_of s))
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
include htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.spec : TwistedSpectralExpansion := spec_of htwistedSpectral
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.galWeak : GalWeak := ((FurtherClosedImplications.GaloisRepImplications.all_of hGA1) htwistedSpectral).1
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.galWeakB : ConjSelfDualGaloisRep.GalWeak := ((FurtherClosedImplications.GaloisRepImplications.all_of hGA1) htwistedSpectral).2.1
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.galWeakTR : GaloisRepSelfDualTotallyReal := ((FurtherClosedImplications.GaloisRepImplications.all_of hGA1) htwistedSpectral).2.2.1
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.galPolTR : GaloisRepPolarisableTotallyReal := ((FurtherClosedImplications.GaloisRepImplications.all_of hGA1) htwistedSpectral).2.2.2.1
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.galPolCM : GaloisRepPolarisableCM := ((FurtherClosedImplications.GaloisRepImplications.all_of hGA1) htwistedSpectral).2.2.2.2
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.rational : Rational := (FurtherClosedImplications.GaloisRepImplications.rat_of hGA1) htwistedSpectral
namespace Top
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.in1 : SpectralInputs := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.up : Up := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.up hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.down : Down := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.down hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.galW : WeakGaloisRepresentationsOfCuspForms := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.galoisTotallyRealSelfDual_holds₃ : GaloisTotallyRealSelfDual := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galoisTotallyRealSelfDual_holds₂ hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.galoisPrincipalSeriesSplit_holds₃ : GaloisPrincipalSeriesSplit := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galoisPrincipalSeriesSplit_holds₂ hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
end Top
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.main : GalWeak ∧ ConjSelfDualGaloisRep.GalWeak ∧ GaloisRepSelfDualTotallyReal ∧ GaloisRepPolarisableTotallyReal ∧ GaloisRepPolarisableCM ∧ Rational ∧ UnitaryFundamentalLemma ∧ UnitOrbitalIntegralBasics :=
  ⟨(FurtherClosedImplications.GaloisRepImplications.galWeak hGA1 htwistedSpectral), (FurtherClosedImplications.GaloisRepImplications.galWeakB hGA1 htwistedSpectral), (FurtherClosedImplications.GaloisRepImplications.galWeakTR hGA1 htwistedSpectral), (FurtherClosedImplications.GaloisRepImplications.galPolTR hGA1 htwistedSpectral), (FurtherClosedImplications.GaloisRepImplications.galPolCM hGA1 htwistedSpectral), (FurtherClosedImplications.GaloisRepImplications.rational hGA1 htwistedSpectral), fl, unitOrbitalIntegralBasics_holds⟩
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.LiftingStatements
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.LiftingStatements₂.liftS (s : UnitaryTraceFormula.TwistedSpectralExpansion) : Lift := lift_of ((FurtherClosedImplications.LF.E.automorphy_lifting_step_cm hGA1 hCRe) s) ((FurtherClosedImplications.LF.E.automorphy_lifting_split_cm hGA1 hCRe) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) s)
end AutomorphyLifting.LiftingStatements
end
