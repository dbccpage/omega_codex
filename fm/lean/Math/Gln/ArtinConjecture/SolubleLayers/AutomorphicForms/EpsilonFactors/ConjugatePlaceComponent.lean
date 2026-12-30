import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.LocalProduct
import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.GammaFromParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.ConjugateDual02
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} {n N r : ℕ}
namespace EpsDual
open ArtinGaloisProofs.LocalConjugateSelfDuality ArtinGaloisProofs.SplitTateLocalConstantDuality

theorem symm_cont {F : Type} [Field F] [NumberField F] (c : F ≃+* F) (w) : Continuous (AutomorphicRepresentationsGL.completionTransportEquiv c w).symm :=
  (AddMonoidHomClass.isometry_of_norm _ fun x => by rw [← AutomorphicRepresentationsGL.norm_completionTransportEquiv (σ := c) w, RingEquiv.apply_symm_apply]).continuous

theorem tempered_dual₂ {x : LocalCorrespondence.LF} {V U : LocalCorrespondence.WD x n} (d : V.IsDual U) (t : V.IsTemperedParameter) : U.IsTemperedParameter := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  rw [(WeilDeligneDictionary.Fin1.parameterTemperedCompat_holds x M n _).1] at t ⊢
  rw [(WeilDeligneDictionary.Fin1.pDual x M n V U).1 d]
  exact Multiset.forall_mem_map_iff.2 fun b m => neg_eq_zero.2 (t b m)

set_option backward.isDefEq.respectTransparency false in
theorem exists_transport_isDual (f : RamanujanSelberg.Form k) (hf : UnitaryTraceFormula.ConjSelfDual f) {w w' : RamanujanSelberg.Pl k} (e : AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv w' = w)
    {σ σb} (l : ArtinGalois.Aut.Loc w f.φ σ) (lb : ArtinGalois.Aut.Loc w' f.φ σb) : ∃ τ, L8.IsConjugateTransport₂ σb τ ∧ σ.IsDual τ := by
  subst e
  refine ⟨cjI _ σb, ⟨(AutomorphicRepresentationsGL.completionTransportEquiv _ w').symm, .refl ℂ σb.V, symm_cont _ w',
    fun b => (RingEquiv.symm_apply_eq _).2 ?_,
    fun x y => congrArg (σb.π · y) (ArtinGaloisProofs.F8B_tw.localTransport_localTransportInv _ w' x).symm⟩,
    iso_dual (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.loc_uniq f.2 f.φ f.cusp _ σ _ l (localComponent_conjugateDual f _ l.1 (eventually_satake_inv_of_conjSelfDual f hf) w' σb lb)) (transposeInverseTwist_isDual _)⟩
  change AdelicSymplecticBasics.toV w' b = AutomorphicRepresentationsGL.completionTransportEquiv _ w' (AdelicSymplecticBasics.toV _ (IsCMField.complexConj k b))
  rw [AutomorphicRepresentationsGL.completionTransportEquiv_toV]; simp
end EpsDual

theorem member_dual (hP : Tf.FunctionalEquationPremises) (hk : BaseField k) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {Tw : Tower2 k} (hN : Tw.N = 2 * n + 1)
    {i : ArtinGalois.PW.Fam Tw} {t} (ht : t ∈ i.2.1) {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} {hφ}
    (hm : Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩) (v : (places k).V) (h : (places k).split v)
    {τ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)} (hτ : ArtinGalois.Aut.Loc (g.Qs v h).w φ τ) (tp : (rr _ _ τ).IsTemperedParameter) :
    ∃ (τb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (2 * n + 1)) (τ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)),
      ArtinGalois.Aut.Loc (conjOf (g.Qs v h).w) φ τb ∧ L8.IsConjugateTransport₂ τb τ₂ ∧ (rr _ _ τ₂).IsTemperedParameter ∧ τ.IsDual τ₂ := by
  obtain ⟨τb, lb, -⟩ := ((hP.1.compF a ε rr hL k ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ hτ.1).1 (conjOf (g.Qs v h).w)).1
  obtain ⟨τ₂, tr, d⟩ := EpsDual.exists_transport_isDual _ hm.1.2.2.2.2 (ArtinGaloisProofs.LocalConjugateSelfDuality.placeMap_complexConj_conjOf _) hτ lb
  exact ⟨τb, τ₂, lb, tr, EpsDual.tempered_dual₂ (hL.2.2.dual _ _ _ _ d) tp, d⟩
end ArtinSoluble.X.L7
