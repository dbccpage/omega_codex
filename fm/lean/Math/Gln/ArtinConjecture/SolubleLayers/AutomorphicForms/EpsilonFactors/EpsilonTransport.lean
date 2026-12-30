import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.LocalProduct
import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.GammaFromParameter
import Gln.ArtinConjecture.GaloisFields.Adeles.Characters.PlacesAbove
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.FunctionalEquationTransport
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} {n N r : ℕ}
theorem EpsTr.exists_isom (w : RamanujanSelberg.Pl k) : ∃ I : Fr.FunctionalEquationTransport.Isom (LocalCorrespondence.lf (conjOf w)) (LocalCorrespondence.lf w),
    (∀ a : k, I.e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) ∧
    ∀ {n} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) n} {τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n}, L8.IsConjugateTransport₂ σ τ → I.Rel σ τ := by
  have ex : ∃ v, UnitaryTraceFormula.IsConjugatePlace w v := ⟨_, Fr.FunctionalEquationTransport.conjPl_iff.2 (AutomorphicRepresentationsGL.over_placeTransport _ w)⟩
  obtain ⟨I, h⟩ := Fr.FunctionalEquationTransport.exists_isom _ (Fr.FunctionalEquationTransport.conjPl_iff.1 (show UnitaryTraceFormula.IsConjugatePlace w (conjOf w) by rw [ArtinGalois.PW.conjOf, dif_pos ex]; exact ex.choose_spec))
  refine ⟨I, h, fun ⟨e, T, c, a, t⟩ => ?_⟩
  obtain rfl : e = I.e := DFunLike.coe_injective (((conjOf w).denseRange_algebraMap k).equalizer c I.cont (funext fun x => (a x).trans (h x).symm))
  exact ⟨T, t⟩

theorem EpsTr.psi_eq {x y} (I : Fr.FunctionalEquationTransport.Isom x y) {D : LocalCorrespondence.Ms y} {ψ : AddChar x.K Circle} (h : ψ.compAddMonoidHom I.e.symm.toAddMonoidHom = D.ψ) :
    ψ = (I.ms D).ψ := DFunLike.ext _ _ fun b => (congrArg ψ (I.e.symm_apply_apply b)).symm.trans (DFunLike.congr_fun h (I.e b))

theorem rankinSelbergEpsilon_transport (hP : Tf.FunctionalEquationPremises) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) (v : (places k).V) (h : (places k).split v) (r0 : 0 < r) (rN : r < N)
    {τb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) N} {τ₂ : LocalCorrespondence.Irr (g.Qs v h).x N} (hτ : L8.IsConjugateTransport₂ τb τ₂) (gτ : τ₂.Generic)
    {σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r} {σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r} (hσ : L8.IsConjugateTransport₂ σb σ₂) (gσ : σ₂.Generic) :
    ∃ D : LocalCorrespondence.Ms (LocalCorrespondence.lf (conjOf (g.Qs v h).w)), (g.Z r).ψl (conjOf (g.Qs v h).w) = D.ψ ∧
      ∀ s, rankinSelbergEpsilon (g.Qs v h).Dm τ₂ σ₂ s = rankinSelbergEpsilon D τb σb s := by
  obtain ⟨I, alg, rel⟩ := EpsTr.exists_isom (g.Qs v h).w
  exact ⟨I.ms (g.Qs v h).Dm, EpsTr.psi_eq I ((((LocalAveragingPieces.psiC_holds k g r v).1 h).2.2 I.e I.cont alg).trans (g.Qs v h).hDm.1.symm),
    fun s => (Fr.FunctionalEquationTransport.Isom.eps_eq _ (rel hτ) (rel hσ) s).symm⟩
end ArtinSoluble.X.L7
