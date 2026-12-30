import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Basic

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem logCoeffVectorsExistence_of_artinHasse (h1 : TiltExistence p) (h2 : TiltIsAlgClosed p) (h3 : TiltModulesFree p) (h4 : TiltFrameExistence p)
    (h5 : LatticeStatement p) (h6 : ArtinHasseIntegrality p) (h7 : ArtinHasseCurveStep p) (h8 : ConsequenceOfArtinHasseIntegrality p) (hF : FrameExistence p) :
    LogCoeffVectorsExistence p := by
  intro K _ _ _ _ _ h g b hp hb
  obtain ⟨E, _, _, _, _, _, ⟨T⟩⟩ := h1 K hp
  haveI : IsAlgClosed E := h2 K E T
  obtain ⟨G, Gi, hN⟩ := h3 K E T h (Submodule.span K (Set.range b))
  obtain ⟨f, fi, hf⟩ := h4 hF K E T h _ G Gi hN
  obtain ⟨x, hli, hsp, hos, norms_le_uniformBound⟩ := h5 K E T h g b G Gi f fi hb hN hf
  exact ⟨fun i n l => T.thetaFrobeniusIterate n (x i l), hli, hsp, hos, fun i l => h7 h6 K E T (x i l),
    h8 h6 K E T h g _ hli norms_le_uniformBound⟩

theorem discAll_of (hD : DiscStatement p) (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G)
    (hN : W4Norm S) : DiscAll S := by
  obtain ⟨ta, hta, h⟩ := hD Fr S hN
  have e : ta = ainfExpMap S := by
    refine RingHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | single a f =>
      exact (hta a f).trans ((mul_comm _ _).trans (restriction_Psi_mono S a f).symm)
  subst e
  exact h

theorem leaf_of (hS : SubAuxiliaryStatement) (hI : CoordinateSystemHasInverse) (hC : CurveStatement) (h1 : LogarithmOverBase p) (h2 : CurveUnitsProperty p)
    (h3 : CurveDerivationProperty p) (h4 : RestrictionMapIdentitiesTheorem p) (h5 : ActionOnCurveDatum p) (h6 : CurveTaylorMapProperty p) (h7 : CurveRestrictionNormProperty p)
    (h8 : CurveSectionProperty p) (h9 : CurveTaylorBoundProperty p) (h10 : CurveLevelTaylorProperty p) (h11 : AssemblyStatement p)
    (hCv : CurveLogarithmExistence p) (hD : DiscStatement p) : LeafExists p := by
  intro Fr S hN _
  obtain ⟨D⟩ := h1 hI hCv Fr S
  have hd := discAll_of p hD Fr S hN
  have ua := h2 Fr S D
  have ds := h3 Fr S D ua
  have k := h4 Fr S D ua ds
  have de := h6 hC Fr S D ua ds
  have tb := h9 hS hC Fr S D hN hd ua k de
  exact h11 Fr S D hN hd ua ds (h5 Fr S D ua ds) de k (h7 hS Fr S D hN hd ua ds k)
    (h8 hS hI Fr S D hN hd ua k) tb (h10 hC Fr S D hN hd ua k de tb)

end

end AbsoluteGrothendieck.TiltCurvesLeaf
