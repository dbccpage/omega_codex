import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part02
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh in
theorem _root_.BundledImplications.V.DescentFontaineMazur.cyclic_descent : CyclicDescentTotallyReal := (BundledImplications.V.P1.fontaineMazur_cyclicDescentOf hGA1.p1 hCoh) (BundledImplications.V.P2.f_SO_M_ac hGA1.p2) (BundledImplications.K.main_theorem_of_hypothesis hGA1.toA2) (BundledImplications.V.P2.auxiliaryImplication₂ hGA1.p2).aiW (BundledImplications.V.P2.auxiliaryImplication₂ hGA1.p2).bcW (BundledImplications.V.P2.fontaineMazur_secondAuxImplication hGA1.p2) (CyclicBaseChange.bcF (BundledImplications.V.P2.auxiliaryImplication₂ hGA1.p2).core.gl) trEq' (BundledImplications.V.P2.fontaineMazur_auxImplication hGA1.p2)
include hGA1 hCoh in
theorem _root_.BundledImplications.V.DescentFontaineMazur.solvable_descent (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) : SolubleDescentTotallyReal := solDOf g (BundledImplications.V.DescentFontaineMazur.cyclic_descent hGA1 hCoh) cc
include hGA1 hCoh in
theorem _root_.BundledImplications.V.DescentFontaineMazur.fm2 (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (L : UnramifiedLiftingStep) : FontaineMazurRankTwo₂ :=
  fontaineMazurUnramifiedImplication_holds (potentialModularityImplication_holds ((BundledImplications.V.P2.residualPotentialModularityReal hGA1.p2) M A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds) ((BundledImplications.V.P2.fontaineMazur_thirdAuxImplication hGA1.p2) g) ((BundledImplications.V.DescentFontaineMazur.solvable_descent hGA1 hCoh) g) inertia_preserves_SL2_holds adequate_conj_SL2_holds
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.V.DescentFontaineMazur.fontaineMazur_of_lifting₂ (L : UnramifiedLiftingStep) : FontaineMazurRankTwo₂ := (BundledImplications.V.DescentFontaineMazur.fm2 hGA1 hCoh) (BundledImplications.V.P1.fontaineMazur_modularField hGA1.p1 hCoh hSBg) (BundledImplications.V.P1.fontaineMazur_galoisGL hGA1.p1 hSBg) curveA L
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.V.DescentFontaineMazur.fontaineMazur_ordinary_unramified : FontaineMazurRankTwo₂ := (BundledImplications.V.DescentFontaineMazur.fontaineMazur_of_lifting₂ hGA1 hCoh hSBg) (BundledImplications.V.P1.fontaineMazur_liftOne hGA1.p1 hSBg)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
namespace DefiniteGroupConsequences
variable (h : UnitOrbitalIntegralBasics) (f : UnitaryFundamentalLemma) (c : RationalClassesInAdelicClass) (s : TwistedSpectralExpansion)
include h f c s
include hGA1 in
theorem _root_.BundledImplications.V.GaloisRepProperties.GaloisRepPropertiesOfInputs.galW : WeakGaloisRepresentationsOfCuspForms := (BundledImplications.V.P2.galoisRep_galoisImplication hGA1.p2) ((BundledImplications.V.P1.galoisDualConj hGA1.p1) h f c s).2
include hGA1 in
theorem _root_.BundledImplications.V.GaloisRepProperties.GaloisRepPropertiesOfInputs.galoisPrincipalSeriesSplit_holds₆ : GaloisPrincipalSeriesSplit := (BundledImplications.V.P2.galoisPrincipalSeries hGA1.p2) ((BundledImplications.V.GaloisRepProperties.GaloisRepPropertiesOfInputs.galW hGA1) h f c s)
end DefiniteGroupConsequences
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
namespace SpectralExpansionConsequences
variable (s : TwistedSpectralExpansion)
include s
include hGA1 in
theorem _root_.BundledImplications.V.GaloisRepProperties.GaloisRepPropertiesVariant.galW : WeakGaloisRepresentationsOfCuspForms := (BundledImplications.V.GaloisRepProperties.GaloisRepPropertiesOfInputs.galW hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.BundledImplications.V.GaloisRepProperties.GaloisRepPropertiesVariant.galoisPrincipalSeriesSplit_holds₇ : GaloisPrincipalSeriesSplit := (BundledImplications.V.GaloisRepProperties.GaloisRepPropertiesOfInputs.galoisPrincipalSeriesSplit_holds₆ hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
end SpectralExpansionConsequences
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace Crystallinity
open UnitaryTraceFormula
namespace CrystallinityAssembly
variable (s : TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.V.CrystallineProperty.CrystallinePropertyVariant.crW : CrW := (BundledImplications.V.P2.crystallineWeightClause hGA1.p2) qF pLC (BundledImplications.V.P2.conjSelfDualWeak hGA1.p2) placeOfEmbeddingExists_holds residually_multiplicity_free_statement ((BundledImplications.V.P1.crystallineSplitPlaceClause hGA1.p1 hCRe) s)
end CrystallinityAssembly
end Crystallinity
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (du md)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open LatticeRepresentationDictionary
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.V.FontaineMazurGLTwoImplications.fontaineMazurOrdinary_of_shape_bundled (h1 : TotallyRealModularity.FontaineMazurRankTwo₂) (h2 : TotallyRealModularity.ShapeO) (h3 : TotallyRealModularity.OrdBox) : T.OrdinaryFontaineMazurDescent := by
  obtain ⟨C1, f1⟩ := h1
  obtain ⟨C2, f2⟩ := h3
  obtain ⟨C3, f3⟩ := TotallyRealModularity.adequate_conj_SL2_holds
  refine ⟨max (max C1 C2) (max C3 5), fun l _ k k' _ ι s hC tk tk' ss sp rp dt od fl => ?_⟩
  have c1 : C1 < l := by omega
  have c2 : C2 < l := by omega
  have c3 : C3 < l := by omega
  have l2 : l ≠ 2 := by omega
  have := tk'.2
  haveI : NumberField k' := { to_finiteDimensional := tk'.1 }
  have fd' := tk'.1
  have kk : k ≤ k' := ss.1
  have an := Gal_anti kk
  have hs := hom_of rp.hom
  have rk := rep rp.hom rp.cont
  have rk' : IsRep (Gal k') (du s) := ⟨rk.1.mono an, rk.2.mono an⟩
  obtain ⟨B, hB⟩ := rp.fin
  have dd : ∀ g ∈ Gal k', eps l g * (gen (du s) g).val.det = 1 := fun g hg => det_res dt hg
  have res : TotallyRealModularity.IsBigResidualCyclotomicDet k' (md s) := ⟨fz (rp.hom.mono an) (rp.cont.mono an), fun g hg => det_modReduction_eq_cyclotomic dt hg, fun t ht => by
    obtain ⟨g, hg, e⟩ := fl t ht
    exact ⟨g, hg.1, e⟩⟩
  have du' : TotallyRealModularity.DualRed (Gal k') (du s) (md s) := dual_red
  have od' : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TotallyRealModularity.IsOrdinaryDistinguished k' P (md s) := fun P hP hl => ord_d kk sp od hP hl
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k' P (du s) := fun P hP hl =>
    f2 l k' P (du s) c2 fd' hP hl (sp P hP hl) (TotallyRealModularity.Se.rep_loc rk') (fun g hg => dd g hg.2) (tri kk sp od hP hl)
  have un' : ∃ S : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off S P → Unram k' P (du s) :=
    ⟨B, fun P hP o g hg => unr (hB P hP o) g ⟨hg.1, an hg.2⟩⟩
  have tg : TotallyRealModularity.CrystallineLiftDatum k' (du s) (md s) := ⟨rk', un', dd, box, res, du'⟩
  obtain ⟨π, w, B', hB'⟩ := f1 l k' ι (du s) (md s) tk' c1 (TotallyRealModularity.Pg.unramIn_of_SplC sp) tg
    (TotallyRealModularity.potOf h2 l k' (md s) l2 fd' sp res od')
  exact TotallyRealModularity.PrimeCyclicDescent.sol_aux (BundledImplications.V.P1.fontaineMazur_galoisGL hGA1.p1 hSBg) (BundledImplications.V.DescentFontaineMazur.cyclic_descent hGA1 hCoh) ι tk' (f3 l k' (du s) (md s) c3 res du').2 ⟨π, w.1, B', hB'⟩ _ k rfl tk ss rk
    ⟨B, fun P hP o => unr (hB P hP o)⟩
end AbelianSurfaceModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AbelianSurfaceModularity.L
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.V.FontaineMazurGLTwoImplications.L.gl2 (O : TotallyRealModularity.OrdBox) : T.GL2 := AbelianSurfaceModularity.gl2 big ((BundledImplications.V.FontaineMazurGLTwoImplications.fontaineMazurOrdinary_of_shape_bundled hGA1 hCoh hSBg) (BundledImplications.V.DescentFontaineMazur.fontaineMazur_ordinary_unramified hGA1 hCoh hSBg) TotallyRealModularity.shapeO O) mw unramifiedAtLFiniteOrder_holds pac
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.V.FontaineMazurGLTwoImplications.L.i4 (O : TotallyRealModularity.OrdBox) : T.I4 := AbelianSurfaceModularity.i4 ok2 (traceFreePartSquare_of_pieces (noCharacterOverRealField_of wt unramifiedAtLFiniteOrder_holds ord) endomorphismActionPieces_holds ordinaryDistinguishedPrimes_holds) cl
  (beta endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) ((BundledImplications.V.FontaineMazurGLTwoImplications.L.gl2 hGA1 hCoh hSBg) O) ordinaryDistinguishedPrimes_holds ord (BundledImplications.V.P2.modularityClauseOne hGA1.p2) jh (BundledImplications.V.P2.modularSumInduction₂ hGA1.p2))
  (gamma endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) ((BundledImplications.V.FontaineMazurGLTwoImplications.L.gl2 hGA1 hCoh hSBg) O) ordinaryDistinguishedPrimes_holds ord (BundledImplications.V.P2.modularityClauseOne hGA1.p2) (BundledImplications.V.P2.modularityAux hGA1.p2) (SystemCharacterData.eta endomorphismActionPieces_holds h90) (SystemCharacterData.ind m1 (BundledImplications.V.P2.modularSumInduction₂ hGA1.p2)) SystemCharacterData.coefficientIntegralityPurity_holds₂) ordinaryDistinguishedPrimes_holds ord (BundledImplications.V.P2.modularityClauseOne hGA1.p2)
end AbelianSurfaceModularity.L
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AbelianSurfaceModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.V.FontaineMazurGLTwoImplications.i4T : T.I4 := (BundledImplications.V.FontaineMazurGLTwoImplications.L.i4 hGA1 hCoh hSBg) TotallyRealModularity.FontaineLaffaille.ordBox
end AbelianSurfaceModularity
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
namespace Top
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.GaloisRepProperties.Top.galW : WeakGaloisRepresentationsOfCuspForms := (BundledImplications.V.GaloisRepProperties.GaloisRepPropertiesVariant.galW hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.GaloisRepProperties.Top.galoisPrincipalSeriesSplit_holds₈ : GaloisPrincipalSeriesSplit := (BundledImplications.V.GaloisRepProperties.GaloisRepPropertiesVariant.galoisPrincipalSeriesSplit_holds₇ hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
end Top
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace Crystallinity
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.CrystallineProperty.crW : CrW := (BundledImplications.V.CrystallineProperty.CrystallinePropertyVariant.crW hGA1 hCRe) (FurtherClosedImplications.Crystallinity₂.spec htwistedSpectral)
end Crystallinity
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocalGlobalTorsion
namespace T
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.T.galois_eigenvector_statement_holds : GaloisIwahoriEigenvectorWeilRep := fun l _ ι F _ _ Pi r w P ϖ χ y U hUn hCoh hAtt hOv hlP hs hϖ hχ hy0 hy hU hunl =>
  IwahoriEigenvector.ps_gen TameTaylorWilesSystems.jac TameTaylorWilesSystems.T.principalSeriesOfTraces_holds (BundledImplications.V.GaloisRepProperties.Top.galoisPrincipalSeriesSplit_holds₈ hGA1 htwistedSpectral) AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds ι F (by norm_num) Pi r w P ϖ χ y U hUn
    ⟨⟨_, hCoh.2.2⟩, hCoh.2.1⟩ hAtt.1 hAtt.2.1 hAtt.2.2 hOv hlP hs hϖ hχ hy0 hy hU hunl
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.T.galoisIwahoriU1EigenvectorWeilRep_holds : GaloisIwahoriU1EigenvectorWeilRep := IwahoriEigenvector.galU1_of AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds (BundledImplications.V.BundledAttachedRepresentations.T.galois_eigenvector_statement_holds hGA1 htwistedSpectral)
end T
end LocalGlobalTorsion
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
open TameTaylorWilesSystems TameTaylorWilesSystems.S1 NumberField
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
namespace LocalGlobalTorsion.T.LocalGlobalInterpolation
noncomputable section
open SymplecticTransfer SymplecticTransfer.LB
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅ TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.P1
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.T.LocalGlobalInterpolation.exists_attached_rep {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {F : Fld} [NumberField F] [IsCMField F] (Pi : Cusp F (Fin 4))
    (hCoh : UnitaryTraceFormula.Coh 0 Pi) : ∃ r : Rep 4 (Ol l), IsAttachedGaloisRep ι Pi r := by
  obtain ⟨r, h1, h2, -, h4⟩ := (BundledImplications.V.GaloisRepProperties.Top.galW hGA1 htwistedSpectral) F l ι 4 Pi (by norm_num) ⟨⟨_, hCoh.2.2⟩, hCoh.2.1⟩
  exact ⟨r, h1, h2, h4⟩
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.T.LocalGlobalInterpolation.trIn {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] [IsCMField F] (Pi : Cusp F (Fin 4))
    (r : Rep 4 (Ol l)) (w : Pl F) (P : Ideal Zb) (χ : Fin 4 → Fv w → Ql l) (hUn : AutomorphicTensorProduct.IsUnramifiedCMField F) (hCoh : UnitaryTraceFormula.Coh 0 Pi)
    (hAtt : IsAttachedGaloisRep ι Pi r) (hOv : TameTaylorWilesSystems.Ov w P) (hlP : (l : Zb) ∉ P) (hs : cP (E := F) w ≠ w)
    (hχ : ∀ i, IsTameChar w (χ i)) (hreg : ∀ i j, i ≠ j → ∃ z, Valued.v z = 1 ∧ χ i z ≠ χ j z)
    (hne : Iso (Pi.loc w).π (IwahoriSubgroup₃ w 4) (chB w (fun i => i.val) fun i z => ι (χ i z)) ≠ ⊥) :
    ∀ g ∈ Ine P ⊓ Gal F, ∀ n : ℕ, ((gen r g).val ^ n).trace = ∑ i, χ i (rc w P g) ^ n := by
  obtain ⟨ϖ, hϖ⟩ := TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif w
  have hP := hOv.1
  obtain rfl : (PolarisedDeformation.pt F P hP).v = w := place_eq_of_over hOv hP
  obtain ⟨hgood, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds F 4 Pi (PolarisedDeformation.pt F P hP).v (by norm_num)
  obtain ⟨y, hy, hy0, u, hu⟩ := exists_iwahori_tame_eigenvector (PolarisedDeformation.pt F P hP) 4 (Pi.loc _) (fun i z => ι (χ i z)) ϖ hgood
    (fun i => tame_map ι (hχ i)) hϖ hne
  obtain ⟨c, -, X, hX, -⟩ := (BundledImplications.V.BundledAttachedRepresentations.T.galoisIwahoriU1EigenvectorWeilRep_holds hGA1 htwistedSpectral) l ι F Pi r _ P ϖ χ y (ι.symm u) hUn hCoh hAtt hOv hlP hs hϖ hχ hy0 hy
    (by rw [ι.apply_symm_apply]; exact hu) hreg
  intro g hg n
  rw [trace_pow_eq_trace_conj_pow X (gen r g) n]
  have e := hX g hg
  simp only [cj] at e
  rw [Units.val_pow_eq_pow_val, e, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl
end
end LocalGlobalTorsion.T.LocalGlobalInterpolation
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace LocalGlobalTorsion.T
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.T.iwahoriInertiaTraceCongruence_ok (hfs : FsI) : IwahoriInertiaTraces.IwahoriInertiaTraceCongruence := by
  intro l _ ι F _ _ Pi r w P χ hl hBs hUn hov hCoh hSph hS0 hAtt hOv hlP hs hq hχ hb hx hne g hg n
  obtain ⟨S0, hS0⟩ := hS0
  obtain ⟨κ, k1, k2, k3⟩ := LocalGlobalInterpolation.kap (l := l) w hq
  obtain ⟨S, hwS, hcS, hoS, hSS⟩ := LocalGlobalInterpolation.exS (l := l) Pi w S0 hS0
  have hwo := LocalGlobalInterpolation.not_mem_places_over_l hOv hlP
  obtain ⟨y₁, hy₁, hy₁'⟩ := k3
  obtain ⟨J, fJ, Pi', ζ, b, b₀, hb₀, hj, hQ⟩ := hfs l ι F Pi w χ (LocalGlobalInterpolation.aa χ) κ S hBs hUn hov hCoh hSph hs hwo hχ hb hne
    k1 ⟨y₁, hy₁, by rw [hy₁']; exact one_ne_zero⟩ k2 hwS hcS hoS hSS
  letI := Fintype.ofFinite J
  choose r' hr' using fun j => (BundledImplications.V.BundledAttachedRepresentations.T.LocalGlobalInterpolation.exists_attached_rep hGA1 htwistedSpectral) ι (Pi' j) (hj j).1
  have hζl : ∀ j, (ζ j : Ql l) ^ l = 1 := fun j => by
    have := congrArg (fun x : Ol l => (x : Ql l)) (hj j).2.2.2.2.1
    simpa using this
  have hζ1 : ∀ j, (ζ j : Ql l) ≠ 1 := fun j e => (hj j).2.2.2.2.2.1 (Subtype.ext (by simpa using e))
  have hgG : g ∈ Gal F := (Subgroup.mem_inf.1 hg).2
  have htr : ∀ j, ((gen (r' j) g).val ^ n).trace = ∑ i, LocalGlobalInterpolation.tw χ (LocalGlobalInterpolation.aa χ) κ (ζ j) i (TameTaylorWilesSystems.rc w P g) ^ n :=
    fun j => (BundledImplications.V.BundledAttachedRepresentations.T.LocalGlobalInterpolation.trIn hGA1 htwistedSpectral) ι F (Pi' j) (r' j) w P _ hUn (hj j).1 (hr' j) hOv hlP hs
      (fun i => LocalGlobalInterpolation.tame_tw hχ k1 k2 _ (hζl j) i) (LocalGlobalInterpolation.sep hχ hb hx ⟨y₁, hy₁, hy₁'⟩ (hζl j) (hζ1 j))
      (hj j).2.2.2.2.2.2 g hg n
  set z := TameTaylorWilesSystems.rc w P g with hz
  let c : Fin 4 → Ol l := fun i => ⟨χ i z ^ n, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb i z))⟩
  let e : Fin 4 → ℕ := fun i => LocalGlobalInterpolation.aa χ i * (κ z).val * n
  have htr' : ∀ j, (r' j (g ^ n)).val.trace = ∑ i, c i * ζ j ^ e i := fun j => by
    apply Subtype.ext
    rw [← UnitarySimilitudeShimura.Cg.tr_pow (hr' j).1.1 hgG n, htr j]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LocalGlobalInterpolation.tw, c, e, mul_pow, ← pow_mul]
  have key := LocalGlobalInterpolation.lim ι hAtt hoS hSS hr' (fun j => (hj j).2.2.1) ζ b b₀ hb₀ (fun j => (hj j).2.2.2.1) hQ
    (pow_mem hgG n) c e htr'
  obtain ⟨x, hx'⟩ := LocalGlobalInterpolation.dvd_of_norm key
  refine ⟨x, ?_⟩
  rw [UnitarySimilitudeShimura.Cg.tr_pow hAtt.1.1 hgG n, ← hx']
  push_cast
  rfl
end LocalGlobalTorsion.T
end
end
