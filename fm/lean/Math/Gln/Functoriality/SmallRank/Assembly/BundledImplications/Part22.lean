import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part05
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part08
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part12
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part15
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part18
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob cf)
open EllipticTateModule (SplC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledPotentialModularityCases.down : Down := by
  intro l _ p F K E₀ _ _ ι R π π' tF tK gK imaginaryQuadratic₂ ru sp rep ir w₂ w' ⟨B, hπ⟩ ⟨B₁, hA⟩ sK P hP hp
  have := tF.2
  have := tK.2
  have fE := imaginaryQuadratic₂.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fd_sup tK.1 imaginaryQuadratic₂.fd }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK imaginaryQuadratic₂).2
  have gL : GalOver F (K ⊔ E₀) := TwoFieldGluing.galOver_sup_imaginaryQuadratic gK imaginaryQuadratic₂
  have hFK := gK.1
  let s : Pl F → Multiset ℂ := fun v => AutomorphicTensorProduct.sat (π.loc v)
  have frF : ∀ P hP, Off B P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (GaloisComparison.qq F P) (s (pl F P hP))) := fun P hP o => (hπ P hP o).2
  obtain ⟨σ, W, ex⟩ := PotentialModularityFields₂.exW (BundledImplications.L.BundledModularity.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) hFK (le_sup_left : K ≤ K ⊔ E₀) w' ι rep ir frF (B := B ∪ B₁)
    fun P hP o d => by
      obtain ⟨a, f⟩ := hA P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o) (d.trans (Gal_anti le_sup_right))
      exact TwoFieldGluing.sphericalWithParameterAt_of_frobH hFK hP (inf_le_left.trans (d.trans (Gal_anti le_sup_left))) a f (frF P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o))
  obtain ⟨A, uA, -, tA, wA, -, sA⟩ := (BundledImplications.L.BundledModularity.bcX hGA1) F (K ⊔ E₀) gL.1 π w₂
  have eA : ({cf σ two_pos} : Isob (K ⊔ E₀ : Fld)) = A := by
    refine trEq' _ _ _ (PairingOfInductions.unit_s W.1) uA W.2.1 tA ?_
    obtain ⟨B₂, hB₂⟩ := W.2.2.2
    refine ⟨B ∪ B₂, fun P hP o d => ?_⟩
    have e₁ := (hB₂ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o) d).2
    have e₂ := (sA P hP (hπ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o)).1 (inf_le_left.trans d)).2
    have e₃ : sI {cf σ two_pos} P hP = sI A P hP := (Bx.satI_singleton₂ σ two_pos _).trans (e₁.trans e₂.symm)
    exact congrArg Multiset.sum e₃
  subst eA
  refine (BundledImplications.L.BundledModularity.BundledSphericalDescent.sph_down hGA1) (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledModularity.adj hGA1) gL w₂.1 W.1 wA hP
    (fun g hg => mem_Gal_sup.2 ⟨ru P hP hp hg, sp P hP hp (Ine_le_Dec P hg.1)⟩) fun Q hQ e => ?_
  have hpQ : (p : Zb) ∈ Q := (CharactersWithLocalConditions.nat_mem_under F Q p).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P p).2 hp)
  exact (ex Q hQ (sK Q hQ hpQ) fun g hg => mem_Gal_sup.2 ⟨hg.2, sp Q hQ hpQ hg.1⟩).1
namespace SphericalDescentParameters
end SphericalDescentParameters
include hGA1 hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledPotentialModularityCases.par : Par := by
  intro l _ F _ ι R π tF rep ir w ⟨B, hπ⟩ P hP hl hS
  have := tF.2
  have := tF.1
  obtain ⟨R', rep', ss', fr'⟩ := (BundledImplications.L.BundledModularity.galGL hGA1 hSBg) F π l ι w
  have sq : ∀ P hP, (l : Zb) ∉ P → Sph π P → UnramifiedWithFrobeniusCharpoly ι F P R' (hp2 π P hP) := fun P hP hl ⟨_, s⟩ => fr' P hP hl s
  have f₁ : AutomorphicRepresentationsGL.HasFr F ι (gen R) (PrimeCyclicDescent.tf π) := ⟨B, fun P hP o => by
    have f := (hπ P hP o).2
    exact ⟨PrimeCyclicDescent.unr_gen f.1, fun φ h => by rw [PrimeCyclicDescent.polyOf_tf_eq_hp2 π hP]; exact f.2 φ h⟩⟩
  have f₂ : AutomorphicRepresentationsGL.HasFr F ι (gen R') (PrimeCyclicDescent.tf π) := ⟨insert l B, fun P hP o => by
    have f := sq P hP (o l (by simp) Fact.out) (hπ P hP (PotentialModularityFields₂.off_mono (Finset.subset_insert _ _) o)).1
    exact ⟨PrimeCyclicDescent.unr_gen f.1, fun φ h => by rw [PrimeCyclicDescent.polyOf_tf_eq_hp2 π hP]; exact f.2 φ h⟩⟩
  have Y := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) 2 l F ι (gen R) (gen R') (PrimeCyclicDescent.tf π) inferInstance
    (AutomorphicRepresentationsGL.isRep_genericFibre rep) (AutomorphicRepresentationsGL.isRep_genericFibre rep') (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen ir)) ss' f₁ f₂
  have f := sq P hP hl hS
  refine ⟨fun g hg => ?_, fun φ h => ?_⟩
  · have e₂ := SphericalDescentParameters.one_of_iso Y hg.2 (PrimeCyclicDescent.unr_gen f.1 g hg)
    have h₃ : Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (R g) =
        Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) 1 := by rw [map_one]; exact e₂
    exact Units.ext (Matrix.ext fun i j => SphericalDescentParameters.inj (congrArg (fun x : GL (Fin 2) (Ql l) => x.val i j) h₃))
  · exact (congrArg (Polynomial.map ι.toRingHom) (SphericalDescentParameters.charpoly_eq_of_iso₂ Y (inv_mem h.1))).symm.trans (f.2 φ h)
end TotallyRealModularity.AbelianSurfaceAuxiliary
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
namespace Top
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.Top.in1 : SpectralInputs := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.Top.up : Up := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.up hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.Top.down : Down := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.down hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.Top.galoisTotallyRealSelfDual_holds₆ : GaloisTotallyRealSelfDual := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galoisTotallyRealSelfDual_holds₅ hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
end Top
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting
namespace E
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.L.LF.E.gal0Main : GaloisRepresentationExistsEveryRank := (BundledImplications.L.LF.E.galS hGA1) ((BundledImplications.L.LF.E.inp hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.L.LF.E.auxiliary_main_statement_bundled : TowerDescentEveryRank := (BundledImplications.L.LF.E.tower_descent hGA1) ((BundledImplications.L.LF.E.inp hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))
end E
namespace X
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.L.LF.X.liftWMain : LiftW := (BundledImplications.L.LF.X.lifting_any_weight hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.L.LF.X.liftMMain : LiftM := (BundledImplications.L.LF.X.lifting_monodromy hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)
end X
namespace LiftingStatements
end LiftingStatements
namespace LiftingStatements
end LiftingStatements
end AutomorphyLifting
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
namespace ModularityAssembly
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 : WeightZeroOrTowerImplication := weightZeroImplication_of_multiplicityOne (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt : WtC := wtC (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.reI' (BundledImplications.L.BundledAutomorphicImplications.T.reRes hGA1) (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.seed : Seed := seedOf (BundledImplications.K.BundledLowRankResults.parU hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.op2.smF (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.recS (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' TotallyRealModularity.cc cusp (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.potentialModularity_galoisCMField_of (e : SphericalBaseChangeExactCM) : PotentialModularityGaloisCMField :=
  potentialModularity_galois_cmField_implication ⟨(BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl, (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ (BundledImplications.K.main_theorem_of_hypothesis hGA1) TotallyRealModularity.chebotarevDegreeOne_holds cusp (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) e
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.bundled_conditional_consequence (e : SphericalBaseChangeExactCM) : EGc := egcOf (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledModularity.adj hGA1) (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl) TotallyRealModularity.trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) TotallyRealModularity.cc (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) e
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.bundled_sato_tate : STc := satoTate_cmField_implication TotallyRealModularity.dn (BundledImplications.L.BundledAutomorphicImplications.satoTate2 hGA1) CyclicBaseChange.primeIdealThm TotallyRealModularity.gm TotallyRealModularity.quad
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.mod2 (L : Lift') (o : WeightZeroAssemblyHypotheses) : ModularAtConjugateGoodPlaces := mod2Of TotallyRealModularity.gm o.setup (chainOf L o.tmp (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.seed hGA1) o.imIrr) ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.potentialModularity_galoisCMField_of hGA1) o.ex) ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.bundled_conditional_consequence hGA1) o.ex)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.modT (c : Core) (o : WeightZeroAssemblyHypotheses) : EllipticModularityOverCMFields := modTOf (EllipticTateModule.UnitaryHeckeCharacterCM.partialLFunction_entire RankinSelbergTheory.Main.part BaseChangeAndInduction.Main.glob)
  (modFOf cmCriterionAlgClosure_holds EllipticTateModule.UnitaryHeckeCharacterCM.asm' o.bigC ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.mod2 hGA1) c.lift o) (o.loc4 c.localGlobalPower))
end ModularityAssembly
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.final_of (o : WeightZeroAssemblyHypotheses) (c : Core) : Main := (mainOf ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.modT hGA1) c o) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.bundled_sato_tate hGA1)).1
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.finalEnd_of (o : WeightZeroAssemblyHypotheses) (h : TwoCharactersForceCM) (c : Core) : ModularityOverCMViaEndomorphismRing := (mainOf ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.modT hGA1) c o) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.bundled_sato_tate hGA1)).2 TotallyRealModularity.cmCrit h
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
namespace ModularityAssembly
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex : SphericalBaseChangeExactCM := exC (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.recT (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2'
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.tmp : WeightZeroTempered := weightZeroTempered_of_supercuspidalCorrespondence (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1)
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.loc4 : Loc4Of := loc4Of hCoh (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)
  TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.own (b : BigImageTrichotomyCM) : WeightZeroAssemblyHypotheses := ⟨(FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.setup' hCoh), b, imIrr, (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.loc4 hGA1 hCoh), (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1), (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.tmp hGA1)⟩
end ModularityAssembly
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.final (c : Core) : Main := (BundledImplications.L.BundledPotentialModularity.final_of hGA1) ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.own hGA1 hCoh) bigImageTrichotomyCM_holds) c
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.final1 (h : ModularityLiftingOnePlaceBound) (g : LGp) : Main := (BundledImplications.L.BundledPotentialModularity.final hGA1 hCoh) ⟨lift1Of h, g⟩
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.finalB (h : ModularityLiftingOnePlaceBound) (g : LGp) : EllipticModularityCMField.Main := ellipticModularityCMField_of_main TotallyRealModularity.dn TotallyRealModularity.gm ((BundledImplications.L.BundledPotentialModularity.final1 hGA1 hCoh) h g)
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.modF (h : ModularityLiftingOnePlaceBound) (g : LGp) : IsobaricModularityOverCMFields :=
  modFOf ModularityAssembly.cmCriterionAlgClosure_holds EllipticTateModule.UnitaryHeckeCharacterCM.asm' bigImageTrichotomyCM_holds ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.mod2 hGA1) (lift1Of h) ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.own hGA1 hCoh) bigImageTrichotomyCM_holds)) ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.loc4 hGA1 hCoh) g)
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.finalEnd (c : TwoCharactersForceCM) (h : ModularityLiftingOnePlaceBound) (g : LGp) : ModularityOverCMViaEndomorphismRing := (BundledImplications.L.BundledPotentialModularity.finalEnd_of hGA1) ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.own hGA1 hCoh) bigImageTrichotomyCM_holds) c ⟨lift1Of h, g⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
variable {k : Fld} [NumberField k] [IsCMField k]
include hGA1 in
set_option maxHeartbeats 800000 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.RankTwoIsobaricFunctionalEquation.cusp_functional_equation₂ (π : Cusp k (Fin 2)) (hu : π.Unitary) (hcc : π.IsCC (Hecke.one k))
    (hinf : ∀ w : CP k, pz (π.parC w) = {1 / 2, -1 / 2} ∧ antiholomorphicExponents (π.parC w) = {1 / 2, -1 / 2}) :
    ∃ (L Λ : ℂ → ℂ) (A : ℝ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ 0 < A ∧ (w = 1 ∨ w = -1) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : TotallyRealModularity.Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (L s)) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = (A : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧
      ∀ s, Λ (1 - s) = w * Λ s := by
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have := empty_case (k := k)
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := (BundledImplications.L.BundledModularity.BundledEpsilonProduct.exists_lFactor_epsilon_data hGA1) π
  have sd : ∀ v : TotallyRealModularity.Pl k, dualP (Cusp.par (ptV k v) π) = Cusp.par (ptV k v) π := fun v =>
    ((congrArg (fun c => Cusp.par (ptV k v) c) (TotallyRealModularity.ArchimedeanFactorCancellation.dual_self π hcc)).symm.trans
      (LocalCoefficients.Det.parOps (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) 2 (ptV k v) π).1).symm
  have hd : ∀ v (s : ℂ), (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := fun v s => by
    rw [hPd, hP, sd]
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J).1
    (fun t ⟨h, _⟩ => by omega)
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 2 1 π (Hecke.one k).cusp two_pos one_pos hu u'
  have G := hab π (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, A, hA, hE⟩ := (BundledImplications.L.BundledModularity.BundledEpsilonProduct.eps_prod hGA1) π ε hε
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := TotallyRealModularity.ArchimedeanFactorCancellation.functional_equation_identity G J hd dF lF cE
  choose pa hpa hI using ind_ex π
  obtain ⟨c, c0, hg⟩ := RankinSelbergTheory.Main.gj0 k 2 π (Hecke.one k).cusp (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w i => (pa w i).1) (fun w i => (pa w i).2) _ _ _ _ a b two_pos hu u' ⟨fun w => isEmptyElim w, hI⟩
    UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.ind_one G
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Pi.zero_apply, add_zero] at hg
  choose h σ hσ hh hY using fun w => gam_cplx (pa w) (by rw [← hpa w]; exact (hinf w).1) (by rw [← hpa w]; exact (hinf w).2)
  have eY : ∀ t : ℂ, t ≠ 1 / 2 → (∏ w, ∏ i, RankinSelbergTheory.iC (pa w i).1 (t + (pa w i).2)) =
      (∏ w, h w t) * (Gammaℂ (t + 1 / 2))⁻¹ ^ (2 * Fintype.card (CP k)) := fun t ht => by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hY w t ht).2.1
  have eY' : ∀ t : ℂ, 1 - t ≠ 1 / 2 → (∏ w, ∏ i, RankinSelbergTheory.iC (pa w i).1 (1 - t - (pa w i).2)) =
      (∏ w, h w (1 - t)) * (Gammaℂ (1 - t + 1 / 2))⁻¹ ^ (2 * Fintype.card (CP k)) := fun t ht => by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hY w (1 - t) ht).2.2
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.core (F := F) (a := a) (b := b) (E := fun s => ∏ᶠ v, ε v s)
    (H := fun t => ∏ w, h w t) (c := c) (σ := ∏ w, σ w) (C := C) (d := 2 * Fintype.card (CP k)) hA dF G.2.1 G.2.2.2.1
    hE (by rw [← Finset.prod_pow]; simp [hσ]) (fun s => by simp [hh, Finset.prod_mul_distrib])
    (fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => (hY w s hs).1) hFE (fun s hs => by
      have h1 : 1 - s ≠ 1 / 2 := fun e => hs (by linear_combination -e)
      have := hg s
      rw [eY s hs, eY' s h1] at this
      exact this)
  refine ⟨F, Λ, A, w, dF, dΛ, hA, hw, fun s hs => (BundledImplications.L.BundledModularity.BundledEpsilonProduct.conv hGA1) π hu P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J v s hs) dF lF s hs,
    fun s hs => by rw [hpos s hs, two_mul_card_complexPlaces₃], hfe⟩
end ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
end
end
