import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralContraction.CommutingDirection
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.CuspParabolics
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.Basic
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.CuspHeights
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData latticeImage complexify₂ contr)
open ArtinGalois.ArchimedeanStandardDatum (A0 LatticeDatumChoices₃ GiN GeneralLinearDatum₂ SymmetricSpaceGL₂ eH)
open AutomorphicCohomology (GfN)
open scoped ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.HarmonicClassKunneth
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)]

def centralDirectionData (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n)) : ParabolicData (SymmetricSpaceGL₂ E n) :=
  @AutomorphicCohomology.ParabolicIwasawaData.para (A0 E n).I _ (n + 1) _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.measurableSpace_archGroup (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL₂ E n) (ArtinGaloisProofs.CuspConditionTotallyComplex.hypN hL)
    {n + 1} (@AutomorphicCohomology.ParabolicIwasawaData.iwG (A0 E n).I _ (n + 1) _ _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.measurableSpace_archGroup (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL₂ E n) (ArtinGaloisProofs.CuspConditionTotallyComplex.hypN hL))

theorem blk_all (M : AutomorphicCohomology.ParabolicIwasawaData.MM (n + 1)) : AutomorphicCohomology.ParabolicIwasawaData.Blk {n + 1} M := fun m hm a b _ h2 => by
  have := a.isLt
  rw [Finset.mem_singleton] at hm
  omega

theorem cut_all (a : Fin (n + 1)) : AutomorphicCohomology.ParabolicIwasawaData.cut {n + 1} a = 1 := by
  rw [AutomorphicCohomology.ParabolicIwasawaData.cut, Finset.filter_singleton, if_pos a.isLt, Finset.card_singleton]

theorem A0_one (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n)) : (centralDirectionData hL).A0.1 = 1 := by
  show AutomorphicCohomology.ParabolicIwasawaData.dgS (A0 E n).I (n + 1) {n + 1} = 1
  funext i
  simp [AutomorphicCohomology.ParabolicIwasawaData.dgS, cut_all]

theorem ex_val (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n)) (t : ℝ) (i : (A0 E n).I) :
    ((SymmetricSpaceGL₂ E n).ex (centralDirectionData hL).A0 t i).val = Matrix.diagonal fun _ => ((Real.exp t : ℝ) : ℂ) := by
  refine ((@AutomorphicCohomology.ParabolicIwasawaData.ex_A0 (A0 E n).I _ (n + 1) {n + 1} _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.measurableSpace_archGroup (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL₂ E n) (ArtinGaloisProofs.CuspConditionTotallyComplex.hypN hL) t i)).trans ?_
  simp [cut_all]

theorem zP_mem_center (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n)) : Cen (centralDirectionData hL) := by
  refine ⟨fun x i => blk_all _, fun Z i => blk_all _, fun t x => funext fun i => Units.ext ?_, fun Z => ?_⟩
  · simp only [Pi.mul_apply, Units.val_mul, ex_val]
    exact ((Matrix.scalar_commute _ (fun r => Commute.all _ r) _).symm).eq
  · rw [A0_one, mul_one, one_mul]

theorem exp_zP_log_two_eq_eH_xA (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) (u : GeneralLinearDatum₂ l) :
    (((SymmetricSpaceGL₂ E n).ex (centralDirectionData u.lie).A0 (Real.log 2), 1) : GiN E n × GfN E n) = eH E n (ArtinGaloisProofs.cohn.xA 1 1) := by
  refine Prod.ext (funext fun i => Units.ext ?_) ?_
  · show ((SymmetricSpaceGL₂ E n).ex (centralDirectionData u.lie).A0 (Real.log 2) i).val = ((eH E n (ArtinGaloisProofs.cohn.xA 1 1)).1 i).val
    refine (ex_val u.lie _ i).trans (Eq.trans ?_ (congrArg Units.val (ArtinGaloisProofs.cohn.adelicSplit_fst_rational_two_pow 1 1 i)).symm)
    rw [map_one, one_mul, AutomorphicCohomology.AdelicNormEmbeddingSum.sc_val, Real.exp_log two_pos]
    ext a b
    by_cases h : a = b <;> simp [h]
  · apply (UnitaryTraceFormula.e0 E (n + 1)).injective
    rw [ArtinGaloisProofs.cohn.e0_xA, map_one, map_one]

theorem exp_zP_log_two_mem_lattice (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) (u : GeneralLinearDatum₂ l) :
    (((SymmetricSpaceGL₂ E n).ex (centralDirectionData u.lie).A0 (Real.log 2), 1) : GiN E n × GfN E n) ∈ u.Γ :=
  (ArtinGaloisProofs.cohn.mem_Γ u _).2 ⟨1, 1, exp_zP_log_two_eq_eH_xA l u⟩

theorem W_exp_zP_log_two_eq_one (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) (u : GeneralLinearDatum₂ l) (W : ArithmeticGroupCohomology.GLq E (n + 1) →* Matrix l.δ l.δ ℂ)
    (hW : ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) :
    u.w.W ((SymmetricSpaceGL₂ E n).ex (centralDirectionData u.lie).A0 (Real.log 2)) = 1 := by
  rw [show (SymmetricSpaceGL₂ E n).ex (centralDirectionData u.lie).A0 (Real.log 2) = (eH E n (ArtinGaloisProofs.cohn.xA 1 1)).1 from congrArg Prod.fst (exp_zP_log_two_eq_eH_xA l u),
    ArtinGaloisProofs.cohn.W_xA u W hW, map_one, map_one, map_one, Units.val_one, one_smul]
  rfl
end ArtinGaloisProofs.HarmonicClassKunneth
