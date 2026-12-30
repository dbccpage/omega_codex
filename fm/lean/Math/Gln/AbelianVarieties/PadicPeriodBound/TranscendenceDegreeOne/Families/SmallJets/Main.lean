import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Sides
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Pw
open MumfordTateTateForms.LU.S (Tiny Shows zi shiftedRename jt)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open X Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
theorem deRham_eq_twoPiI_pow_mul_section {k : ℕ} (e : TensorCoordinates₂ g k ℤ) (s) : Φ.deRhamFormOfTensor e s = MumfordTateTateForms.LU.S.fl Φ (fun t => (2 * Real.pi * Complex.I) ^ k * e t) s := funext fun y => by
  simp only [Raw.deRhamFormOfTensor, MumfordTateTateForms.LU.S.fl, MumfordTateTateForms.slotwiseTensorAction, Finset.mul_sum, mul_left_comm]
theorem copy_spread {b : Base} {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem b R CoverAuxTypeFamily) {ι β ν : ExponentialSizeIndexSets b} (ρ : RenamingFamily ι) (y : S.X ((one b).mul ν)) :
    S.op (ι := (ι.mul ((one b).mul ν)).mul β) (κ := ((ι.mul (one b)).mul β).mul ν) (fun _ => mx _ fun x => (((x.1.1, x.1.2.1), x.2), x.1.2.2))
      (S.cp 1 (S.op (ι := ExponentialSizeIndexSets.mul _ ι) (κ := ι.mul _) (fun _ => mx _ Prod.swap) (S.cp ρ y))) = renamedCopies S (ι := (ι.mul (one b)).mul β) (fun j x => ρ j x.1.1) y := by
  let E : X.IndexEquiv₂ (ι.mul β) ((ι.mul (one b)).mul β) := fun _ => (Equiv.prodPUnit _).symm.prodCongr (.refl _)
  let E₀ : X.IndexEquiv₂ (((one b).mul ν).mul (ι.mul β)) (((one b).mul ν).mul ((ι.mul (one b)).mul β)) := fun j => (Equiv.refl _).prodCongr (E j)
  let E₁ : X.IndexEquiv₂ ((((one b).mul ν).mul ι).mul β) (((one b).mul ν).mul (ι.mul β)) := fun _ => Equiv.prodAssoc _ _ _
  let E₂ : X.IndexEquiv₂ (((one b).mul ν).mul ((ι.mul (one b)).mul β)) (((ι.mul (one b)).mul β).mul ν) := fun _ => ⟨fun x => (x.2, x.1.2), fun y => (((), y.2), y.1), fun _ => rfl, fun _ => rfl⟩
  let E₃ : X.IndexEquiv₂ ((ι.mul ((one b).mul ν)).mul β) (((ι.mul (one b)).mul β).mul ν) := fun _ =>
    ⟨fun x => (((x.1.1, x.1.2.1), x.2), x.1.2.2), fun x => ((x.1.1.1, x.1.1.2, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
  let E₄ : X.IndexEquiv₂ (((one b).mul ν).mul ι) (ι.mul ((one b).mul ν)) := fun _ => Equiv.prodComm _ _
  have a := (lw S).copies_operator_compat (ν := ι.mul β) (ν' := (ι.mul (one b)).mul β) (fun j q => 1 * ρ j q.1) (fun j x => ρ j x.1.1) _ _ UltrafilterModuleSystem.AsymptoticMatrixCondition.one (.equiv E)
    (.of_forall fun j q' q h => by obtain rfl : q' = E j q := by_contra fun z => h (if_neg z); exact (one_mul _).symm) y
  have e₁ : (fun j => (1 : Matrix (((one b).mul ν).ι j) _ (R j)) ⊗ₖ mx (R j) (E j)) = fun j => mx _ (E₀ j) := by
    funext j; ext ⟨x, x'⟩ ⟨y, y'⟩; by_cases h : x = y <;> simp [mx, h, E₀]
  rw [(lw S).op_one, e₁] at a
  have f : om S E₀ (om S E₁ (S.cp 1 (S.cp ρ y))) = _ := (congrArg (om S E₀) ((lw S).cp_cp (ν' := β) ρ 1 y)).trans a
  show om S E₃ (S.cp 1 (om S E₄ (S.cp ρ y))) = om S E₂ _
  rw [← f, SB.copies_reindex₂, reindex_reindex_trans, reindex_reindex_trans, reindex_reindex_trans]; rfl
theorem widen_eq_spread {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily) (e : BoxSides c.b c.V) (y : S.X ((one c.b).mul e.ix)) :
    Cx.wid S e y = renamedCopies S (ι := (c.Fx.mul (one c.b)).mul c.β) (fun j x => c.π j (c.eF j x.1.1)) y := copy_spread S (ι := c.Fx) (β := c.β) (fun j x => c.π j (c.eF j x)) y
theorem cut_and_truncatedSeriesPolynomial_and_low : MumfordTateTateForms.LU.S.TruncationSmallJet ∧ MumfordTateTateForms.LU.S.TruncatedSeriesPolynomial ∧ MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty := ⟨MumfordTateTateForms.LU.S.cut, MumfordTateTateForms.LU.S.truncatedSeriesPolynomial_of_moving_presentation MumfordTateTateForms.LU.S.truncatedSeriesMoving_holds MumfordTateTateForms.LU.S.polynomialPresentation_holds, MumfordTateTateForms.LU.S.lowProperty_holds⟩
theorem smallJets_auxiliary_statement_holds : AtomsStatement := SA.auxiliary_statement_holds₇
theorem order_statement_holds : OrdStmt := SA.order_statement_holds
theorem smallJets_of_wholeJetsIsometricOnLow : WholeJetsIsometricOnLow → SmallJetsStatement := SB.smallJets_of_wholeJetsIsometricOnLow
end TranscendenceDegreeOne.E
