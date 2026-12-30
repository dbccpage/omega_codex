import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.StablePoints.AllBranches

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Mq
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical MumfordTateTateForms.LU Lf
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
open JetModuleSystems.UltrafilterModuleSystem hiding X
open MumfordTateTateForms.LG hiding mon
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S (deg_map)
open JetModuleSystems.S.Kv (le_one)

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {ι κ M : ExponentialSizeIndexSets c.b} {j : ℕ}
variable {F : ℕ → Type} [∀ j, Field (F j)] {S : UltrafilterModuleSystem c.b F CoverAuxTypeFamily} {D : ∀ j, c.NodeFrameData j (F j)} {p a : BoxSides c.b Ax} {o : BoxSides c.b (Fin n)} {e : BoxSides c.b c.V}
  {ρ : ∀ j, 𝓞 K →+* F j} {G : ∀ j, Gd c j (F j)}
variable (ρ) in
abbrev ag : PolynomialMatrixTupleFamily F c.V c.β := fun j i => (ai c j i).map (MvPolynomial.map (ρ j))
variable (F p o a) in
def DiagonalGenerators (ι : ExponentialSizeIndexSets c.b) (j : ℕ) : Set (Matrix ((ι.mul (BranchTransferAuxiliary p o a)).ι j) ((ι.mul (BranchTransferAuxiliary p o a)).ι j) (F j)) :=
  Set.range fun f : Prop → GridJetAlgebra Ax n (F j) => oneKronecker _ (via (ch _ _ _) (diagonal fun b => f (br b)))
theorem diagonal_branch_apply (f : Prop → GridJetAlgebra Ax n (F j)) (y x : (ι.mul (BranchTransferAuxiliary p o a)).ι j) : oneKronecker _ (via (ch _ _ _) (diagonal fun b : c.β.ι j => f (br b))) y x =
    if y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ y.2.2.2 = x.2.2.2 then jetMatrixRepresentation _ _ (f (br y.2.1) (y.2.2.2 ·)) y.2.2.1 x.2.2.1 else 0 := by
  rw [oneKronecker, kroneckerMap_apply, via, gridJetMatrix_apply, one_apply, diagonal_apply]
  by_cases h : y.2.1 = x.2.1 <;> by_cases h' : y.1 = x.1 <;> simp only [h, h', if_true, if_false, true_and, false_and, one_mul, zero_mul, Pi.zero_apply, map_zero, Matrix.zero_apply, ite_self]
theorem mem_span_diagonalGenerators (f : Prop → GridJetAlgebra Ax n (F j)) {t} (h : ∀ y x : (ι.mul (BranchTransferAuxiliary p o a)).ι j, (if y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ y.2.2.2 = x.2.2.2 then
    jetMatrixRepresentation _ _ (f (br y.2.1) (y.2.2.2 ·)) y.2.2.1 x.2.2.1 else 0) = t y x) : t ∈ Submodule.span (F j) (DiagonalGenerators F p a o ι j) :=
  Submodule.subset_span ⟨f, Matrix.ext fun y x => (diagonal_branch_apply f y x).trans (h y x)⟩
theorem graded_one_eq_of_keeps_diagonal {z} (k : IsStableUnderMatrixSets S (DiagonalGenerators F p a o ι) z) : S.gr (dB p o a ι) 1 z = z := by
  refine (De.il.split _ _).2 (Into.span k (.of_forall fun j => ?_))
  rintro _ ⟨t, rfl⟩
  have i : Function.Injective fun (s : ExponentBox₅ (a.e j)) u => (s u : ℕ) := fun _ _ h => funext fun u => Fin.ext (congrFun h u)
  refine mem_span_diagonalGenerators (fun P s => C (.C (t (2 * Function.extend (fun (s : ExponentBox₅ (a.e j)) u => (s u : ℕ)) (fun s => (equivFin _ s : ℕ)) 0 s + if P then 1 else 0)))) fun y x => ?_
  beta_reduce
  rw [i.extend_apply, jetRepresentation_C, jetMulMatrix_C]
  rw [oneKronecker, kronecker_smul, one_kronecker_one, Matrix.smul_apply, one_apply, smul_eq_mul, mul_boole, ← ite_and]
  exact if_congr ⟨fun h => Prod.ext h.1.1 (Prod.ext h.1.2.1 (Prod.ext h.2 h.1.2.2)), fun h => h ▸ ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩ rfl rfl
theorem ug (g : c.cov.Good e) : MatrixTupleBoxCondition e (ag ρ) := fun ε z => (ua g ε z).mono fun j a => by
  rintro _ ⟨i, rfl⟩ x y u; exact (Nat.cast_le.2 (deg_map _ _ _)).trans (a _ ⟨i, rfl⟩ x y u)
variable (D p o a) in
abbrev FirstFactorMatrix : Mat F (BranchTransferAuxiliary p o a) (BranchTransferAuxiliary p o a) := vi (ι := c.β) (κ := c.β) p a o fun j => (D j).U.map cA
variable (D p o a) in
abbrev SecondFactorMatrix : Mat F (BranchTransferAuxiliary p o a) (BranchTransferAuxiliary p o a) := vi (ι := c.β) (κ := c.β) p a o fun j => (D j).V.map cA
theorem commutant_admissible (q : S.AsymptoticMatrixCondition (ι := c.β) (κ := c.β) fun j => ((D j).U * (D j).V).map MvPowerSeries.constantCoeff) : S.AsymptoticMatrixCondition (FirstFactorMatrix D p a o) ∧ S.AsymptoticMatrixCondition (SecondFactorMatrix D p a o) :=
  have := (q.nr (θ' := fun j => (D j).U.map MvPowerSeries.constantCoeff * (D j).V.map MvPowerSeries.constantCoeff) (.of_eq (.of_forall fun _ => Matrix.map_mul))).of_mul (.refl c.β)
  ⟨quasiInvertible_of_constantCoeff this.1, quasiInvertible_of_constantCoeff this.2⟩
theorem q_h (g : c.cov.Good e) (H : ∀ᶠ j in c.UU, Co (D j) (ρ j) (G j)) (qU : S.AsymptoticMatrixCondition (FirstFactorMatrix D p a o)) (qV : S.AsymptoticMatrixCondition (SecondFactorMatrix D p a o)) : S.AsymptoticMatrixCondition (jP ι e fun j => ag ρ j none) := by
  have n : S.AreNearMatrices (fun j => FirstFactorMatrix D p a o j * SecondFactorMatrix D p a o j * FirstFactorMatrix D p a o j) fun j => FirstFactorMatrix D p a o j * aM (ι := c.β) (κ := c.β) (GridModuleFamily D p a o) (fun j => ag ρ j none) j :=
    .of_eq ((H.and (nd c)).mono fun j z => z.1.at (θ := ai c j none) (z.2.2.2.1 none))
  have q : S.AsymptoticMatrixCondition (aM (ι := c.β) (κ := c.β) (JetModuleFamily F e) fun j => ag ρ j none) :=
    quasiIso_mul_matrix (ψ := GridModuleFamily D p a o) ((ug g).sm fun _ => Submodule.subset_span ⟨none, rfl⟩) ((((qU.mul qV).mul qU).nr n).of_mul (.refl _)).2
  exact quasiIso_evalModule_oneKronecker q ι
theorem core (f : Fil' p o a e) (d : GridPointsDistinct F a) (g : c.cov.Good e) (H : ∀ᶠ j in c.UU, Co (D j) (ρ j) (G j))
    (q : S.AsymptoticMatrixCondition (ι := c.β) (κ := c.β) fun j => ((D j).U * (D j).V).map MvPowerSeries.constantCoeff) {y} (m : S.Mod e y) (s : Fa S (fun j i => ag ρ j (some i)) (JetModuleFamily _ e) y) :
    IsStableUnderMatrixSets S (DiagonalGenerators F p a o ι) (S.op (xi D p o a ι e) y) ∧ S.gr (dB p o a ι) 1 (S.op (xi D p o a ι e) y) = S.op (xi D p o a ι e) y := by
  obtain ⟨qU, qV⟩ := commutant_admissible (p := p) (a := a) (o := o) q
  have k := mod_gen (ι := ι) (ν := BranchTransferAuxiliary p o a) (ν' := N0 p a o) (𝒜 := fun _ => {1}) (F := BranchOperator p a o G) (Y := BranchModuleFamily D p a o) (w := WW p a o G) (i := fun j => cl _ _ _ (cA ∘ (G j).2))
    (h := fun j => via (ch _ _ _) ((G j).1 (hS c j))) (f := fun j i => ag ρ j (some i)) (HT c) qU qV (allBranches_matrix_admissible (D := D) f d) ((ug g).sm fun _ => Submodule.subset_span ⟨none, rfl⟩)
    (q_h g H qU qV) (fun ε o => (ug g ε o).mono fun _ a _ ⟨_, e⟩ => a _ ⟨_, e⟩) ((H.and (nd c)).mono fun j z => ⟨rfl, z.1.col,
      fun P => ⟨cl_Y _ _, (via_Y _ _ _).trans (congrArg (· * _) (amplifiedModule_eq_kronecker _ _))⟩, fun x => z.1.commute_gridJet_product _, fun d x => z.1.r₂ (z.2.2.2.1 (some d) x), fun x => z.1.r₁ (z.2.2.2.1 none x)⟩)
  replace k := k.2 y m s (Into.span (le_one y) (.of_forall fun j _ ⟨_, m, e⟩ => Submodule.subset_span (by rw [e, m]; simp)))
  rw [(op_allBranches_matrix_eq_op_xi H (xi_admissible f d qU ι)).2] at k
  replace k : IsStableUnderMatrixSets S (DiagonalGenerators F p a o ι) _ := Into.span k (H.mono fun j H _ ⟨f, e⟩ => Submodule.subset_span ⟨1, rfl, _, ⟨fun x => H.dg f _, fun P => via_Y _ _ _⟩, e.symm⟩)
  exact ⟨k, graded_one_eq_of_keeps_diagonal k⟩

end TranscendenceDegreeOne.E.Mq
