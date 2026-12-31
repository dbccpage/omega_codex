import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.AveragingOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Topology Filter
noncomputable section
namespace ArtinGaloisProofs.LocalAveragingAdjoint
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging

instance kProper (x : LocalCorrespondence.LF) : ProperSpace x.K := SymplecticTransfer.fvProper x.v
instance kBorel (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩
instance kSC (x : LocalCorrespondence.LF) : SecondCountableTopology x.K := inferInstance
instance gBorel (x : LocalCorrespondence.LF) (n : ℕ) : BorelSpace (x.G n) := ⟨rfl⟩
instance gLC (x : LocalCorrespondence.LF) (n : ℕ) : LocallyCompactSpace (x.G n) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) x.K) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → x.K))
  infer_instance
instance gSC (x : LocalCorrespondence.LF) (n : ℕ) : SecondCountableTopology (x.G n) :=
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) x.K) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → x.K))
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) x.K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

variable {x : LocalCorrespondence.LF}

def ColumnStrictUpperPart {n : ℕ} (j : Fin n) (z : Fin j.val → x.K) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i c =>
  if h : c = j ∧ i.val < j.val then z ⟨i.val, h.2⟩ else 0

theorem columnUnipotent_eq_one_add {n : ℕ} (j : Fin n) (z : Fin j.val → x.K) : unipotentOfColumn j z = 1 + ColumnStrictUpperPart j z := by
  refine Matrix.ext fun i c => ?_
  simp only [unipotentOfColumn, ColumnStrictUpperPart, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases hic : i = c
  · subst hic
    have : ¬ (i = j ∧ i.val < j.val) := fun h => absurd h.2 (by rw [h.1]; exact lt_irrefl _)
    rw [dif_neg this]; simp
  · simp [hic]

theorem columnNilpotent_add {n : ℕ} (j : Fin n) (z w : Fin j.val → x.K) : ColumnStrictUpperPart j (z + w) = ColumnStrictUpperPart j z + ColumnStrictUpperPart j w := by
  refine Matrix.ext fun i c => ?_; simp only [ColumnStrictUpperPart, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem columnNilpotent_zero {n : ℕ} (j : Fin n) : ColumnStrictUpperPart j (0 : Fin j.val → x.K) = 0 := by
  refine Matrix.ext fun i c => ?_; simp only [ColumnStrictUpperPart, Matrix.of_apply, Matrix.zero_apply]; split_ifs <;> simp

theorem columnNilpotent_mul_eq_zero {n : ℕ} (j : Fin n) (z w : Fin j.val → x.K) : ColumnStrictUpperPart j z * ColumnStrictUpperPart j w = 0 := by
  refine Matrix.ext fun i c => ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [ColumnStrictUpperPart, Matrix.of_apply]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

theorem columnUnipotent_mul {n : ℕ} (j : Fin n) (z w : Fin j.val → x.K) : unipotentOfColumn j z * unipotentOfColumn j w = unipotentOfColumn j (z + w) := by
  rw [columnUnipotent_eq_one_add, columnUnipotent_eq_one_add, columnUnipotent_eq_one_add, columnNilpotent_add, add_mul, mul_add, mul_add, columnNilpotent_mul_eq_zero]; noncomm_ring

theorem columnUnipotent_zero {n : ℕ} (j : Fin n) : unipotentOfColumn j (0 : Fin j.val → x.K) = 1 := by
  rw [columnUnipotent_eq_one_add, columnNilpotent_zero, add_zero]

def U {n : ℕ} (j : Fin n) (z : Fin j.val → x.K) : x.G n :=
  ⟨unipotentOfColumn j z, unipotentOfColumn j (-z), by rw [columnUnipotent_mul, add_neg_cancel, columnUnipotent_zero],
    by rw [columnUnipotent_mul, neg_add_cancel, columnUnipotent_zero]⟩

theorem continuous_columnUnipotent {n : ℕ} (j : Fin n) : Continuous (fun z : Fin j.val → x.K => unipotentOfColumn j z) := by
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [unipotentOfColumn, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const

theorem U_cont {n : ℕ} (j : Fin n) : Continuous (U (x := x) j) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_columnUnipotent j, (continuous_columnUnipotent j).comp continuous_neg⟩

theorem ev_val {n : ℕ} (W : x.G n → ℂ) (g : x.G n) : LocalCorrespondence.ev W g.val = W g := by
  unfold LocalCorrespondence.ev
  rw [dif_pos ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero]
  congr 1
  exact Units.ext rfl

theorem column_lattice_eq {n : ℕ} (j : Fin n) (m : ℕ) :
    columnLattice₃ (x := x) j m = Set.univ.pi fun _ => Metric.closedBall (0 : x.K) ((x.q : ℝ) ^ m) := by
  ext z; simp [columnLattice₃, Set.mem_pi, Metric.mem_closedBall, dist_zero_right]

theorem isCompact_latt₂ {n : ℕ} (j : Fin n) (m : ℕ) : IsCompact (columnLattice₃ (x := x) j m) := by
  rw [column_lattice_eq]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _

def aC (D : LocalCorrespondence.Ms x) {n : ℕ} (j : Fin n) (m : ℕ) (z : Fin j.val → x.K) : ℂ :=
  ((Measure.pi fun _ : Fin j.val => D.dx) (columnLattice₃ (x := x) j m)).toReal⁻¹ *
    (if hj : 0 < j.val then (D.ψ (z ⟨j.val - 1, by omega⟩) : ℂ) else 1)

theorem aC_cont (D : LocalCorrespondence.Ms x) {n : ℕ} (j : Fin n) (m : ℕ) : Continuous (aC D j m) := by
  unfold aC
  refine continuous_const.mul ?_
  by_cases hj : 0 < j.val
  · simp only [hj, dif_pos]
    have := D.cont
    fun_prop
  · simp only [hj, dif_neg, not_false_eq_true]; exact continuous_const

theorem colAvg_eq (D : LocalCorrespondence.Ms x) {n : ℕ} (j : Fin n) (m : ℕ) (W : x.G n → ℂ) :
    colAvg D j m W = T ((Measure.pi fun _ => D.dx).restrict (columnLattice₃ j m)) (U j) (aC D j m) W := by
  funext g; unfold colAvg T aC
  rw [← integral_const_mul]; congr 1; funext z
  rw [show g.val * unipotentOfColumn j z = (g * U j z).val from rfl, ev_val]; ring

theorem colAdj_eq (D : LocalCorrespondence.Ms x) {n : ℕ} (j : Fin n) (m : ℕ) (h : x.G n → ℂ) :
    colAdj D j m h = AdjointAveragingOperator ((Measure.pi fun _ => D.dx).restrict (columnLattice₃ j m)) (U j) (aC D j m) h := by
  funext g; unfold colAdj AdjointAveragingOperator aC
  rw [← integral_const_mul]; congr 1; funext z
  rw [show g.val * unipotentOfColumn j (-z) = (g * (U j z)⁻¹).val from rfl, ev_val]; ring

theorem pAvg_eq {n : ℕ} (μ : Measure (x.G n)) (W : x.G n → ℂ) : pAvg μ W = T μ id (fun _ => 1) W := by
  funext g; simp [pAvg, T]

theorem pAdj_eq {n : ℕ} (μ : Measure (x.G n)) (h : x.G n → ℂ) : pAdj μ h = AdjointAveragingOperator μ id (fun _ => 1) h := by
  funext g; simp [pAdj, AdjointAveragingOperator]

end ArtinGaloisProofs.LocalAveragingAdjoint
