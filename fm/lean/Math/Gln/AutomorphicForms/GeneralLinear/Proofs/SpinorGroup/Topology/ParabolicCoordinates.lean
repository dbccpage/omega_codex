import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Topology.ClosedNormaliser

open Matrix Topology
open scoped Classical Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorParabolicCoordinates
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} {d : Bool}

def ConjugatedGeneratorMatrix (g : SpinorGL R n) : Matrix (Fin n) (Fin n) R := of fun i j => ((g⁻¹).val * fM R i * g.val) (oo n) (ix n {j})
def LeviCoordinateMatrix (g : SpinorGL R n) : Matrix (Fin n) (Fin n) R := of fun i j => (g.val * fM R i * (g⁻¹).val) (oo n) (ix n {j})
def TransposedRowSpinorMatrix (H : Matrix (Fin n) (Fin n) R) : SpinorMatrix R n := (cliffordProductRowMatrix fun i => lc (fM R) (Hᵀ i))ᵀ
def UnipotentCoordinate (d : Bool) (g : SpinorGL R n) (α : RadicalRoot d n) : R :=
  ((ww R n).val * (g.val * TransposedRowSpinorMatrix (LeviCoordinateMatrix g) * ((g⁻¹).val (oo n) (oo n) • 1)) * ((ww R n)⁻¹).val) (oo n) (ix n {α.1.1, α.1.2})
def Psi (d : Bool) (g : SpinorGL R n) :
    (RadicalRoot d n → R) × (R × Rᵐᵒᵖ) × (Matrix (Fin n) (Fin n) R × (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ) :=
  (UnipotentCoordinate d g, (g.val (oo n) (oo n), MulOpposite.op ((g⁻¹).val (oo n) (oo n))), (ConjugatedGeneratorMatrix g, MulOpposite.op (LeviCoordinateMatrix g)))

theorem nb0 (hnn : St_nn) : nb (0 : RadicalRoot d n → R) = 1 := by
  rw [nb, (hnn R n d).mul.1, mul_one, mul_inv_cancel]

theorem pp_val_oo_oo_eq_scalar (hpp : AllParabolicSubgroupProperties) (a : ParabolicCoordinates d n R) : (pp a).val (oo n) (oo n) = a.2.1.val := by
  have e := congrFun ((hpp R n d).row a 1) (oo n)
  simpa using e

theorem pp_inv_val_oo_oo_and_Hv_pp (hnn : St_nn) (hpp : AllParabolicSubgroupProperties) (a : ParabolicCoordinates d n R) :
    ((pp a)⁻¹).val (oo n) (oo n) = (a.2.1⁻¹).val ∧ ConjugatedGeneratorMatrix (pp a) = a.2.2.val := by
  obtain ⟨e1, e2⟩ := (hpp R n d).ent a 0 _ rfl
  rw [nb0 hnn, mul_one] at e1 e2
  refine ⟨e1, ?_⟩
  ext i j
  have := e2 i j
  rw [inv_inv] at this
  simp only [ConjugatedGeneratorMatrix, of_apply]
  exact this

theorem Hi_eq (g : SpinorGL R n) : LeviCoordinateMatrix g = ConjugatedGeneratorMatrix g⁻¹ := by
  ext i j; simp only [LeviCoordinateMatrix, ConjugatedGeneratorMatrix, of_apply, inv_inv]

theorem leviCoordinateMatrix_parabolicElement (hnn : St_nn) (hpp : AllParabolicSubgroupProperties) (a : ParabolicCoordinates d n R) : LeviCoordinateMatrix (pp a) = (a.2.2⁻¹).val := by
  rw [Hi_eq, (hpp R n d).inv a, (pp_inv_val_oo_oo_and_Hv_pp hnn hpp _).2]

theorem transposedRowSpinorMatrix_inv_eq (hmt : AllLeviEmbeddingProperties) (h : GL (Fin n) R) : TransposedRowSpinorMatrix ((h⁻¹).val) = ((lv h)⁻¹).val := by
  rw [lv_inv_val_eq_transpose_rowM hmt h]; rfl

theorem Xv_pp_eq_fst (hmt : AllLeviEmbeddingProperties) (hnn : St_nn) (hpp : AllParabolicSubgroupProperties) (a : ParabolicCoordinates d n R) : UnipotentCoordinate d (pp a) = a.1 := by
  funext α
  have hz := (pp_inv_val_oo_oo_and_Hv_pp hnn hpp a).1
  have e : (pp a).val * TransposedRowSpinorMatrix (LeviCoordinateMatrix (pp a)) * (((pp a)⁻¹).val (oo n) (oo n) • 1) = (nn a.1).val := by
    rw [leviCoordinateMatrix_parabolicElement hnn hpp, transposedRowSpinorMatrix_inv_eq hmt, hz, ← spinScalar_inv_val hmt, ← Units.val_mul, ← Units.val_mul]
    congr 1
    simp [pp, mul_assoc]
  simp only [UnipotentCoordinate]
  rw [e, ← Units.val_mul, ← Units.val_mul]
  exact ((hnn R n d).nb a.1).2.2 α

theorem Psi_comp_parabolicElement (hmt : AllLeviEmbeddingProperties) (hnn : St_nn) (hpp : AllParabolicSubgroupProperties) : (Psi d ∘ (pp : ParabolicCoordinates d n R → SpinorGL R n)) =
    Prod.map id (Prod.map (Units.embedProduct R) (Units.embedProduct (Matrix (Fin n) (Fin n) R))) := by
  funext a
  simp only [Function.comp, Psi, Prod.map, id, Units.embedProduct_apply]
  rw [Xv_pp_eq_fst hmt hnn hpp, pp_val_oo_oo_eq_scalar hpp, (pp_inv_val_oo_oo_and_Hv_pp hnn hpp a).1, (pp_inv_val_oo_oo_and_Hv_pp hnn hpp a).2, leviCoordinateMatrix_parabolicElement hnn hpp]

theorem c_Psi : Continuous (Psi (R := R) (n := n) d) := by
  have cv : Continuous fun g : SpinorGL R n => g.val := Units.continuous_val
  have ci : Continuous fun g : SpinorGL R n => (g⁻¹).val := Units.continuous_coe_inv
  have cHv : Continuous (ConjugatedGeneratorMatrix : SpinorGL R n → _) := continuous_matrix fun i j =>
    ((ci.mul (continuous_const (y := fM R i))).mul cv).matrix_elem (oo n) (ix n {j})
  have cHi : Continuous (LeviCoordinateMatrix : SpinorGL R n → _) := continuous_matrix fun i j =>
    ((cv.mul (continuous_const (y := fM R i))).mul ci).matrix_elem (oo n) (ix n {j})
  have cQ : Continuous (TransposedRowSpinorMatrix : Matrix (Fin n) (Fin n) R → SpinorMatrix R n) :=
    (continuous_rowMatrix fun i => c_lc _ fun j => continuous_id.matrix_transpose.matrix_elem i j).matrix_transpose
  have cX : Continuous (UnipotentCoordinate d : SpinorGL R n → _) := continuous_pi fun α =>
    (((continuous_const (y := (ww R n).val)).mul ((cv.mul (cQ.comp cHi)).mul
      ((ci.matrix_elem (oo n) (oo n)).smul (continuous_const (y := (1 : SpinorMatrix R n)))))).mul
      (continuous_const (y := ((ww R n)⁻¹).val))).matrix_elem (oo n) (ix n {α.1.1, α.1.2})
  exact cX.prodMk (((cv.matrix_elem _ _).prodMk (MulOpposite.continuous_op.comp (ci.matrix_elem _ _))).prodMk
    (cHv.prodMk (MulOpposite.continuous_op.comp cHi)))

theorem range_parabolicElement (hpp : AllParabolicSubgroupProperties) : Set.range (pp : ParabolicCoordinates d n R → SpinorGL R n) =
    (SpinorNormaliser R n d : Set (SpinorGL R n)) ∩ {g | ∀ B, B ≠ oo n → g.val (oo n) B = 0} := by
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨(hpp R n d).mem a, fun B hB => ?_⟩
    have e := congrFun ((hpp R n d).row a 1) B
    simpa [Matrix.one_apply, hB.symm] using e
  · rintro ⟨hg, hB⟩
    obtain ⟨a, rfl⟩ := (hpp R n d).par g hg hB
    exact ⟨a, rfl⟩

theorem closed_range [T2Space R] (hrel : St_rel) (hpp : AllParabolicSubgroupProperties) : IsClosed (Set.range (pp : ParabolicCoordinates d n R → SpinorGL R n)) := by
  rw [range_parabolicElement hpp]
  refine (isClosed_spinorGroup hrel).inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun B => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem _ _) continuous_const

theorem main : St_rel → AllLeviEmbeddingProperties → AllWeylElementProperties → St_nn → AllParabolicSubgroupProperties → St_cont := by
  intro hrel hmt _ hnn hpp R _ n d _ _ _
  refine ⟨continuous_leviEmbedding hmt, c_nn hnn, continuous_parabolicElement hmt hnn, c_act, continuous_parabolicCoordinates_mul, isClosed_spinorGroup hrel, ?_⟩
  have hind : IsInducing (pp : ParabolicCoordinates d n R → SpinorGL R n) := by
    refine IsInducing.of_comp (continuous_parabolicElement hmt hnn) (c_Psi (d := d)) ?_
    rw [Psi_comp_parabolicElement hmt hnn hpp]
    exact IsInducing.id.prodMap
      (Units.isEmbedding_embedProduct.isInducing.prodMap Units.isEmbedding_embedProduct.isInducing)
  exact ⟨⟨hind, (hpp R n d).inj⟩, closed_range hrel hpp⟩

end GeneralLinearForms.Proofs₂.SpinorParabolicCoordinates
