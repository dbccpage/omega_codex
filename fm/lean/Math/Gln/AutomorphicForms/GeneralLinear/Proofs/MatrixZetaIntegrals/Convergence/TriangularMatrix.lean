import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.BoundedTorusElements
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.CompactSets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.Proofs₂.ReductionIntegrability (box_mul box_mono one_box realIdele_mem_box)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem box_zero {C : ℝ} (h : 0 ≤ C) : (0 : Ad k) ∈ box C := ⟨by simpa using h, fun v => by simp⟩

theorem box_neg {C : ℝ} {x : Ad k} (h : x ∈ box C) : -x ∈ box C :=
  ⟨by rw [map_neg, norm_neg]; exact h.1, fun v => by rw [map_neg, norm_neg]; exact h.2 v⟩

theorem box_add (B : AdeleComponentProperties k) {C C' : ℝ} {x y : Ad k} (hx : x ∈ box C) (hy : y ∈ box C') : x + y ∈ box (C + C') :=
  ⟨by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add hx.1 hy.1),
    fun v => by rw [map_add]; exact ((B.nrm v _).2.2 _).2.trans (max_le (hx.2 v) (hy.2 v))⟩

theorem box_prod {ι : Type} (s : Finset ι) (f : ι → Ad k) {c : ℝ} (h : ∀ i ∈ s, f i ∈ box c) :
    ∏ i ∈ s, f i ∈ box (c ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using one_box
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact box_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem box_det (B : AdeleComponentProperties k) (A : Matrix (Fin n) (Fin n) (Ad k)) {c : ℝ} (h : ∀ i j, A i j ∈ box c) :
    A.det ∈ box (n.factorial * c ^ n) := by
  rw [Matrix.det_apply]
  have := GeneralLinearForms.Proofs₂.IwasawaCompactSets.box_sum B (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ => Equiv.Perm.sign σ • ∏ i, A (σ i) i) (c := c ^ n) (fun σ _ => by
      have h1 : ∏ i, A (σ i) i ∈ box (c ^ n) := by
        have := box_prod (Finset.univ : Finset (Fin n)) (fun i => A (σ i) i) (c := c) fun i _ => h _ _
        simpa using this
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
      · rw [e, one_smul]; exact h1
      · rw [e, Units.neg_smul, one_smul]; exact box_neg h1)
  simpa [Finset.card_univ, Fintype.card_perm] using this

theorem box_adj (B : AdeleComponentProperties k) (A : Matrix (Fin n) (Fin n) (Ad k)) {c : ℝ} (h1 : 1 ≤ c) (h : ∀ i j, A i j ∈ box c) (i j : Fin n) :
    A.adjugate i j ∈ box (n.factorial * c ^ n) := by
  rw [Matrix.adjugate_apply]
  refine box_det B _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact box_mono h1 one_box
    · exact box_zero (by linarith)
  · exact h a b

def Mx (x : Fin (n * n) → Ad k) (t : Fin n → (Ad k)ˣ) : Matrix (Fin n) (Fin n) (Ad k) :=
  Matrix.of fun i j => if i = j then (t i).val else if i < j then x (finProdFinEquiv (i, j)) else 0

theorem det_triangularMatrix (x : Fin (n * n) → Ad k) (t : Fin n → (Ad k)ˣ) : (Mx x t).det = ∏ i, (t i).val := by
  rw [Matrix.det_of_upperTriangular]
  · simp [Mx]
  · intro i j hij
    have h1 : j < i := hij
    simp [Mx, h1.ne', h1.le.not_gt]

theorem mul_diagonal_val_apply (y : G k n) (t : Fin n → (Ad k)ˣ) (i j : Fin n) : (y * dg t).val i j = y.val i j * (t j).val := by
  rw [Units.val_mul]; simp [dg, Matrix.mul_diagonal]

end GeneralLinearForms.Proofs₂.MatrixZetaConvergence
