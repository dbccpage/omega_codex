import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.CharacterDerivative
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.Main

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellWordDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem up_cc (g : GL (Fin n) 𝕜) (i j : Fin n) : (up n.le_succ g).val i.castSucc j.castSucc = g.val i j := by
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Matrix.sub_apply, Fin.val_inj]
theorem up_cl (g : GL (Fin n) 𝕜) (i : Fin n) : (up n.le_succ g).val i.castSucc (Fin.last n) = 0 := by
  have : ∀ k : Fin n, n ≠ k.val := fun k => k.2.ne'
  have h2 : i.val ≠ n := i.2.ne
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, this, h2]
theorem up_lc (g : GL (Fin n) 𝕜) (j : Fin n) : (up n.le_succ g).val (Fin.last n) j.castSucc = 0 := by
  have : ∀ k : Fin n, n ≠ k.val := fun k => k.2.ne'
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, this]
theorem blockEmbedding_last_last₂ (g : GL (Fin n) 𝕜) : (up n.le_succ g).val (Fin.last n) (Fin.last n) = 1 := by
  have : ∀ k : Fin n, n ≠ k.val := fun k => k.2.ne'
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, this]

def lc {α : Type} (z : α) (f : Fin n → α) (a : Fin (n + 1)) : α := Fin.lastCases (motive := fun _ => α) z f a
@[simp] theorem lc_l {α : Type} (z : α) (f : Fin n → α) : lc z f (Fin.last n) = z := by simp [lc]
@[simp] theorem lc_c {α : Type} (z : α) (f : Fin n → α) (i : Fin n) : lc z f i.castSucc = f i := by simp [lc]

def Q1 (A : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun a b => lc 0 (fun i => lc 0 (fun j => A i j) b) a
def Q2 (b : Fin n → 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun a k => lc 0 (fun i => lc (b i) (fun _ => 0) k) a
def Q3 (c : 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun a k => lc (lc c (fun _ => 0) k) (fun _ => 0) a
def Q4 (y : Fin n → 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun a k => lc (lc 0 (fun j => y j) k) (fun _ => 0) a
def bk (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := of fun i j => Z i.castSucc j.castSucc

theorem split (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :
    Z = Q1 (bk Z) + Q2 (fun i => Z i.castSucc (Fin.last n)) + Q3 (Z (Fin.last n) (Fin.last n)) + Q4 (fun j => Z (Fin.last n) j.castSucc) := by
  ext a b
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;> simp [Q1, Q2, Q3, Q4, bk]

theorem blockEmbedding_mul_columnMatrix (h : GL (Fin n) 𝕜) (b : Fin n → 𝕜) : (up n.le_succ h).val * Q2 b = Q2 (h.val *ᵥ b) := by
  ext a k
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) k <;>
    simp [Q2, up_cc, up_cl, up_lc, blockEmbedding_last_last₂, mulVec, dotProduct]
theorem nilpotentBlock_mul_embed (h : GL (Fin n) 𝕜) (b : Fin n → 𝕜) : Q2 b * (up n.le_succ h).val = Q2 b := by
  ext a k
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) k <;>
    simp [Q2, up_cc, up_cl, up_lc, blockEmbedding_last_last₂]
theorem nilpotentBlock_mul_nilpotentBlock (b b' : Fin n → 𝕜) : Q2 b * Q2 b' = 0 := by
  ext a k
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [Q2]

def E1 (A : Matrix (Fin n) (Fin n) 𝕜) (u : ℝ) : GL (Fin (n + 1)) 𝕜 := up n.le_succ (ex ((u : 𝕜) • A))
def E2 (b : Fin n → 𝕜) (u : ℝ) : GL (Fin (n + 1)) 𝕜 := ⟨1 + u • Q2 b, 1 - u • Q2 b,
  by simp [add_mul, mul_sub, nilpotentBlock_mul_nilpotentBlock], by simp [sub_mul, mul_add, nilpotentBlock_mul_nilpotentBlock]⟩
def E3 (c : 𝕜) (u : ℝ) : GL (Fin (n + 1)) 𝕜 := dg (lc (eu c u) fun _ => 1)
def E4 (y : Fin n → 𝕜) (u : ℝ) : GL (Fin (n + 1)) 𝕜 := sg (n + 1) * ur (u • y) * (sg (n + 1))⁻¹

theorem E1_0 (A : Matrix (Fin n) (Fin n) 𝕜) : E1 A 0 = 1 := by
  have : ex (((0 : ℝ) : 𝕜) • A) = 1 := by apply Units.ext; simp [ex]
  rw [E1, this, map_one]
theorem E2_0 (b : Fin n → 𝕜) : E2 b 0 = 1 := by apply Units.ext; simp [E2]
theorem scalarOneParameter_zero (c : 𝕜) : (E3 c 0 : GL (Fin (n + 1)) 𝕜) = 1 := by
  apply Units.ext; ext a k
  refine Fin.lastCases ?_ (fun i => ?_) a <;> simp [E3, dg, expUnit_zero₅, Matrix.diagonal_apply, Matrix.one_apply]
theorem vectorOneParameter_zero (y : Fin n → 𝕜) : E4 y 0 = 1 := by
  have : ur (0 : Fin n → 𝕜) = 1 := by
    have := (JacquetUnipotentRow.main 𝕜 n).2.1 0 0
    rw [add_zero] at this
    exact mul_eq_left.1 this
  simp [E4, this]

theorem E1_d (A : Matrix (Fin n) (Fin n) 𝕜) (a b) : HasDerivAt (fun u => (E1 A u).val a b) (Q1 A a b) 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;>
    simp only [E1, up_cc, up_cl, up_lc, blockEmbedding_last_last₂, Q1, of_apply, lc_l, lc_c]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact MatrixDerivatives.exp_entry A i j
theorem E2_d (y : Fin n → 𝕜) (a b) : HasDerivAt (fun u => (E2 y u).val a b) (Q2 y a b) 0 := by
  simp only [E2, Matrix.add_apply, Matrix.smul_apply]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Q2 y a b)).const_add ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) a b)
theorem hasDerivAt_scalarOneParameter_entry (c : 𝕜) (a b : Fin (n + 1)) : HasDerivAt (fun u => (E3 c u : GL (Fin (n + 1)) 𝕜).val a b) (Q3 c a b) 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;>
    simp only [E3, dg, Q3, of_apply, lc_l, lc_c, Matrix.diagonal_apply]
  · simpa using hasDerivAt_eu_val_zero c
  · have : Fin.last n ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
    simp only [if_neg this]; exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
theorem cycle_conj_rowUnipotent_apply (y : Fin n → 𝕜) (a b : Fin (n + 1)) : (sg (n + 1) * ur y * (sg (n + 1))⁻¹).val a b = (1 + Q4 y) a b := by
  obtain ⟨u1, -, -, u4, u5, u6, u7⟩ := JacquetUnipotentRow.main 𝕜 n
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;>
    simp [u4, u5, u6, u7, u1, Q4, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
theorem hasDerivAt_vectorOneParameter_entry (y : Fin n → 𝕜) (a b) : HasDerivAt (fun u => (E4 y u).val a b) (Q4 y a b) 0 := by
  simp only [E4, cycle_conj_rowUnipotent_apply, Matrix.add_apply]
  have e : ∀ u : ℝ, Q4 (u • y) a b = u • Q4 y a b := by
    intro u
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;> simp [Q4]
  simp only [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Q4 y a b)).const_add ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) a b)

theorem V1 (h : GL (Fin n) 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜) (u : ℝ) : up n.le_succ h * E1 A u = up n.le_succ (h * ex ((u : 𝕜) • A)) := by
  rw [E1, map_mul]
theorem V2 (h : GL (Fin n) 𝕜) (b : Fin n → 𝕜) (u : ℝ) : up n.le_succ h * E2 b u = E2 (h.val *ᵥ b) u * up n.le_succ h := by
  apply Units.ext
  simp only [Units.val_mul, E2, mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, blockEmbedding_mul_columnMatrix, nilpotentBlock_mul_embed]
theorem E2_uni (b : Fin n → 𝕜) (u : ℝ) : Uni (E2 b u) := by
  intro a k hk
  have : Q2 b a k = 0 := by
    revert hk
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [Q2]
  simp [E2, this, Matrix.one_apply]
theorem V3 (h : GL (Fin n) 𝕜) (c : 𝕜) (u : ℝ) : up n.le_succ h * E3 c u = E3 c u * up n.le_succ h := by
  apply Units.ext; ext a k
  simp only [Units.val_mul, E3, dg, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [up_cc, up_cl, up_lc, blockEmbedding_last_last₂]
theorem V4 (y x : Fin n → 𝕜) (u : ℝ) : E4 y u * (sg (n + 1) * ur x) = sg (n + 1) * ur (u • y + x) := by
  rw [← (JacquetUnipotentRow.main 𝕜 n).2.1, E4]; group

end GeneralLinearForms.Proofs₂.CellWordDerivatives
