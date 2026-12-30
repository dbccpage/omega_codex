import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TruncatedSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CoefficientSequences
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators

section mat
variable {R : Type} [CommRing R] {m : ℕ}

def LR (B : GL (Fin (m + 1)) R) : Prop := ∀ b, B.val (Fin.last m) b = if Fin.last m = b then 1 else 0

theorem centreMirabolic_mul_left {B A : GL (Fin (m + 1)) R} (hB : LR B) (hA : HasLastRowZeroOffDiagonal A) : HasLastRowZeroOffDiagonal (B * A) := by
  intro b hb
  show (B.val * A.val) (Fin.last m) b = 0
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
  · rw [hA b hb, mul_zero]
  · intro c _ hc; rw [hB c, if_neg (Ne.symm hc), zero_mul]
  · simp

theorem lr_up (hm : St_mat) (a : GL (Fin m) R) : LR (up m.le_succ a) := by
  intro b
  rw [((hm R (m + 1)).up m m.le_succ a).2.2.2.2, dif_neg (by simp)]

theorem lr_col (hm : St_mat) (p : ℕ) (x : Fin p → R) : LR (col p x : GL (Fin (m + 1)) R) := by
  intro b
  exact ((hm R (m + 1)).col p x x).1.1 _ b (Fin.le_last b)
end mat

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem ideleLogNorm_one (hl : IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have := hl.mul 1 1
  rw [mul_one] at this; linarith

theorem logDet_mul_of_ideleLogNorm (hl : IdeleLogNormProperties k) (a b : G k m) : lnd (a * b) = lnd a + lnd b := by
  unfold lnd; rw [map_mul, hl.mul]

theorem logDet_column (hm : St_mat) (hl : IdeleLogNormProperties k) (p : ℕ) (x : Fin p → Ad k) : lnd (col p x : G k m) = 0 := by
  unfold lnd
  rw [((hm (Ad k) m).z0 _).2.2.2.2.2.2 ((hm (Ad k) m).col p x x).1.1, ideleLogNorm_one hl]

def NN (g : G k (m + 1)) : Set (G k (m + 1)) := {g' | ∃ (h : G k m) (x : Fin m → Ad k), lnd h = 0 ∧ g' = uh h * (col m x * g)}

theorem column_zero₂ (hm : St_mat) (p : ℕ) : (col p (0 : Fin p → Ad k) : G k (m + 1)) = 1 := by
  have := ((hm (Ad k) (m + 1)).col p 0 0).2.1
  rw [add_zero] at this
  exact (mul_eq_left (a := (col p (0 : Fin p → Ad k) : G k (m + 1)))).1 this.symm

theorem nn_self (hm : St_mat) (hl : IdeleLogNormProperties k) (g : G k (m + 1)) : g ∈ NN g :=
  ⟨1, 0, by unfold lnd; rw [map_one, ideleLogNorm_one hl], by rw [map_one, column_zero₂ hm, one_mul, one_mul]⟩

theorem nn_col (hm : St_mat) (hl : IdeleLogNormProperties k) {g g' : G k (m + 1)} (h' : g' ∈ NN g) (p : ℕ) (hp : p ≤ m) (x' : Fin p → Ad k) :
    col p x' * g' ∈ NN g := by
  obtain ⟨h, x, h0, rfl⟩ := h'
  rcases hp.lt_or_eq with hp | rfl
  · refine ⟨col p x' * h, x, by rw [logDet_mul_of_ideleLogNorm hl, logDet_column hm hl, h0, add_zero], ?_⟩
    rw [map_mul, ((hm (Ad k) (m + 1)).reductionTheoryField1.2 p m hp.le m.le_succ).2 hp x', mul_assoc]
  · refine ⟨h, h⁻¹.val *ᵥ x' + x, h0, ?_⟩
    have e := ((hm (Ad k) (p + 1)).cj p p.le_succ h (h⁻¹.val *ᵥ x')).1
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at e
    rw [((hm (Ad k) (p + 1)).col p _ _).2.1, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    show _ = up p.le_succ h * _ * _ * _
    rw [e]

theorem nn_r {g g' : G k (m + 1)} (h' : g' ∈ NN g) (r : G k (m + 1)) : g' * r ∈ NN (g * r) := by
  obtain ⟨h, x, h0, rfl⟩ := h'
  exact ⟨h, x, h0, by simp only [mul_assoc]⟩

theorem mem_locallyCentreMirabolic_aux (hm : St_mat) {S : Finset (Pl k)} {g g' : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) (h' : g' ∈ NN g) : g' ∈ CentreMirabolicLocus S := by
  obtain ⟨h, x, h0, rfl⟩ := h'
  have key : ∀ (R' : Type) [CommRing R'] (f : Ad k →+* R'), HasLastRowZeroOffDiagonal (GeneralLinearGroup.map f g) →
      HasLastRowZeroOffDiagonal (GeneralLinearGroup.map f (uh h * (col m x * g))) := by
    intro R' _ f hz
    rw [map_mul, map_mul, ((hm (Ad k) (m + 1)).map R' f).1, ((hm (Ad k) (m + 1)).map R' f).2.1]
    exact centreMirabolic_mul_left (lr_up hm _) (centreMirabolic_mul_left (lr_col hm _ _) hz)
  exact ⟨key _ pinf hg.1, fun u hu => key _ (pv u) (hg.2 u hu)⟩

theorem loc [AdeleTopologyProperties k] (c : k) (Y' : Set (G k (m + 1))) (hY : ∀ p ≤ m, ∀ (x : Fin p → Ad k), ∀ g ∈ Y', col p x * g ∈ Y')
    (F F' : G k (m + 1) → ℂ) (h : ∀ g ∈ Y', F g = F' g) (j : ℕ) : ∀ g ∈ Y', coF c F j g = coF c F' j g := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro g hg
    show step c _ _ g = step c _ _ g
    unfold step
    congr 1
    funext x
    rw [ih _ (hY _ (by omega) x g hg)]

end GeneralLinearForms.Proofs₂.CoefficientSequences
