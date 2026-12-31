import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.LowerExponent
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.RootProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.TorusIntegralRootProduct (T P rt' P_step prod_rootCoordinate_eq P_top T_P T_mul)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fin_sum (f : ℕ → ℝ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ i : Fin n with Q i.val, f i.val = ∑ i ∈ (range n).filter Q, f i := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if Q i then f i else 0) n

def torusLogNorm (u : Fin n → (Ad k)ˣ) (i : ℕ) : ℝ := ln (T u i)

theorem torusLogNorm_fin (hl : IdeleLogNormProperties k) (u : Fin n → (Ad k)ˣ) (i : Fin n) : torusLogNorm u i.val = ln (u i) := by
  simp [torusLogNorm, T]

theorem torusLogNorm_mul (hl : IdeleLogNormProperties k) (s t : Fin n → (Ad k)ˣ) (i : ℕ) : torusLogNorm (s * t) i = torusLogNorm s i + torusLogNorm t i := by
  simp only [torusLogNorm, T_mul, hl.mul]

theorem Sq_fin (hl : IdeleLogNormProperties k) (t : Fin n → (Ad k)ˣ) (j : Fin n) :
    (∑ i : Fin n with i ≤ j, ln (t i)) = PartialSumSucc (torusLogNorm t) j.val := by
  have : (∑ i : Fin n with i ≤ j, ln (t i)) = ∑ i : Fin n with i.val ≤ j.val, torusLogNorm t i.val := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [torusLogNorm_fin hl]; simp only [Fin.le_iff_val_le_val]
  rw [this, fin_sum (torusLogNorm t) (· ≤ j.val)]
  unfold PartialSumSucc; congr 1; ext i; simp; omega

theorem logNormSection_add (hl : IdeleLogNormProperties k) (x y : ℝ) : zr k (x + y) = zr k x * zr k y := hl.zr'.2 x y
theorem logNormSection_zero (hl : IdeleLogNormProperties k) : zr k 0 = 1 := by
  have h := hl.zr'.2 0 0; simpa using h
theorem logNorm_logNormSection (hl : IdeleLogNormProperties k) (x : ℝ) : ln (zr k x) = x := (hl.zr x).1

variable (k) in
def fw (p : ℕ) (t : Fin n → (Ad k)ˣ) (j : Fin n) : (Ad k)ˣ :=
  if j.val < p then (if j.val = 0 then t j else t j * zr k (-(PartialSumSucc (torusLogNorm t) j.val / (j.val + 1)))) else rt' t j
variable (k) in
def bw (p : ℕ) (u : Fin n → (Ad k)ˣ) (j : Fin n) : (Ad k)ˣ :=
  if j.val < p then (if j.val = 0 then u j else u j * zr k (mm (torusLogNorm u) j.val)) else P u j.val

theorem torusLogNorm_forward (hl : IdeleLogNormProperties k) (p : ℕ) (t : Fin n → (Ad k)ˣ) (i : ℕ) (hp : i < p) (hn : i < n) :
    torusLogNorm (fw k p t) i = lam (torusLogNorm t) i := by
  have e : torusLogNorm (fw k p t) i = ln (fw k p t ⟨i, hn⟩) := torusLogNorm_fin hl _ ⟨i, hn⟩
  rw [e]; simp only [fw, if_pos (show (⟨i, hn⟩ : Fin n).val < p from hp)]
  by_cases h0 : i = 0
  · subst h0; simp only [lam, if_pos]; rw [← torusLogNorm_fin hl t ⟨0, hn⟩]
  · simp only [if_neg h0, lam, hl.mul, logNorm_logNormSection hl]
    rw [← torusLogNorm_fin hl t ⟨i, hn⟩]; ring

theorem torusLogNorm_backward (hl : IdeleLogNormProperties k) (p : ℕ) (u : Fin n → (Ad k)ˣ) (i : ℕ) (hp : i < p) (hn : i < n) :
    torusLogNorm (bw k p u) i = coordsOfReduced (torusLogNorm u) i := by
  have e : torusLogNorm (bw k p u) i = ln (bw k p u ⟨i, hn⟩) := torusLogNorm_fin hl _ ⟨i, hn⟩
  rw [e]; simp only [bw, if_pos (show (⟨i, hn⟩ : Fin n).val < p from hp)]
  by_cases h0 : i = 0
  · subst h0; simp only [coordsOfReduced, if_pos]; rw [← torusLogNorm_fin hl u ⟨0, hn⟩]
  · simp only [if_neg h0, coordsOfReduced, hl.mul, logNorm_logNormSection hl]
    rw [← torusLogNorm_fin hl u ⟨i, hn⟩]

theorem mm_congr_of_eq_on_le {u v : ℕ → ℝ} {j : ℕ} (h : ∀ i ≤ j, u i = v i) : mm u j = mm v j := by
  unfold mm; rw [h 0 (Nat.zero_le _)]
  congr 1; refine sum_congr rfl fun i hi => ?_; simp at hi; rw [h i (by omega)]
theorem Sq_congr {u v : ℕ → ℝ} {j : ℕ} (h : ∀ i ≤ j, u i = v i) : PartialSumSucc u j = PartialSumSucc v j := by
  unfold PartialSumSucc; refine sum_congr rfl fun i hi => ?_; simp at hi; rw [h i (by omega)]

end GeneralLinearForms.Proofs₂.ReductionTorusIntegral
