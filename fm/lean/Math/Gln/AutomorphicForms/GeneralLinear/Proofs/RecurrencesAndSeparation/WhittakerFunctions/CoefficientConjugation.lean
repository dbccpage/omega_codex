import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerRecurrences
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Invariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.FourierCoefficientConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem rational_diagonal_val (t : Fin n → kˣ) : (rat (dg t) : G k n).val = Matrix.diagonal fun i => algebraMap k (Ad k) (t i : k) := by
  show (Matrix.diagonal fun i => ((t i : kˣ) : k)).map (algebraMap k (Ad k)) = _
  rw [Matrix.diagonal_map (map_zero _)]

theorem conj_col (c : kˣ) {q : ℕ} (hq : q < n) (x : Fin q → Ad k) :
    (rat (dc n c) : G k n) * col q x = col q (fun i => algebraMap k (Ad k) ((c ^ (q - i.val) : kˣ) : k) * x i) * rat (dc n c) := by
  refine Units.ext ?_
  show (rat (dc n c) : G k n).val * (1 + blk _) = (1 + blk _) * (rat (dc n c) : G k n).val
  unfold dc
  rw [rational_diagonal_val, mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold blk
  simp only [of_apply]
  split_ifs with h1 h2
  · have e : ((c ^ (n - 1 - a.val) : kˣ) : k) = ((c ^ (q - a.val) : kˣ) : k) * ((c ^ (n - 1 - b.val) : kˣ) : k) := by
      rw [← Units.val_mul, ← pow_add]; congr 2; omega
    rw [e, map_mul]; ring
  · simp
  · simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → WhittakerCoefficientTranslate := by
  intro _ _ ha hψ' _ _ _ hm co1 co2 k _ _ _ n c φ hφ
  have hψ := ps_of hψ' k
  have Cc := co1 k n c.val
  have C1 := co1 k n 1
  have key : ∀ t p, n - 1 - p = t → ∀ g, co c.val p ⇑φ g = co 1 p ⇑φ (rat (dc n c) * g) := fun t => by
    induction t with
    | zero =>
      intro p hp g
      rw [Cc.top p _ (by omega), C1.top p _ (by omega)]
      exact (hφ _ g ((hm k n).z0 _).2.2.2.2.1).symm
    | succ t ih =>
      intro p hp g
      have h0 : 0 < p + 1 := by omega
      have hn : p + 1 < n := by omega
      have sc := Cc.step (p + 1) ⇑φ h0 hn
      have s1 := C1.step (p + 1) ⇑φ h0 hn
      rw [Nat.add_sub_cancel] at sc s1
      rw [sc, s1, step_eq hm 1]
      obtain ⟨L, -, hL⟩ := C1.clm (p + 1)
      have cF : Continuous (co 1 (p + 1) ⇑φ) := by rw [← hL]; exact (L φ).continuous
      have iF := (co2 k n 1 φ hφ (p + 1)).1
      rw [← lin' ha _ (H_cont hψ 1 (p + 1) cF _ _) (H_per hψ hm 1 (p + 1) iF _ _) _ (dg fun i : Fin (p + 1) => c ^ (p + 1 - i.val))]
      unfold step
      congr 1
      funext x
      have mv : ((dg fun i : Fin (p + 1) => c ^ (p + 1 - i.val)).val.map (algebraMap k (Ad k))) *ᵥ x = fun i => algebraMap k (Ad k) ((c ^ (p + 1 - i.val) : kˣ) : k) * x i := by
        show ((Matrix.diagonal fun i : Fin (p + 1) => ((c ^ (p + 1 - i.val) : kˣ) : k)).map (algebraMap k (Ad k))) *ᵥ x = _
        rw [Matrix.diagonal_map (map_zero _)]
        funext i
        rw [Matrix.mulVec_diagonal]
      unfold H
      rw [mv, ← last_eq_lastRow_one_dotProduct hm, ih (p + 1) (by omega), ← mul_assoc, conj_col c hn, mul_assoc, map_one, one_mul]
      congr 3
      unfold lastEntry
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · beta_reduce
        rw [(by omega : p + 1 - a.val = 1), pow_one]
      · simp
  exact fun p g => key _ p rfl g

end GeneralLinearForms.Proofs₂.FourierCoefficientConjugation
