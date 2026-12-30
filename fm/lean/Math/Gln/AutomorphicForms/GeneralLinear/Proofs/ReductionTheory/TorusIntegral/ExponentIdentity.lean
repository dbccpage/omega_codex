import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.BoxBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.TorusIntegralRootProduct (T P rt' P_step prod_rootCoordinate_eq P_top T_P T_mul)

theorem up_swap (p n : ℕ) (l u c : ℕ → ℝ) (h : ∀ i, p ≤ i → i < n → l i = ∑ j ∈ Ico i n, u j) :
    ∑ i ∈ Ico p n, c i * l i = ∑ j ∈ Ico p n, (∑ i ∈ Ico p (j + 1), c i) * u j := by
  rw [sum_congr rfl fun i hi => by rw [h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]]
  simp_rw [mul_sum, sum_mul]
  refine sum_comm' fun i j => ?_
  simp only [mem_Ico]; omega

def WeightedCoordinateSum (p n : ℕ) (u : ℕ → ℝ) : ℝ :=
  p * ∑ j ∈ Ico 1 p, u j / j + ∑ j ∈ Ico p n, (∑ i ∈ Ico p (j + 1), (1 : ℝ)) * u j
def Kf (p n : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Ico 1 p, ((j : ℝ) + 1) * u j + ∑ j ∈ Ico p n, (∑ i ∈ Ico p (j + 1), (2 * (i : ℝ) + 1 - p)) * u j

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fin_range (f : ℕ → ℝ) : ∑ i : Fin n, f i.val = ∑ i ∈ range n, f i := Fin.sum_univ_eq_sum_range f n

theorem torusLogNorm_eq_sum_Ico (hl : IdeleLogNormProperties k) (p : ℕ) (t : Fin n → (Ad k)ˣ) (i : ℕ) (hi : p ≤ i) (hn : i < n) :
    torusLogNorm t i = ∑ j ∈ Ico i n, torusLogNorm (fw k p t) j := by
  have e1 : torusLogNorm t i = ln (P (rt' t) i) := by
    rw [prod_rootCoordinate_eq t (n - i) i (by omega)]; rfl
  rw [e1]; unfold P
  rw [GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.logNorm_prod hl]
  have e2 : ∑ j : Fin n with i ≤ j.val, ln (rt' t j) = ∑ j : Fin n with i ≤ j.val, torusLogNorm (fw k p t) j.val := by
    refine sum_congr rfl fun j hj => ?_
    simp at hj
    rw [torusLogNorm_fin hl]; simp [fw, show ¬ j.val < p by omega]
  rw [e2, fin_sum (torusLogNorm (fw k p t)) (i ≤ ·)]
  congr 1; ext j; simp; omega

theorem sum_log_norm_eq_weighted_coordinate_sum (hl : IdeleLogNormProperties k) {p : ℕ} (hp : 0 < p) (hpn : p ≤ n) (t : Fin n → (Ad k)ˣ) :
    ∑ i : Fin n, ln (t i) = p * torusLogNorm (fw k p t) 0 + WeightedCoordinateSum p n (torusLogNorm (fw k p t)) := by
  have e0 : ∑ i : Fin n, ln (t i) = ∑ i ∈ range n, torusLogNorm t i := by
    rw [← fin_range]; exact sum_congr rfl fun i _ => (torusLogNorm_fin hl t i).symm
  rw [e0, ← sum_range_add_sum_Ico _ hpn]
  have e1 : ∑ i ∈ range p, torusLogNorm t i = p * mm (torusLogNorm (fw k p t)) (p - 1) := by
    rw [mm_congr_of_eq_on_le (v := lam (torusLogNorm t)) (fun i hi => torusLogNorm_forward hl p t i (by omega) (by omega)), mm_lam_eq_Sq_div]
    have : ((p - 1 : ℕ) : ℝ) + 1 = p := by rw [Nat.cast_sub hp]; push_cast; ring
    rw [this, PartialSumSucc, Nat.sub_add_cancel hp]; field_simp
  have e2 := up_swap p n (torusLogNorm t) (torusLogNorm (fw k p t)) (fun _ => 1) (fun i hi hn => torusLogNorm_eq_sum_Ico hl p t i hi hn)
  simp only [one_mul] at e2
  rw [e1, e2, WeightedCoordinateSum, mm, Nat.sub_add_cancel hp]; ring

theorem modulus_exponent_sum_eq (hl : IdeleLogNormProperties k) {p : ℕ} (hp : 0 < p) (hpn : p ≤ n) (t : Fin n → (Ad k)ˣ) :
    -∑ i : Fin n, ((n : ℝ) - 1 - 2 * i.val) * ln (t i) =
      -((n : ℝ) - p) * ∑ i : Fin n, ln (t i) + Kf p n (torusLogNorm (fw k p t)) := by
  have e0 : ∀ g : ℕ → ℝ, ∑ i : Fin n, g i.val * ln (t i) = ∑ i ∈ range n, g i * torusLogNorm t i := by
    intro g; rw [← fin_range (fun i => g i * torusLogNorm t i)]; exact sum_congr rfl fun i _ => by rw [torusLogNorm_fin hl]
  have e0' : ∑ i : Fin n, ln (t i) = ∑ i ∈ range n, torusLogNorm t i := by
    rw [← fin_range]; exact sum_congr rfl fun i _ => (torusLogNorm_fin hl t i).symm
  rw [e0 (fun i => (n : ℝ) - 1 - 2 * i), e0']
  have split : ∑ i ∈ range n, (2 * (i : ℝ) + 1 - p) * torusLogNorm t i = Kf p n (torusLogNorm (fw k p t)) := by
    rw [← sum_range_add_sum_Ico _ hpn, low_exp,
      up_swap p n (torusLogNorm t) (torusLogNorm (fw k p t)) _ (fun i hi hn => torusLogNorm_eq_sum_Ico hl p t i hi hn), Kf]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    simp at hj
    rw [torusLogNorm_forward hl p t j (by omega) (by omega)]
  rw [← split, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => by ring

end GeneralLinearForms.Proofs₂.ReductionTorusIntegral
