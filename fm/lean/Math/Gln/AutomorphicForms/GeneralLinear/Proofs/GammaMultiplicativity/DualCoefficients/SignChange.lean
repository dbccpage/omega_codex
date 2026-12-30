import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.UnipotentCoefficientColumns
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Continuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.BlockEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DualFourierCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ GeneralLinearForms.Proofs₂.FourierCoefficientContinuity GeneralLinearForms.Proofs₂.MatrixBlockEmbedding

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def ColumnStepIntegrand (c : k) (p : ℕ) (F : G k n → ℂ) (g : G k n) (x : Fin p → Ad k) : ℂ := F (col p x * g) * conj (psi (algebraMap k _ c * lastEntry x))

theorem Hs_eq (c : k) (p : ℕ) (F : G k n → ℂ) (g : G k n) : ColumnStepIntegrand c p F g = H c p F (fun a => if a.val + 1 = p then 1 else 0) g := funext fun x => by
  unfold ColumnStepIntegrand H
  congr 4
  simp [dotProduct, ra, lastEntry, apply_ite, ite_mul]

theorem Hs_cont (hp : St_psi) (c : k) (p : ℕ) {F : G k n → ℂ} (hF : Continuous F) (g : G k n) : Continuous (ColumnStepIntegrand c p F g) :=
  Hs_eq c p F g ▸ H_cont (ps_of hp k) c p hF _ g

theorem Hs_per (hp : St_psi) (hm : St_mat) (c : k) (p : ℕ) {F : G k n → ℂ} (hF : IsInvariantRationalUnipotentFromRow 0 F) (g : G k n) : Per (ColumnStepIntegrand c p F g) :=
  Hs_eq c p F g ▸ H_per' (ps_of hp k) hm c p hF _ g

theorem lst_neg_one_pow_mul_eq_neg (p : ℕ) (x : Fin p → Ad k) : lastEntry (fun a => algebraMap k (Ad k) ((-1) ^ (a.val + p)) * x a) = -lastEntry x := by
  unfold lastEntry
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · have e : (-1 : k) ^ (a.val + p) = -1 := Odd.neg_one_pow ⟨a.val, by omega⟩
    show algebraMap k (Ad k) ((-1) ^ (a.val + p)) * x a = _
    rw [e]; simp
  · simp

def dl (R : Type) [CommRing R] (n : ℕ) : GL (Fin n) R := dg fun i => (-1) ^ i.val

theorem signDiagonal_eq_rational (hm : St_mat) : (dl (Ad k) n : G k n) = rat (dl k n) := by
  unfold dl rat
  rw [((hm k n).map (Ad k) (algebraMap k (Ad k))).2.2.1]
  congr 1
  funext i
  rw [map_pow]
  congr 1
  exact Units.ext (by simp)

theorem col_mul_signDiagonal (p : ℕ) (x : Fin p → Ad k) : (col p x * dl (Ad k) n : G k n) = dl (Ad k) n * col p fun a => algebraMap k (Ad k) ((-1) ^ (a.val + p)) * x a := by
  apply Units.ext
  ext i j
  have e1 : ((col p x * dl (Ad k) n : G k n)).val i j = (col p x : G k n).val i j * (-1) ^ j.val := by
    simp [dl, dg, Matrix.mul_diagonal]
  have e2 : ∀ y : Fin p → Ad k, ((dl (Ad k) n * col p y : G k n)).val i j = (-1) ^ i.val * (col p y : G k n).val i j := fun y => by
    simp [dl, dg, Matrix.diagonal_mul]
  rw [e1, e2, col_entry, col_entry]
  by_cases h : i.val < p ∧ j.val = p
  · have hj : ((-1 : Ad k)) ^ j.val = (-1) ^ p := by rw [h.2]
    rw [dif_pos h, dif_pos h, if_neg (fun e => by subst e; omega), hj]
    simp only [zero_add, pow_add, map_mul, map_pow, map_neg, map_one]
    have : ((-1 : Ad k) ^ i.val) * (-1) ^ i.val = 1 := by rw [← mul_pow]; simp
    linear_combination (-(x ⟨i, h.1⟩ * (-1) ^ p)) * this
  · rw [dif_neg h, dif_neg h]
    by_cases e : i = j
    · subst e; ring
    · simp [e]

variable [AdeleTopologyProperties k]

theorem dlt (hp : St_psi) (ha : St_avg) (hm : St_mat) (h1 : St_co1) (hN : UnipotentFixedCoefficientProperties) (c : k) {Φ : G k n → ℂ} (cΦ : Continuous Φ) (iΦ : IsInvariantRationalUnipotentFromRow n Φ) :
    ∀ j p, p + j = n → ∀ g, co c p Φ (dl (Ad k) n * g) = co (-c) p Φ g := by
  have i0 : IsInvariantRationalUnipotentFromRow 0 Φ := rationalInvariant_of_le (Nat.zero_le n) iΦ
  intro j
  induction j with
  | zero =>
    intro p hp' g
    rw [(h1 k n c).top p Φ (by omega), (h1 k n (-c)).top p Φ (by omega), signDiagonal_eq_rational hm]
    exact iΦ _ g ((hm k n).z0 _).2.2.2.2.1
  | succ j ih =>
    intro p hp' g
    by_cases e : n ≤ p + 1
    · rw [(h1 k n c).top p Φ e, (h1 k n (-c)).top p Φ e, signDiagonal_eq_rational hm]
      exact iΦ _ g ((hm k n).z0 _).2.2.2.2.1
    have s1 := (h1 k n c).step (p + 1) Φ (Nat.succ_pos p) (by omega)
    have s2 := (h1 k n (-c)).step (p + 1) Φ (Nat.succ_pos p) (by omega)
    rw [Nat.add_sub_cancel] at s1 s2
    rw [s1, s2]
    obtain ⟨c2, q2, -⟩ := hN k n (-c) Φ cΦ i0 (p + 1)
    have L := lin' ha (ColumnStepIntegrand (-c) (p + 1) (co (-c) (p + 1) Φ) g) (Hs_cont hp _ _ c2 g) (Hs_per hp hm _ _ q2 g) _ (dg fun a => (-1) ^ (a.val + (p + 1)))
    refine Eq.trans ?_ L
    show avg _ = avg _
    congr 1
    funext x
    have ev : ((dg fun a : Fin (p + 1) => ((-1 : kˣ)) ^ (a.val + (p + 1))).val.map (algebraMap k (Ad k))) *ᵥ x =
        fun a => algebraMap k (Ad k) ((-1) ^ (a.val + (p + 1))) * x a := by
      funext a
      simp [dg, Matrix.diagonal_map, Matrix.mulVec_diagonal]
    rw [ev]
    unfold ColumnStepIntegrand
    rw [lst_neg_one_pow_mul_eq_neg, ← mul_assoc, col_mul_signDiagonal, mul_assoc, ih (p + 1) (by omega)]
    simp

end GeneralLinearForms.Proofs₂.DualFourierCoefficients
