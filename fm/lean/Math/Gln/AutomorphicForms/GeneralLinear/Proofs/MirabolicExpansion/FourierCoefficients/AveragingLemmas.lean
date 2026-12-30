import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.UnipotentMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.ReductionUnipotentMatrices (mirabolicChain_of_unipotent sup_one)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem col_cont (p : ℕ) : Continuous fun x : Fin p → Ad k => (col p x : G k n) := by
  have hb : Continuous fun x : Fin p → Ad k => (blk (n := n) (i := p) fun q => if q.1.2.val = p then x ⟨q.1.1, q.2.1⟩ else 0 :
      Matrix (Fin n) (Fin n) (Ad k)) := by
    refine continuous_matrix fun a b => ?_
    simp only [blk, of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
    · exact continuous_const
  rw [Units.continuous_iff]
  exact ⟨continuous_const.add hb, continuous_const.sub hb⟩

structure AdditiveCharacterProperties₂ (k : Type) [Field k] [NumberField k] : Prop where
  add : ∀ x y : Ad k, psi (x + y) = psi x * psi y
  nrm : ∀ x : Ad k, ‖psi x‖ = 1
  cont : Continuous (psi (k := k))
  rat : ∀ ξ : k, psi (algebraMap k (Ad k) ξ) = 1

theorem ps_of (h : St_psi) (k : Type) [Field k] [NumberField k] : AdditiveCharacterProperties₂ k :=
  ⟨(h k).1, (h k).2.1, (h k).2.2.1, (h k).2.2.2.1⟩

theorem AdditiveCharacterProperties₂.zero (h : AdditiveCharacterProperties₂ k) : psi (0 : Ad k) = 1 := by simpa using h.rat 0

theorem AdditiveCharacterProperties₂.conj (h : AdditiveCharacterProperties₂ k) (x : Ad k) : psi x * conj (psi x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.nrm]; simp

theorem AdditiveCharacterProperties₂.psi_algebraMap_mul_algebraMap (h : AdditiveCharacterProperties₂ k) (c r : k) : psi (algebraMap k (Ad k) c * algebraMap k (Ad k) r) = 1 := by
  rw [← map_mul]; exact h.rat _

theorem rational_dotProduct_rational {p : ℕ} (ξ η : Fin p → k) : ra ξ ⬝ᵥ ra η = algebraMap k (Ad k) (ξ ⬝ᵥ η) := by
  simp [ra, dotProduct, map_sum, map_mul]

def H (c : k) (p : ℕ) (F : G k n → ℂ) (ξ : Fin p → k) (g : G k n) (x : Fin p → Ad k) : ℂ :=
  F (col p x * g) * conj (psi (algebraMap k _ c * (ra ξ ⬝ᵥ x)))

theorem H_cont (hψ : AdditiveCharacterProperties₂ k) (c : k) (p : ℕ) {F : G k n → ℂ} (hF : Continuous F) (ξ : Fin p → k) (g : G k n) :
    Continuous (H c p F ξ g) := by
  unfold H
  refine (hF.comp ((col_cont p).mul continuous_const)).mul ?_
  exact Complex.continuous_conj.comp (hψ.cont.comp (continuous_const.mul (continuous_const.dotProduct continuous_id)))

theorem rat_col (hm : St_mat) (p : ℕ) (η : Fin p → k) : (col p (ra η) : G k n) = rat (col p η) :=
  (((hm k n).map (Ad k) (algebraMap k (Ad k))).1 p η).symm

theorem H_per (hψ : AdditiveCharacterProperties₂ k) (hm : St_mat) (c : k) (p : ℕ) {F : G k n → ℂ} (hF : IsInvariantRationalUnipotentFromRow p F) (ξ : Fin p → k) (g : G k n) :
    Per (H c p F ξ g) := by
  intro η x
  unfold H
  rw [((hm (Ad k) n).col p (ra η) x).2.1, rat_col hm, mul_assoc, hF _ _ (mirabolicChain_of_unipotent p ((hm k n).col p η η).1.1),
    dotProduct_add, mul_add, hψ.add, rational_dotProduct_rational, hψ.psi_algebraMap_mul_algebraMap, one_mul]

theorem lastRow_rational (hm : St_mat) {p : ℕ} (a : GL (Fin p) k) : lastRow₄ (rat a : G k p) = ra (lastRow₄ a) :=
  ((((hm k p).map (Ad k) (algebraMap k (Ad k))).2.2.2 a).1)

theorem last_eq_lastRow_one_dotProduct (hm : St_mat) {p : ℕ} (x : Fin p → Ad k) : lastEntry x = ra (lastRow₄ (1 : GL (Fin p) k)) ⬝ᵥ x := by
  have := ((hm (Ad k) p).cj p le_rfl 1 x).2
  rw [Units.val_one, one_mulVec] at this
  rw [this, ← lastRow_rational hm, map_one]

theorem sup_pred {R : Type} [CommRing R] {p : ℕ} {y : GL (Fin n) R} (hy : IsUnipotentTrivialColumns₂ (p + 1) y) (hp : 0 < p) : sup (p - 1) y = sup p y := by
  unfold sup
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : p ≤ a.val
  · have : p - 1 ≤ a.val := by omega
    simp [h1, this]
  · by_cases h2 : p - 1 ≤ a.val ∧ a.val + 1 = b.val
    · have hne : a ≠ b := fun e => by rw [e] at h2; omega
      rw [if_pos h2, if_neg (fun h => h1 h.1), hy.2 a b (by omega) hne]
    · rw [if_neg h2, if_neg (fun h => h1 h.1)]

variable [AdeleTopologyProperties k]

theorem step_eq (hm : St_mat) (c : k) (p : ℕ) (F : G k n → ℂ) (g : G k n) : step c p F g = avg (H c p F (lastRow₄ 1) g) := by
  unfold step H
  congr 1; funext x; rw [last_eq_lastRow_one_dotProduct hm]

theorem avg_smul {ι : Type} [Fintype ι] (C : ℂ) (F : (ι → Ad k) → ℂ) : avg (fun x => C * F x) = C * avg F := by
  unfold avg; exact integral_const_mul _ _

end GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂
