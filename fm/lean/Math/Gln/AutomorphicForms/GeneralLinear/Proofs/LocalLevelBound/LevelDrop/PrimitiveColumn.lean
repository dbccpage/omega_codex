import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.Biinvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.MaximalCompact
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.WeakApproximation
import Gln.AutomorphicForms.GeneralLinear.Proofs.IntegralMatrices.MaximalCompactMembership

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelDrop
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)
open GeneralLinearForms.Proofs₂.FourierFinitePlace (pr norm_matrixPairing_le RightMulMatrix₂)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

def eK (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) : Mx (m + 1) (v.adicCompletion k) → ℂ :=
  ex0 fun y => if y ∈ KO v (m + 1) then f y else 0

theorem extendFromIntegralGL_apply_of_mem (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) {y : GL (Fin (m + 1)) (v.adicCompletion k)} (hy : y ∈ KO v (m + 1))
    {x : Mx (m + 1) (v.adicCompletion k)} (hx : of x = y.val) : eK f x = f y := by
  have h : IsUnit (of x) := hx ▸ y.isUnit
  have e : h.unit = y := Units.ext (by rw [IsUnit.unit_spec, hx])
  unfold eK ex0
  rw [dif_pos h, e]
  exact if_pos hy

theorem extendFromIntegralGL_eq_zero (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) {x : Mx (m + 1) (v.adicCompletion k)}
    (h : ∀ y ∈ KO v (m + 1), of x ≠ y.val) : eK f x = 0 := by
  unfold eK ex0
  by_cases hu : IsUnit (of x)
  · rw [dif_pos hu]
    exact if_neg fun hm => h _ hm hu.unit_spec.symm
  · rw [dif_neg hu]

theorem norm_entries_le_one_of_mem_integralGL₂ (Bs : AdeleComponentProperties k) {y : GL (Fin (m + 1)) (v.adicCompletion k)} (hy : y ∈ KO v (m + 1)) (a b) :
    ‖y.val a b‖ ≤ 1 ∧ ‖y.inv a b‖ ≤ 1 := by
  have h := GeneralLinearForms.Proofs₂.IntegralGroupCriterion.mem_maximalCompact_iff_valued_le_one.1 hy a b
  have e1 := ((Bs.nrm v (y.val a b)).2.2 1).1
  have e2 := ((Bs.nrm v (y.inv a b)).2.2 1).1
  rw [norm_one, map_one] at e1 e2
  exact ⟨e1.2 h.1, e2.2 h.2⟩

theorem ul (Bs : AdeleComponentProperties k) : IsUltrametricDist (v.adicCompletion k) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((Bs.nrm v x).2.2 y).2

theorem mul_le (Bs : AdeleComponentProperties k) (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) (a b) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : ∀ i, ‖A a i‖ ≤ c) (hB : ∀ i, ‖B i b‖ ≤ d) : ‖(A * B) a b‖ ≤ c * d := by
  have := ul (v := v) Bs
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hd) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i) (hB i) (norm_nonneg _) hc

def LastRowAsColumn (x : Mx (m + 1) (v.adicCompletion k)) : Mx (m + 1) (v.adicCompletion k) := fun a b => if b = Fin.last m then x (Fin.last m) a else 0

theorem pr_RR_eq_mul_last_last (Ξ x : Mx (m + 1) (v.adicCompletion k)) : pr Ξ (LastRowAsColumn x) = (of x * of Ξ) (Fin.last m) (Fin.last m) := by
  simp [pr, LastRowAsColumn, Matrix.mul_apply, mul_comm]

theorem RR_sub_eq_sub (x y : Mx (m + 1) (v.adicCompletion k)) : LastRowAsColumn (x - y) = LastRowAsColumn x - LastRowAsColumn y := by
  funext a b
  by_cases h : b = Fin.last m <;> simp [LastRowAsColumn, h]

theorem norm_RR_le_iff (x : Mx (m + 1) (v.adicCompletion k)) {c : ℝ} (hc : 0 ≤ c) : ‖LastRowAsColumn x‖ ≤ c ↔ ∀ b, ‖x (Fin.last m) b‖ ≤ c := by
  rw [nle _ hc]
  constructor
  · intro h b
    simpa [LastRowAsColumn] using h b (Fin.last m)
  · intro h a b
    by_cases hb : b = Fin.last m
    · simpa [LastRowAsColumn, hb] using h a
    · simpa [LastRowAsColumn, hb] using hc

theorem norm_RR_le_norm (x : Mx (m + 1) (v.adicCompletion k)) : ‖LastRowAsColumn x‖ ≤ ‖x‖ :=
  (norm_RR_le_iff x (norm_nonneg _)).2 fun b => (nle x (norm_nonneg _)).1 le_rfl _ b

theorem prim (Bs : AdeleComponentProperties k) (ξ : Fin (m + 1) → v.adicCompletion k) (h1 : ∀ a, ‖ξ a‖ ≤ 1) (i : Fin (m + 1)) (hi : ‖ξ i‖ = 1) :
    ∃ κ ∈ KO v (m + 1), ∀ a, κ.val a (Fin.last m) = ξ a := by
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k) :=
    ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)).updateCol i ξ).submatrix id (Equiv.swap i (Fin.last m)) with hA
  have hdet : A.det = (Equiv.Perm.sign (Equiv.swap i (Fin.last m)) : ℤ) * ξ i := by
    rw [hA, Matrix.det_permute', ← Matrix.cramer_apply, Matrix.cramer_one]
    simp
  have hn : ‖A.det‖ = 1 := by
    rw [hdet, norm_mul, hi, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i (Fin.last m))) with h | h <;> simp [h]
  have h0 : A.det ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  have tov : ∀ x : v.adicCompletion k, ‖x‖ ≤ 1 → Valued.v x ≤ 1 := fun x hx => by
    have e1 := ((Bs.nrm v x).2.2 1).1
    rw [norm_one, map_one] at e1
    exact e1.1 hx
  have hent : ∀ a b, ‖A a b‖ ≤ 1 := by
    intro a b
    simp only [hA, Matrix.submatrix_apply, id, Matrix.updateCol_apply]
    split_ifs
    · exact h1 a
    · by_cases e : a = Equiv.swap i (Fin.last m) b <;> simp [Matrix.one_apply, e]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A h0, GeneralLinearForms.Proofs₂.MaximalCompactMembership₂.mem_maximalCompact_of_valued_entry_le_one v (fun a b => tov _ (hent a b)) ?_, fun a => ?_⟩
  · show Valued.v A.det = 1
    have e2 := ((Bs.nrm v A.det).2.1 0)
    simp only [neg_zero, WithZero.exp_zero, zpow_zero] at e2
    exact e2.2 hn
  · show A a (Fin.last m) = ξ a
    simp [hA, Matrix.updateCol_apply]

end GeneralLinearForms.Proofs₂.LocalLevelDrop
