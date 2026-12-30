import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.Cutoff.LocalOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalCutoffOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization

variable {k : Type} [Field k] [NumberField k]

def ClosedBallSubgroup₄ (v : Pl k) (R : ℝ) (hR : 0 ≤ R) : AddSubgroup (v.adicCompletion k) where
  carrier := {x | ‖x‖ ≤ R}
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simpa using hR
  neg_mem' := fun {a} ha => by simpa using ha

theorem repsAdd (v : Pl k) [ProperSpace (v.adicCompletion k)] (R r : ℝ) (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ (J : Type) (_ : Fintype J) (x : J → v.adicCompletion k), Nonempty J ∧ (∀ j, ‖x j‖ ≤ R) ∧
      ∀ a, ‖a‖ ≤ R → ∃ σ : Equiv.Perm J, ∀ j, ‖x (σ j) - (a + x j)‖ ≤ r := by
  set L := ClosedBallSubgroup₄ v R hR
  set L' := (ClosedBallSubgroup₄ v r hr.le).addSubgroupOf L
  haveI : CompactSpace L := isCompact_iff_compactSpace.1 (by
    have : (L : Set (v.adicCompletion k)) = Metric.closedBall 0 R := by ext x; simp [L, ClosedBallSubgroup₄]
    rw [this]; exact isCompact_closedBall 0 R)
  have hopen : IsOpen (L' : Set L) := by
    have : ((ClosedBallSubgroup₄ v r hr.le : AddSubgroup (v.adicCompletion k)) : Set (v.adicCompletion k)) = Metric.closedBall 0 r := by ext x; simp [ClosedBallSubgroup₄]
    have h2 : IsOpen ((ClosedBallSubgroup₄ v r hr.le : AddSubgroup (v.adicCompletion k)) : Set (v.adicCompletion k)) := by
      rw [this]; exact IsUltrametricDist.isOpen_closedBall 0 hr.ne'
    exact h2.preimage continuous_subtype_val
  haveI : Finite (L ⧸ L') := AddSubgroup.quotient_finite_of_isOpen L' hopen
  refine ⟨L ⧸ L', Fintype.ofFinite _, fun j => (Quotient.out j : L).val, ⟨QuotientAddGroup.mk 0⟩, fun j => (Quotient.out j : L).2, fun a ha => ?_⟩
  refine ⟨AddAction.toPerm (⟨a, ha⟩ : L), fun j => ?_⟩
  set b : L := ⟨a, ha⟩ + Quotient.out j with hb
  have e : (AddAction.toPerm (⟨a, ha⟩ : L)) j = QuotientAddGroup.mk b := by
    show (⟨a, ha⟩ : L) +ᵥ j = _
    conv_lhs => rw [← QuotientAddGroup.out_eq' j]
    rfl
  rw [e]
  obtain ⟨h, hh⟩ := QuotientAddGroup.mk_out_eq_mul L' b
  have : (Quotient.out (QuotientAddGroup.mk b : L ⧸ L') : L) = b + h := hh
  beta_reduce
  rw [this]
  have e2 : ((b + (h : L) : L) : v.adicCompletion k) - (a + (Quotient.out j : L).val) = ((h : L) : v.adicCompletion k) := by
    rw [hb]; push_cast; ring
  rw [e2]
  exact AddSubgroup.mem_addSubgroupOf.1 h.2

theorem orthogonality_sum_character_eq_zero {v : Pl k} {J : Type} [Fintype J] (x : J → v.adicCompletion k) (r : ℝ) (χ : v.adicCompletion k → ℂ) (hadd : ∀ a b, χ (a + b) = χ a * χ b)
    (htr : ∀ a, ‖a‖ ≤ r → χ a = 1) (a : v.adicCompletion k) (σ : Equiv.Perm J) (hσ : ∀ j, ‖x (σ j) - (a + x j)‖ ≤ r) (ha : χ a ≠ 1) : ∑ j, χ (x j) = 0 := by
  have e1 : ∑ j, χ (x j) = χ a * ∑ j, χ (x j) := by
    conv_lhs => rw [← Equiv.sum_comp σ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : x (σ j) = (x (σ j) - (a + x j)) + (a + x j) := by ring
    rw [this, hadd, htr _ (hσ j), one_mul, hadd]
  have e2 : (1 - χ a) * ∑ j, χ (x j) = 0 := by rw [sub_mul, one_mul, ← e1, sub_self]
  rcases mul_eq_zero.1 e2 with h | h
  · exact absurd (sub_eq_zero.1 h).symm ha
  · exact h

end GeneralLinearForms.Proofs₂.LocalCutoffOperators
