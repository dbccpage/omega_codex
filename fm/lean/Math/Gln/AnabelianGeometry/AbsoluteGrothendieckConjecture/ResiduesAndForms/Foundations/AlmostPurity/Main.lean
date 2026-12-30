import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.PerfectField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.TeichmullerTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.ValuationBound

open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem almostPure_perfect_thm (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [PerfectRing L p] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L]
    [FaithfulSMul G L] (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (c : ℝ≥0) (hc : c < 1) :
    ∃ x : L, v x ≤ 1 ∧ c < v (trG G x) :=
  exists_integral_lt_valuation_trace_of_perfect p G v hv c hc

theorem teich_trace_thm (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [PerfectRing L p] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L]
    (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (x : L) (hx : v x ≤ 1) :
    ∃ z : WittVector p L, (∀ k, v (z.coeff k) ≤ 1) ∧
      ∑ g : G, wAct p g (WittVector.teichmuller p x) =
        WittVector.teichmuller p (trG G x) + (p : WittVector p L) * z :=
  exists_trace_teichmuller_eq_teichmuller_trace_add p G v hv x hx

theorem t1_witt_thm (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [PerfectRing L p] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L]
    [FaithfulSMul G L] (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (c : ℝ≥0) (hc : c < 1) :
    ∃ x : L, v x ≤ 1 ∧ ∃ y : L, y = trG G x ∧ (∀ g : G, g • y = y) ∧ c < v y ∧ v y ≤ 1 ∧
      ∃ z : WittVector p L, (∀ k, v (z.coeff k) ≤ 1) ∧
        ∑ g : G, wAct p g (WittVector.teichmuller p x) =
          WittVector.teichmuller p y + (p : WittVector p L) * z := by
  obtain ⟨x, hx, hcx⟩ := exists_integral_lt_valuation_trace_of_perfect p G v hv c hc
  obtain ⟨z, hz, hsum⟩ := exists_trace_teichmuller_eq_teichmuller_trace_add p G v hv x hx
  refine ⟨x, hx, trG G x, rfl, ?_, hcx, ?_, z, hz, hsum⟩
  · intro g
    simp only [trG, Finset.smul_sum, smul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  · have hmem : trG G x ∈ v.integer := v.integer.sum_mem (fun g _ =>
      (Valuation.mem_integer_iff v _).2 (by rw [hv]; exact hx))
    exact (Valuation.mem_integer_iff v _).1 hmem

theorem wAbs_le_thm {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (x : WittVector p L) (δ : ℝ) (h : wAbs v 0 x ≤ ENNReal.ofReal ((p : ℝ) ^ (-δ))) (n : ℕ) :
    wAbs v n x ≤ ENNReal.ofReal ((p : ℝ) ^ (-δ / (p : ℝ) ^ n)) :=
  wAbs_le_of_wAbs_zero_le v x δ h n

open scoped Classical in
theorem almostPure_hyp_witness_thm :
    Nontrivial (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) ∧
      FaithfulSMul (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) (GaloisField 2 2) ∧
      ∀ (g : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) (x : GaloisField 2 2),
        (1 : Valuation (GaloisField 2 2) ℝ≥0) (g • x) = (1 : Valuation (GaloisField 2 2) ℝ≥0) x :=
  almostPurity_hypotheses_galoisField_four

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
