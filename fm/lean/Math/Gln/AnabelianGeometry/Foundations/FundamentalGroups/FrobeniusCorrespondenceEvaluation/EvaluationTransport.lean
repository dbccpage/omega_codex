import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.ConstantsTransport

noncomputable section

namespace PadicSections
namespace G

variable {p : ℕ} [Fact p.Prime]

theorem constantsEmbedding_map_zero {K : Type} [Field K] {D : HE.Datum K} {e1 : D.Om → HE.RatFuncZModClosure p}
    (he1 : HE.IsConstantFieldEmbedding p D e1) : e1 0 = 0 := by
  have h0 : (0 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_refl 1, by rw [pow_one, zero_pow (Fact.out : p.Prime).ne_zero]⟩
  have h := (he1.2.2.2 0 h0 0 h0).1
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem coeff_map_constantsEmbedding {K : Type} [Field K] {D : HE.Datum K} {e1 : D.Om → HE.RatFuncZModClosure p}
    (he10 : e1 0 = 0) (P : Polynomial D.Om) (k : ℕ) : (HE.cMapE1 p D e1 P).coeff k = e1 (P.coeff k) := by
  classical
  unfold HE.cMapE1
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, he10]

section J

variable {K : Type} [Field K] (j : HE.RatFuncZModClosure p → HE.Cl K)
  (hjb : Set.BijOn j (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K) p))
  (hj : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ y ∈ HE.kSet (K := RatFunc (ZMod p)) p,
    j (x + y) = j x + j y ∧ j (x * y) = j x * j y)

include hjb hj in
theorem evaluation_transport_sum {D : HE.Datum K} (e1 : D.Om → HE.RatFuncZModClosure p) {i : ℕ} {u : ValuationSubring (HE.Cl K)}
    (G : HE.EvaluationClauseAt p D i u) {t : D.Om} (ht : t ∈ D.R i) {c : HE.RatFuncZModClosure p}
    (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) (hjc : j c = D.ev i u t) (P : Polynomial D.Om)
    (hP : ∀ k, P.coeff k ∈ D.R i ∧ e1 (P.coeff k) ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧
      j (e1 (P.coeff k)) = D.ev i u (P.coeff k)) (s : Finset ℕ) :
    (∑ n ∈ s, e1 (P.coeff n) * c ^ n) ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧
      (∑ n ∈ s, P.coeff n * t ^ n) ∈ D.R i ∧
      j (∑ n ∈ s, e1 (P.coeff n) * c ^ n) = D.ev i u (∑ n ∈ s, P.coeff n * t ^ n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨zero_mem_kSet, (D.R i).zero_mem, by rw [constantsTransport_map_zero j hj, HE.evaluationClauseAt_ev_zero G]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨hr, hk, hjk⟩ := hP a
    have hca : c ^ a ∈ HE.kSet (K := RatFunc (ZMod p)) p := pow_mem_kSet hc a
    have hterm : e1 (P.coeff a) * c ^ a ∈ HE.kSet (K := RatFunc (ZMod p)) p := (kSet_closed_under_ring_operations hk hca).2.1
    have hta : t ^ a ∈ D.R i := (D.R i).pow_mem ht a
    have htR : P.coeff a * t ^ a ∈ D.R i := (D.R i).mul_mem hr hta
    refine ⟨(kSet_closed_under_ring_operations hterm h1).1, (D.R i).add_mem htR h2, ?_⟩
    rw [(hj _ hterm _ h1).1, (hj _ hk _ hca).2, constantsTransport_map_pow j hjb hj hc, hjk, hjc, h3,
      (G.2.1 _ htR _ h2).1, (G.2.1 _ hr _ hta).2, HE.evaluationClauseAt_ev_pow G ht a]

include hjb hj in
theorem evaluation_transport_eval {D : HE.Datum K} (e1 : D.Om → HE.RatFuncZModClosure p) {i : ℕ} {u : ValuationSubring (HE.Cl K)}
    (G : HE.EvaluationClauseAt p D i u) {t : D.Om} (ht : t ∈ D.R i) {c : HE.RatFuncZModClosure p}
    (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) (hjc : j c = D.ev i u t) (P : Polynomial D.Om)
    (hP : ∀ k, P.coeff k ∈ D.R i ∧ e1 (P.coeff k) ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧
      j (e1 (P.coeff k)) = D.ev i u (P.coeff k)) :
    (HE.cMapE1 p D e1 P).eval c ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ P.eval t ∈ D.R i ∧
      j ((HE.cMapE1 p D e1 P).eval c) = D.ev i u (P.eval t) := by
  have hA : (HE.cMapE1 p D e1 P).eval c = ∑ n ∈ P.support, e1 (P.coeff n) * c ^ n := by
    unfold HE.cMapE1
    rw [Polynomial.eval_finset_sum]
    simp only [Polynomial.eval_monomial]
  have hB : P.eval t = ∑ n ∈ P.support, P.coeff n * t ^ n := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hA, hB]
  exact evaluation_transport_sum j hjb hj e1 G ht hc hjc P hP P.support

end J

end G
end PadicSections

end
