import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.CompletionCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_norm_coeff_le_mul_norm_sum_pow (S : gaussFieldSetting p CC) : ∃ M : ℝ, 0 < M ∧ ∀ c : Fin S.F.natDegree → CC,
    (∀ k, c k ∈ S.FF0) → ∀ k, ‖c k‖ ≤ M * ‖∑ l, c l * S.x ^ (l : ℕ)‖ := by
  let _ : NontriviallyNormedField S.FF0 :=
    { (inferInstance : NormedField S.FF0) with
      non_trivial := ⟨(p : S.FF0)⁻¹, by
        change 1 < ‖(((p : S.FF0)⁻¹ : S.FF0) : CC)‖
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        have hc : ((p : S.FF0) : CC) = p := by simp
        rw [Subfield.coe_inv, hc, norm_inv, S.norm_p, inv_inv]
        exact hp1⟩ }
  have : CompleteSpace S.FF0 := (gaussFieldSetting_isClosed_baseField S).completeSpace_coe
  let _ : NormedSpace S.FF0 CC := ⟨fun a b => le_of_eq (norm_mul (a : CC) b)⟩
  let f : (Fin S.F.natDegree → S.FF0) →ₗ[S.FF0] CC :=
    Fintype.linearCombination S.FF0 (fun l : Fin S.F.natDegree => S.x ^ (l : ℕ))
  have hf : ∀ c, f c = ∑ l, (c l : CC) * S.x ^ (l : ℕ) := fun c => by
    simp only [f, Fintype.linearCombination_apply]; rfl
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    set q : Polynomial CC := ∑ l : Fin S.F.natDegree, Polynomial.monomial (l : ℕ) (c l : CC) with hq
    have hco : ∀ n, q.coeff n = ∑ l : Fin S.F.natDegree, if (l : ℕ) = n then (c l : CC) else 0 := by
      intro n; simp only [hq, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    obtain ⟨l0, hl0⟩ := Function.ne_iff.1 hne
    have hq0 : q ≠ 0 := by
      intro h0
      have e := hco l0
      rw [h0, Polynomial.coeff_zero, Finset.sum_eq_single l0 (fun l _ hl => if_neg fun h =>
        hl (Fin.ext h)) (by simp), if_pos rfl] at e
      exact hl0 (Subtype.ext e.symm)
    have h1 := S.F_min q hq0 (fun n => by
      rw [hco]
      exact S.FF0.sum_mem fun l _ => by split_ifs; exacts [(c l).2, S.FF0.zero_mem]) (by
      rw [hf] at hc
      simpa only [hq, Polynomial.eval_finset_sum, Polynomial.eval_monomial] using hc)
    have h2 : q.natDegree < S.F.natDegree := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hq0, Polynomial.degree_lt_iff_coeff_zero]
      intro n hn
      rw [hco]
      exact Finset.sum_eq_zero fun l _ => if_neg (by have := l.2; omega)
    omega
  obtain ⟨K, hK, ha⟩ := LinearMap.exists_antilipschitzWith (𝕜 := S.FF0) f hker
  refine ⟨K, hK, fun c hc k => ?_⟩
  have h3 := ZeroHomClass.bound_of_antilipschitz f ha (fun l => ⟨c l, hc l⟩)
  rw [hf] at h3
  exact (norm_le_pi_norm (fun l => (⟨c l, hc l⟩ : S.FF0)) k).trans h3

theorem exists_eq_sum_mul_pow_of_mem_FF (S : gaussFieldSetting p CC) (f : CC) (hf : f ∈ S.FF) :
    ∃ c : Fin S.F.natDegree → CC, (∀ k, c k ∈ S.FF0) ∧ f = ∑ l, c l * S.x ^ (l : ℕ) := by
  have hf' : f ∈ (IntermediateField.adjoin S.FF0 {S.x} : Set CC) := by
    rw [← coe_FF_eq_adjoin_x]; exact hf
  have hi := gaussFieldSetting_isIntegral_generator S
  have hl : S.F ∈ Polynomial.lifts (algebraMap S.FF0 CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨S.F.coeff n, (S.F_coeff n).1⟩, rfl⟩
  obtain ⟨q, hq, hqd, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl S.F_monic
  have hf2 : f ∈ Algebra.adjoin S.FF0 {S.x} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]; exact hf'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf2
  obtain ⟨P, hP⟩ := hf2
  have hqx : Polynomial.aeval S.x q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, S.F_root]
  have hq1 : q ≠ 1 := by rintro rfl; simp at hqx
  have hd : (P %ₘ q).natDegree < S.F.natDegree := by
    rw [← hqd]; exact Polynomial.natDegree_modByMonic_lt P hqm hq1
  refine ⟨fun l => ((P %ₘ q).coeff l : S.FF0), fun l => Subtype.coe_prop _, ?_⟩
  have e : f = Polynomial.aeval S.x (P %ₘ q) := by
    rw [Polynomial.aeval_modByMonic_eq_self_of_root hqx]; exact hP.symm
  rw [e, Polynomial.aeval_eq_sum_range' hd, Finset.sum_range]
  rfl

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
