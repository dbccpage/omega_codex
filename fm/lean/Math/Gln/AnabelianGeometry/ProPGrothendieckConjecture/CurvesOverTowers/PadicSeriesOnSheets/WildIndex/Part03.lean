import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.ClosedSubalgebra.GaloisGraph

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPolynomial
attribute [local instance high] ratSMulPadicComplex ratModulePadicComplex
theorem wildIndexProperty_holds : WildIndexProperty := by
  intro p _ _ k x x' h
  have h1 : ∀ i, ‖x i‖ = ‖x' i‖ := fun i => by simpa using h 1 _ (isHomogeneous_X _ i)
  by_cases z : ∀ i, x i = 0
  · exact ⟨1, 1, one_ne_zero, fun i => by rw [z, padicAbsGalois_smul_def, map_zero, mul_zero, ← norm_eq_zero, ← h1, z, norm_zero]⟩
  obtain ⟨b, n⟩ := not_forall.1 z
  have n' : x' b ≠ 0 := by rwa [← norm_ne_zero_iff, ← h1, norm_ne_zero_iff]
  let S := Algebra.adjoin ℚ (Set.range fun i => (x i / x b, x' i / x' b))
  have a : ∀ y ∈ S, ∃ (m : ℕ) (P : MvPolynomial (Fin k) ℚ_[p]), P.IsHomogeneous m ∧ aeval x P = y.1 * x b ^ m ∧ aeval x' P = y.2 * x' b ^ m := fun y m => by
    induction m using Algebra.adjoin_induction with
    | mem _ m => obtain ⟨i, rfl⟩ := m; exact ⟨1, X i, isHomogeneous_X _ i, by simp [n, n']⟩
    | algebraMap q => exact ⟨0, C q, isHomogeneous_C _ _, by simp⟩
    | add _ _ _ _ s t =>
      obtain ⟨m, P, s, s1, s2⟩ := s
      obtain ⟨l, R, t, t1, t2⟩ := t
      refine ⟨m + l, P * X b ^ l + X b ^ m * R, (s.mul (isHomogeneous_X_pow b l)).add ((isHomogeneous_X_pow b m).mul t), ?_⟩
      simp only [map_add, map_mul, map_pow, aeval_X, s1, s2, t1, t2, Prod.fst_add, Prod.snd_add]
      constructor <;> ring
    | mul _ _ _ _ s t =>
      obtain ⟨m, P, s, s1, s2⟩ := s
      obtain ⟨l, R, t, t1, t2⟩ := t
      refine ⟨m + l, P * R, s.mul t, ?_⟩
      simp only [map_mul, s1, s2, t1, t2, Prod.fst_mul, Prod.snd_mul]
      constructor <;> ring
  obtain ⟨τ, t⟩ := exists_galois_smul_fst_eq_snd_of_norm_eq S.topologicalClosure (Subalgebra.isClosed_topologicalClosure _) fun y m => (isClosed_eq continuous_snd.norm continuous_fst.norm).closure_subset_iff.2 (fun y m => by
    obtain ⟨m, P, s, s1, s2⟩ := a y m
    have := h m P s
    rw [s1, s2, norm_mul, norm_mul, norm_pow, norm_pow, h1 b] at this
    exact (mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 n')) this).symm) m
  have u : galoisExtendCompletion τ (x b) ≠ 0 := (map_ne_zero _).2 n
  refine ⟨τ, x' b / galoisExtendCompletion τ (x b), div_ne_zero n' u, fun i => ?_⟩
  have := t _ (Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  rw [padicAbsGalois_smul_def, map_div₀, div_eq_div_iff u n'] at this
  rw [padicAbsGalois_smul_def, div_mul_eq_mul_div, eq_div_iff u, ← this, mul_comm]
end ProPGrothendieck.CurvesOverTowers
