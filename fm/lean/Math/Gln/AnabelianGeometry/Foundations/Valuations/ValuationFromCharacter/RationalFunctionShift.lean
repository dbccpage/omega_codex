import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.Evaluation
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.GenericShift

namespace PadicSections.G.FreeP3Datum

open Polynomial PadicSections.G.P3L

variable (D : FreeP3Datum)

theorem ne_C_of_targetEval_notMem {u : D.Om} (hu : u ∈ D.GG) (h : RatFunc D.k0) (hA : D.eA hu h ∉ D.k) :
    ∀ c : D.k0, h ≠ RatFunc.C c := by
  rintro c rfl
  simp only [targetEval_C] at hA
  exact hA (SetLike.coe_mem _)

theorem eval_mem_generic_of_targetEval_notMem (H : D.Hyp) {u : D.Om} (hu : u ∈ D.GG) (h : RatFunc D.k0) (hA : D.eA hu h ∉ D.k) :
    D.eO hu h ∈ D.GG ∧ D.g (D.eO hu h) = D.eA hu h :=
  H.ratFunc_apply_mem_and_compatible u hu h (D.ne_C_of_targetEval_notMem hu h hA)

theorem p3_neg (H : D.Hyp) {u : D.Om} (hu : u ∈ D.GG) : -u ∈ D.GG ∧ D.g (-u) = -D.g u := by
  have hA : D.eA hu (-RatFunc.X) ∉ D.k := by
    rw [map_neg, targetEval_X]; exact fun h => D.g_off u hu (by simpa using neg_mem h)
  have := D.eval_mem_generic_of_targetEval_notMem H hu _ hA
  simp only [map_neg, eO_ratFunc_X, targetEval_X] at this
  exact this

theorem p3_inv (H : D.Hyp) {u : D.Om} (hu : u ∈ D.GG) : u⁻¹ ∈ D.GG ∧ D.g u⁻¹ = (D.g u)⁻¹ := by
  have hA : D.eA hu (RatFunc.X⁻¹) ∉ D.k := by
    rw [map_inv₀, targetEval_X]; exact fun h => D.g_off u hu (by simpa using inv_mem h)
  have := D.eval_mem_generic_of_targetEval_notMem H hu _ hA
  simp only [map_inv₀, eO_ratFunc_X, targetEval_X] at this
  exact this

theorem p3_smul (H : D.Hyp) {u : D.Om} (hu : u ∈ D.GG) (c : D.k0) (hc : c ≠ 0) :
    (c : D.Om) * u ∈ D.GG ∧ D.g ((c : D.Om) * u) = (D.io c : D.A) * D.g u := by
  have hc' : ((D.io c : D.k) : D.A) ≠ 0 := by
    have : D.io c ≠ 0 := by simpa using hc
    exact_mod_cast this
  have hA : D.eA hu (RatFunc.C c * RatFunc.X) ∉ D.k := by
    rw [map_mul, targetEval_X, targetEval_C]
    intro h
    apply D.g_off u hu
    have := mul_mem (inv_mem (SetLike.coe_mem (D.io c))) h
    rwa [← mul_assoc, inv_mul_cancel₀ hc', one_mul] at this
  have := D.eval_mem_generic_of_targetEval_notMem H hu _ hA
  simp only [map_mul, eO_ratFunc_X, targetEval_X, eO_ratFunc_C, targetEval_C] at this
  exact this

theorem p3_ne0 {u : D.Om} (hu : u ∈ D.GG) : u ≠ 0 := by
  rintro rfl; exact D.off_set_aux 0 hu (zero_mem _)

theorem p3_sh (H : D.Hyp) {x y : D.Om} (hx : x ∈ D.GG) (hy : y ∈ D.GG)
    (hi : LinearIndependentTriple D.k 1 (D.g x) (D.g y)) :
    x - y ∈ D.GG ∧ D.g (x - y) = D.g x - D.g y ∧ x / y ∈ D.GG ∧ D.g (x / y) = D.g x / D.g y :=
  H.indep x hx y hy (linearIndependent_triple_of_ind3 D.k hi)

theorem aeval_ne_zero_of_notMem_constants {y : D.A} (hy : y ∉ D.k) : ∀ p : D.k[X], p ≠ 0 → aeval y p ≠ 0 := by
  intro p hp h0
  exact hy (D.k_closed y (IsAlgebraic.isIntegral ⟨p, hp, h0⟩))

theorem p3_gen {t : D.Om} (ht : t ∈ D.GG) (L : List (D.A × D.A × D.k))
    (hL : ∀ x ∈ L, x.1 ∉ D.k ∧ x.2.2 ≠ 0) :
    ∃ d : RatFunc D.k0, ∀ x ∈ L, LinearIndependentTriple D.k 1 x.1 (x.2.1 + x.2.2 * D.eA ht d) := by
  have := D.k0_infinite
  obtain ⟨lam, n, hh⟩ := gen D.k (D.g t) (D.aeval_ne_zero_of_notMem_constants (D.g_off t ht)) D.io L (fun x hx => (hL x hx).2)
  refine ⟨RatFunc.C lam * RatFunc.X ^ (n + 1), fun x hx => linearIndependentTriple_of_notMem D.k (hL x hx).1 ?_⟩
  have : D.eA ht (RatFunc.C lam * RatFunc.X ^ (n + 1)) = (D.io lam : D.A) * (D.g t) ^ (n + 1) := by
    simp
  rw [this, ← mul_assoc]
  exact hh x hx

theorem sub_eval_mem_generic (H : D.Hyp) {t : D.Om} (ht : t ∈ D.GG) {x : D.Om} (hx : x ∈ D.GG) (c : RatFunc D.k0)
    (hi : LinearIndependentTriple D.k 1 (D.g x) (D.eA ht c)) :
    x - D.eO ht c ∈ D.GG ∧ D.g (x - D.eO ht c) = D.g x - D.eA ht c := by
  obtain ⟨h1, h2⟩ := D.eval_mem_generic_of_targetEval_notMem H ht c (notMem_right_of_linearIndependentTriple D.k hi)
  rw [← h2] at hi
  obtain ⟨a, b, -, -⟩ := D.p3_sh H hx h1 hi
  exact ⟨a, by rw [b, h2]⟩

end PadicSections.G.FreeP3Datum
