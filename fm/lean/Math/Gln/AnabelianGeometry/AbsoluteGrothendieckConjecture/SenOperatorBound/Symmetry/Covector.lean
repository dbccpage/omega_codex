import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.CubicFunction

namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def magnusCubicCovector {R : ℕ} (φ φ' ψ : Fin R → ℂ_[p]) (w : W0 R 4) : ℂ_[p] :=
  ∑ a, ∑ c, ∑ d, ((if [a, c, d] = w.1 then φ a * φ' c * ψ d else 0) +
    (if [c, a, d] = w.1 then φ a * φ' c * ψ d else 0) +
    if a = c ∧ [a, d] = w.1 then φ a * φ' c * ψ d else 0)

theorem sum_ite_triple_eq {R : ℕ} (G : Fin R → Fin R → Fin R → ℂ_[p]) (a b c : Fin R) :
    ∑ a', ∑ b', ∑ c', (if [a', b', c'] = [a, b, c] then G a' b' c' else 0) = G a b c := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc; simp [hc]
      · simp
    · intro b' _ hb; simp [hb]
    · simp
  · intro a' _ ha; simp [ha]
  · simp

theorem t_s3 {R : ℕ} (φ φ' ψ : Fin R → ℂ_[p]) (a b c : Fin R) :
    magnusCubicCovector p φ φ' ψ (s3 a b c) = (φ a * φ' b + φ' a * φ b) * ψ c := by
  simp only [magnusCubicCovector, Finset.sum_add_distrib]
  have h3 : ∀ a' c' d' : Fin R, ¬ (a' = c' ∧ [a', d'] = (s3 a b c : W0 R 4).1) := by
    intro a' c' d' h; simp at h
  simp only [h3, if_false, Finset.sum_const_zero, add_zero]
  rw [sum_ite_triple_eq p (fun a' c' d' => φ a' * φ' c' * ψ d') a b c]
  rw [Finset.sum_comm]
  rw [sum_ite_triple_eq p (fun c' a' d' => φ a' * φ' c' * ψ d') a b c]
  ring

theorem sum_ite_word_mul {R : ℕ} (L : List (Fin R)) (hL : L.length ≤ 4) (x : ℂ_[p])
    (G : List (Fin R) → ℂ_[p]) :
    ∑ w : W0 R 4, (if L = w.1 then x else 0) * G w.1 = x * G L := by
  rw [Finset.sum_eq_single ⟨L, hL⟩]
  · simp
  · intro w _ hw
    rw [if_neg, zero_mul]
    intro h; exact hw (Subtype.ext h.symm)
  · simp

theorem sum_magnusCubicCovector_mul {F : Type} [Group F] {R : ℕ} (μ : F → List (Fin R) → ℤ_[p])
    (φ φ' ψ : Fin R → ℂ_[p]) (v : F) :
    ∑ w, magnusCubicCovector p φ φ' ψ w * padicIntToComplexPadic p (μ v w.1) = magnusCubicFunction p μ φ φ' ψ v := by
  simp only [magnusCubicCovector, magnusCubicFunction, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [add_mul, Finset.sum_add_distrib]
  rw [sum_ite_word_mul p _ (by simp) _ (fun w => padicIntToComplexPadic p (μ v w)),
    sum_ite_word_mul p _ (by simp) _ (fun w => padicIntToComplexPadic p (μ v w))]
  by_cases hac : a = c
  · simp only [hac, true_and]
    rw [sum_ite_word_mul p _ (by simp) _ (fun w => padicIntToComplexPadic p (μ v w))]
    simp; ring
  · simp only [hac, false_and, if_false, zero_mul, Finset.sum_const_zero]
    simp; ring

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
