import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FiniteFibres.FibreEquations
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FiniteFibres
open NumberField IsDedekindDomain MvPolynomial
noncomputable section

theorem valuation_eval_fibreEquations_lt_one {K : Type} [Field K] [NumberField K] {e m : ℕ}
    (c : Fin (m + 2) → Fin (m + 2) → K) (R : HeightOneSpectrum (𝓞 K))
    (p : Fin e → Fin (m + 2) → 𝓞 K) (h01 : ∀ s, p s 0 = 0 ∧ p s 1 = 1)
    (hv : ∀ i j, i < j → R.valuation K (c i j - ∏ s, ((p s j - p s i : 𝓞 K) : K)) < 1)
    (a : (Fin e ⊕ Fin e) ⊕ (Fin (m + 2) × Fin (m + 2))) :
    R.valuation K (eval (fun q => (p q.1 q.2 : K)) (fibreEquations₂ c a)) < 1 := by
  rcases a with (s | s) | ⟨i, j⟩
  · simp [fibreEquations₂, (h01 s).1]
  · simp [fibreEquations₂, (h01 s).2]
  · simp only [fibreEquations₂]
    split_ifs with hij
    · simp only [map_sub, map_prod, eval_X, eval_C]
      rw [Valuation.map_sub_swap]
      have := hv i j hij
      push_cast at this
      exact this
    · simp
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FiniteFibres
