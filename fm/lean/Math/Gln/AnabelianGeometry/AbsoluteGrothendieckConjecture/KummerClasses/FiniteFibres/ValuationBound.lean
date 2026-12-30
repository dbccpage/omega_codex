import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FiniteFibres
open NumberField IsDedekindDomain MvPolynomial
noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem valuation_eval_le_one_of_integral_coeff (v : HeightOneSpectrum (𝓞 K)) {ι : Type} (q : MvPolynomial ι K)
    (hq : ∀ c ∈ q.coeffs, v.valuation K c ≤ 1) (p : ι → 𝓞 K) :
    v.valuation K (eval (fun i => (p i : K)) q) ≤ 1 := by
  have := MvPolynomial.eval_mem (s := (v.valuation K).integer) (p := q)
    (fun d hd => hq _ (coeff_mem_coeffs d (mem_support_iff.mp hd)))
    (v := fun i => (p i : K)) (fun i => HeightOneSpectrum.valuation_le_one v (p i))
  exact this

theorem valuation_eval_lt_one_of_pow_eq_sum {ι A : Type} [Fintype A] (F q : A → MvPolynomial ι K) (g : MvPolynomial ι K)
    (N : ℕ) (h : g ^ N = ∑ a, q a * F a) :
    ∃ B : Set (HeightOneSpectrum (𝓞 K)), B.Finite ∧ ∀ v, v ∉ B → ∀ p : ι → 𝓞 K,
      (∀ a, v.valuation K (eval (fun i => (p i : K)) (F a)) < 1) →
      v.valuation K (eval (fun i => (p i : K)) g) < 1 := by
  classical
  refine ⟨⋃ a, ⋃ c ∈ (q a).coeffs, HeightOneSpectrum.Support (𝓞 K) c, ?_, ?_⟩
  · exact Set.finite_iUnion fun a => Set.Finite.biUnion (q a).coeffs.finite_toSet
      fun c _ => HeightOneSpectrum.Support.finite (𝓞 K) c
  intro v hv p hF
  have hq : ∀ a, ∀ c ∈ (q a).coeffs, v.valuation K c ≤ 1 := by
    intro a c hc
    by_contra hlt
    exact hv (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion₂.mpr ⟨c, hc, lt_of_not_ge hlt⟩⟩)
  have he := congrArg (eval (fun i => (p i : K))) h
  simp only [map_pow, map_sum, map_mul] at he
  have hlt : v.valuation K (eval (fun i => (p i : K)) g) ^ N < 1 := by
    rw [← map_pow, he]
    refine Valuation.map_sum_lt _ one_ne_zero fun a _ => ?_
    rw [map_mul]
    calc v.valuation K (eval (fun i => (p i : K)) (q a)) *
          v.valuation K (eval (fun i => (p i : K)) (F a))
        ≤ 1 * v.valuation K (eval (fun i => (p i : K)) (F a)) :=
          mul_le_mul_left (valuation_eval_le_one_of_integral_coeff v (q a) (hq a) p) _
      _ < 1 := by rw [one_mul]; exact hF a
  by_contra hge
  exact absurd hlt (not_lt.mpr (one_le_pow₀ (le_of_not_gt hge)))
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FiniteFibres
