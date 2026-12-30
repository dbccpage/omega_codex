import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SeriesRationality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaRightHalfPlane

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

lemma an {f : ℂ → ℂ} (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f Set.univ :=
  (hf.differentiableOn).analyticOnNhd isOpen_univ

lemma mul_ne {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (f0 : f ≠ 0) (g0 : g ≠ 0) : (fun s => f s * g s) ≠ 0 := by
  intro h
  rcases (an hf).eq_zero_or_eq_zero_of_mul_eq_zero (an hg) (fun z _ => congrFun h z) isPreconnected_univ with h | h
  · exact f0 (funext fun z => h z (Set.mem_univ z))
  · exact g0 (funext fun z => h z (Set.mem_univ z))

lemma dX {q : ℝ} (hq : 1 < q) : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) := by
  have : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  exact (differentiable_id.neg).const_cpow (Or.inl this)

lemma dP {q : ℝ} (hq : 1 < q) (D : ℂ[X]) (ζ : ℂ) :
    Differentiable ℂ (fun s : ℂ => D.eval (ζ * (q : ℂ) ^ (-s))) :=
  D.differentiable.comp ((dX hq).const_mul ζ)

lemma nz {q : ℝ} (hq : 1 < q) {D : ℂ[X]} (hD : D ≠ 0) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (fun s : ℂ => D.eval (ζ * (q : ℂ) ^ (-s))) ≠ 0 := by
  intro h
  apply hD
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ζ * (q : ℂ) ^ n) ?_ ?_
  · intro m n hmn
    have h1 : (q : ℂ) ^ m = (q : ℂ) ^ n := mul_left_cancel₀ hζ hmn
    have h2 : q ^ m = q ^ n := by exact_mod_cast h1
    exact pow_right_injective₀ (by linarith) (by linarith) h2
  · intro n
    have := congrFun h (-(n : ℂ))
    simpa [Polynomial.IsRoot] using this

lemma far {F : ℂ → ℂ} (dF : Differentiable ℂ F) (nF : F ≠ 0) (M : ℝ) : ∃ s : ℂ, M < s.re ∧ F s ≠ 0 := by
  by_contra h
  push_neg at h
  apply nF
  refine (an dF).eq_of_eventuallyEq (an (differentiable_const 0)) (z₀ := ((M + 1 : ℝ) : ℂ)) ?_
  have ho : IsOpen {s : ℂ | M < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds (show M < (((M + 1 : ℝ) : ℂ)).re by simp)] with s hs
  exact h s hs

theorem main : St_dom → St_e1 := by
  intro _ k _ _ v S' a' e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ Pg Qg A B Z c b σ' hEv hGJ hQg hζ dbR hbR
  obtain ⟨dE1, dE2, dE3, dop, dj, dj', hop, C₁, C₂, C₃, C₄, C₅, C₆, hC1, hC2, hC3, hC4, hC5, hC6, hev⟩ := hEv
  obtain ⟨dZ, hZ, hc, hgj⟩ := hGJ
  have hq := q_gt v
  have nbR : bR ≠ 0 := fun h => hbR (by rw [h]; rfl)
  obtain ⟨s, hs, hF⟩ := far (((dop.mul dbR).mul dZ).mul (dP hq Qg ζ)) (mul_ne ((dop.mul dbR).mul dZ) (dP hq Qg ζ) (mul_ne (dop.mul dbR) dZ (mul_ne dop dbR hop nbR) hZ) (nz hq hQg hζ)) (max σ σ')
  have n1 : E₁ ≠ 0 := by
    intro h0
    obtain ⟨L, L', hL, hL', g1, g2⟩ := hgj s (lt_of_le_of_lt (le_max_right _ _) hs)
    obtain ⟨e1, -⟩ := hev s (lt_of_le_of_lt (le_max_left _ _) hs) L L' hL hL'
    simp only [qs] at g1
    have hQ := right_ne_zero_of_mul hF
    have hZs := right_ne_zero_of_mul (left_ne_zero_of_mul hF)
    have hb := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hF))
    have ho := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hF))
    have hLne : L ≠ 0 := by
      intro hL0
      rw [hL0, mul_zero] at g1
      exact (mul_ne_zero hQ hZs) g1
    rw [h0] at e1
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hC1 ho) hLne) hb) e1.symm
  refine ⟨n1, ?_⟩
  have d1s : Differentiable ℂ (fun s : ℂ => E₁ (1 - s)) := dE1.comp ((differentiable_const 1).sub differentiable_id)
  have n1s : (fun s : ℂ => E₁ (1 - s)) ≠ 0 := by
    intro h
    apply n1
    funext s
    have := congrFun h (1 - s)
    simpa using this
  obtain ⟨t, ht, hG⟩ := far d1s n1s (max σ σ')
  obtain ⟨L, L', hL, hL', g1, g2⟩ := hgj t (lt_of_le_of_lt (le_max_right _ _) ht)
  obtain ⟨-, -, -, e4, e5, e6⟩ := hev t (lt_of_le_of_lt (le_max_left _ _) ht) L L' hL hL'
  have hG' : E₁ (1 - t) ≠ 0 := hG
  rw [e4] at hG'
  have hbL := right_ne_zero_of_mul hG'
  have hL'' := right_ne_zero_of_mul (left_ne_zero_of_mul hG')
  have hop' := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hG'))
  have hj := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hG')))
  have hΓ := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hG'))))
  constructor
  · intro h0
    rw [h0] at e5
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hC5 hΓ) hop') hL'') hbL) e5.symm
  · intro h0
    rw [h0] at e6
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hC6 hj) hop') hL'') hbL) e6.symm

end GeneralLinearForms.Proofs₂.GammaRightHalfPlane
