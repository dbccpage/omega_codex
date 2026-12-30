import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.DualLattice

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem psi_dotProduct_eq_prod_local (hb : AdeleComponentProperties k) (hψ : ∀ x y : Ad k, psi (x + y) = psi x * psi y) (h0 : psi (0 : Ad k) = 1) (P : Finset (Pl k)) (x₀ : ∀ u : Pl k, Mx n (u.adicCompletion k))
    (y : Fin (n * n) → Ad k) : psi (ce P x₀ ⬝ᵥ y) = ∏ u ∈ P, psi (ev u (∑ a, ∑ b, x₀ u a b * mv u y a b)) := by
  have e : ce P x₀ = fun i => ∑ u ∈ P, ev u ((fun u i => x₀ u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) u i) := rfl
  rw [e, dot_ev hb, psi_sum hψ h0]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← sum_finProdFinEquiv_symm (fun a b => x₀ u a b * mv u y a b)]
  simp only [mv_symm]

theorem exp_mul_logNorm_eq_prod_pow (hl : IdeleLogNormProperties k) (P : Finset (Pl k)) (t : ∀ u : Pl k, u.adicCompletion k) (ht : ∀ u ∈ P, t u ≠ 0) (M : (Ad k)ˣ) (hM0 : pinf M.val = 1)
    (hM1 : ∀ u ∈ P, pv u M.val = t u) (hM2 : ∀ u ∉ P, pv u M.val = 1) (m : ℕ) : Real.exp (m * ln M) = (∏ u ∈ P, ‖t u‖) ^ m := by
  rw [hl.fin M P hM0 (fun v hv => by rw [hM2 v hv, norm_one]), Real.exp_nat_mul, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [hM1 u hu, Real.exp_log (norm_pos_iff.2 (ht u hu))]

theorem scal {ι : Type} (P : Finset ι) (A B : ι → ℝ) (hB : ∀ u ∈ P, 0 < B u) (m : ℕ) :
    (∏ u ∈ P, A u) ^ m = (∏ u ∈ P, (B u ^ m)⁻¹) * ∏ u ∈ P, (A u * B u) ^ m := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun u hu => ?_
  have := (hB u hu).ne'
  rw [mul_pow]; field_simp

theorem cut_cont (hb : AdeleComponentProperties k) {m : ℕ} (M : (Ad k)ˣ) (e : Fin m → Ad k) (f : (Fin m → EE k) → ℂ) (hf : Continuous f) :
    Continuous fun x : Fin m → Ad k => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0 := by
  have hSc : IsClopen {x : Fin m → Ad k | ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i))} := by
    rw [Set.ofPred_forall]
    exact isClopen_iInter_of_finite (fun i => hb.opn.preimage (continuous_const.mul ((continuous_apply i).sub continuous_const)))
  have hfr := isClopen_iff_frontier_eq_empty.mp hSc
  have hpc : Continuous (fun x : Fin m → Ad k => pinf ∘ x) := continuous_pi (fun i => hb.cont.1.comp (continuous_apply i))
  exact Continuous.if (fun x hx => by
    have h' : x ∈ frontier {x : Fin m → Ad k | ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i))} := hx
    rw [hfr] at h'
    exact absurd h' (Set.notMem_empty x)) (hf.comp hpc) continuous_const

theorem cut_supp (hbox : ∀ R, IsCompact (box (k := k) R)) {m : ℕ} (M : (Ad k)ˣ) (hM : pinf (M⁻¹).val = 1) (e : Fin m → Ad k) (he : ∀ i, pinf (e i) = 0) (f : (Fin m → EE k) → ℂ) (R : ℝ)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) : HasCompactSupport fun x : Fin m → Ad k => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0 := by
  refine HasCompactSupport.intro (isCompact_univ_pi (fun i => (hbox R).image (continuous_const.add (continuous_const_mul M.val)) :
    ∀ i, IsCompact ((fun t => e i + M.val * t) '' box R))) (fun x hx => ?_)
  by_contra h
  apply hx
  split_ifs at h with h1
  · rw [Set.mem_univ_pi]
    intro i
    refine ⟨(M⁻¹).val * (x i - e i), ⟨?_, h1 i⟩, ?_⟩
    · rw [map_mul, hM, one_mul, map_sub, he i, sub_zero]
      exact (norm_le_pi_norm (pinf ∘ x) i).trans (hf _ h)
    · simp only
      rw [← mul_assoc, Units.mul_inv, one_mul]
      abel
  · exact absurd rfl h

end GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff
