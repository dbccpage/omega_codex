import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerProducts.LogPowerSumsRadius

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductLogarithm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.EulerProductExponential

variable {k : Type} [Field k] [NumberField k]

theorem fiber (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (γ : Sys k) (x : ℝ)
    (hsum : Summable fun p => ‖ls S γ x p‖) (v : Pl k) (hv : v ∉ S) : ∀ z ∈ γ v, ‖z‖ ≤ q v ^ x := by
  have hq0 : 0 < q v := by linarith [hq v]
  have h1 : Summable fun j : ℕ+ => ‖((γ v).map (· ^ (j : ℕ))).sum‖ / (j : ℕ) * (q v ^ (-x)) ^ (j : ℕ) := by
    have := hsum.comp_injective (i := fun j : ℕ+ => ((v, j) : PlaceExponentPair k)) (fun a b h => by simpa using h)
    refine this.congr fun j => ?_
    simp only [Function.comp_apply]
    rw [norm_logTerm_of_notMem hq S γ _ v j hv, Complex.ofReal_re]
  intro z hz
  have h2 := norm_mul_le_one_of_summable_powerSum (γ v) _ (Real.rpow_pos_of_pos hq0 _) h1 z hz
  have e : q v ^ (-x) * q v ^ x = 1 := by rw [← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero]
  calc ‖z‖ = ‖z‖ * q v ^ (-x) * q v ^ x := by rw [mul_assoc, e, mul_one]
    _ ≤ 1 * q v ^ x := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hq0.le x)
    _ = _ := one_mul _

theorem norm_logTerm_le_of_le_re (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (γ : Sys k) (x : ℝ) (s : ℂ) (hs : x ≤ s.re) (p : PlaceExponentPair k) :
    ‖ls S γ s p‖ ≤ ‖ls S γ x p‖ := by
  obtain ⟨v, j⟩ := p
  by_cases hv : v ∈ S
  · rw [ls_eq_zero_of_mem S γ _ _ hv, ls_eq_zero_of_mem S γ _ _ hv]
  · rw [norm_logTerm_of_notMem hq S γ _ v j hv, norm_logTerm_of_notMem hq S γ _ v j hv, Complex.ofReal_re]
    have h1 : (1 : ℝ) ≤ q v := by linarith [hq v]
    have h2 : q v ^ (-s.re) ≤ q v ^ (-x) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) h2 _) (by positivity)

theorem differentiable_ls (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (γ : Sys k) (p : PlaceExponentPair k) :
    Differentiable ℂ fun s => ls S γ s p := by
  by_cases hv : p.1 ∈ S
  · simp only [ls, if_pos hv]; exact differentiable_const _
  · simp only [ls, if_neg hv]
    have h0 : ((Qp p : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Qp]; exact pow_ne_zero _ (by linarith [hq p.1])
    intro s
    exact (differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow (Or.inl h0))

theorem part2 (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (γ : Sys k) (x : ℝ)
    (hsum : Summable fun p => ‖ls S γ x p‖) :
    (∀ v ∉ S, ∀ z ∈ γ v, ‖z‖ ≤ q v ^ x) ∧ DifferentiableOn ℂ (fun s => ∑' p, ls S γ s p) {s | x < s.re} ∧
    ∀ s : ℂ, x < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹) (Complex.exp (∑' p, ls S γ s p)) := by
  have hb := fiber hq S γ x hsum
  refine ⟨hb, ?_, ?_⟩
  · exact differentiableOn_tsum_of_summable_norm hsum (fun p => (differentiable_ls hq S γ p).differentiableOn)
      (isOpen_lt continuous_const Complex.continuous_re) (fun p s hs => norm_logTerm_le_of_le_re hq S γ x s (le_of_lt hs) p)
  · intro s hs
    have hls : Summable fun p => ls S γ s p := Summable.of_norm_bounded hsum (norm_logTerm_le_of_le_re hq S γ x s hs.le)
    have exists_place_above₆ : ∀ v, HasSum (fun j : ℕ+ => ls S γ s (v, j)) (∑' j : ℕ+, ls S γ s (v, j)) := fun v =>
      (hls.comp_injective (i := fun j : ℕ+ => ((v, j) : PlaceExponentPair k)) (fun a b h => by simpa using h)).hasSum
    have h1 := hasProd_cexp (hls.hasSum.prod_fiberwise exists_place_above₆)
    have hsupp : Function.mulSupport (fun v : Pl k => Complex.exp (∑' j : ℕ+, ls S γ s (v, j))) ⊆ {v | v ∉ S} := by
      intro v hv
      by_contra hS
      have hS' : v ∈ S := by simpa using hS
      have h0 : ∀ j : ℕ+, ls S γ s (v, j) = 0 := fun j => ls_eq_zero_of_mem S γ s (v, j) hS'
      apply hv
      simp only [h0, tsum_zero, Complex.exp_zero]
    have h2 := (hasProd_subtype_iff_of_mulSupport_subset hsupp).mpr h1
    have e : (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹) =
        ((fun v : Pl k => Complex.exp (∑' j : ℕ+, ls S γ s (v, j))) ∘ ((↑) : ({v | v ∉ S} : Set (Pl k)) → Pl k)) := by
      funext ⟨v, hv⟩
      simp only [Function.comp_apply]
      have hq0 : 0 < q v := by linarith [hq v]
      have hX : ∀ z ∈ γ v, ‖z * qs v s‖ < 1 := by
        intro z hz
        rw [norm_mul, qs, norm_ofReal_cpow_neg hq0]
        calc ‖z‖ * q v ^ (-s.re) ≤ q v ^ x * q v ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (hb v hv z hz) (Real.rpow_nonneg hq0.le _)
          _ = q v ^ (x - s.re) := by rw [← Real.rpow_add hq0]; ring_nf
          _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith [hq v]) (by linarith)
      have e1 : ∑' j : ℕ+, ls S γ s (v, j) = -((γ v).map fun z => Complex.log (1 - z * qs v s)).sum := by
        rw [← (locSum (γ v) (qs v s) hX).tsum_eq]
        exact tsum_congr fun j => logTerm_of_notMem hq S γ s v j hv
      rw [e1, locExp _ _ hX]
    rw [e]; exact h2

end GeneralLinearForms.Proofs₂.EulerProductLogarithm
