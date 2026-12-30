import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix MvPolynomial

namespace MumfordTateTateForms

variable {g : ℕ}

theorem exists_rows_det_ne_zero₂ {ι : Type} (r : ι → Fin g → ℂ) (h : ∀ v, (∀ i, r i ⬝ᵥ v = 0) → v = 0) :
    ∃ t : Fin g → ι, (Matrix.of fun j => r (t j)).det ≠ 0 := by
  have top : Submodule.span ℂ (Set.range r) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have key : ∀ w, f w = w ⬝ᵥ fun k => f (Pi.single k 1) := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    have := h (fun k => f (Pi.single k 1)) fun i => by
      rw [← key]; exact hle (Submodule.subset_span ⟨i, rfl⟩)
    apply hf
    ext1 k
    ext
    simpa using congrFun this k
  obtain ⟨κ, a, -, hs, hl⟩ := exists_linearIndependent' ℂ r
  let b := Module.Basis.mk hl (by rw [hs, top])
  let e : Fin g ≃ κ := (Pi.basisFun ℂ (Fin g)).indexEquiv b
  refine ⟨fun j => a (e j), ?_⟩
  have : LinearIndependent ℂ (Matrix.of fun j => r (a (e j))).row := hl.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 this)).ne_zero

theorem fderiv_eq_partialDeriv_dotProduct (f : (Fin g → ℂ) → ℂ) (z v) : fderiv ℂ f z v = (fun k => pd k f z) ⬝ᵥ v := by
  have := LinearMap.pi_apply_eq_sum_univ (fderiv ℂ f z).toLinearMap v
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm]
  simp only [pd]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

theorem hasFDerivAt_eval_mvPolynomial {J : Type} [Fintype J] [DecidableEq J] {x : J → (Fin g → ℂ) → ℂ} {z}
    (h : ∀ s, DifferentiableAt ℂ (x s) z) (Q : MvPolynomial J ℂ) :
    HasFDerivAt (fun z => eval (fun s => x s z) Q)
      (∑ s, eval (fun s => x s z) (pderiv s Q) • fderiv ℂ (x s) z) z := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using hasFDerivAt_const c z
  | add p q hp hq =>
    simpa [add_smul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    have := hp.fun_mul (h i).hasFDerivAt
    simp only [map_mul, eval_X]
    convert this using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_smul,
      Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
    congr 1
    rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply, eq_comm]

theorem eq_zero_of_pderiv_stable_via_taylor {J : Type} (R : MvPolynomial J ℂ → Prop)
    (h0 : ∀ c, R (C c) → c = 0) (h1 : ∀ Q, R Q → ∀ s, R (pderiv s Q)) (Q) (h : R Q) : Q = 0 := by
  classical
  have base : ∀ Q, R Q → Q.totalDegree = 0 → Q = 0 := fun Q h hd => by
    rw [totalDegree_eq_zero_iff_eq_C] at hd
    rw [hd] at h
    rw [hd, h0 _ h, map_zero]
  have : ∀ d Q, R Q → Q.totalDegree ≤ d → Q = 0 := by
    intro d
    induction d with
    | zero => exact fun Q h hd => base Q h (Nat.le_zero.1 hd)
    | succ d ih =>
      intro Q h hd
      have hz : ∀ s, pderiv s Q = 0 := fun s => ih _ (h1 Q h s) <| by
        refine Finset.sup_le fun m hm => ?_
        rw [mem_support_iff, coeff_pderiv] at hm
        have := (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))).trans hd
        rw [Finsupp.sum_add_index' (by simp) (by simp)] at this
        simpa using this
      refine base Q h ((totalDegree_eq_zero_iff _ _).2 fun m hm s => ?_)
      by_contra hs
      have e : m - Finsupp.single s 1 + Finsupp.single s 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs))
      have := coeff_pderiv (i := s) Q (m - Finsupp.single s 1)
      rw [hz s, e] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact mem_support_iff.1 hm h
      · exact Nat.cast_add_one_ne_zero _ h
  exact this _ Q h le_rfl

theorem isOpen_dense_ne_zero_of_analytic {F : (Fin g → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ) (h : ∃ z, F z ≠ 0) :
    IsOpen {z | F z ≠ 0} ∧ Dense {z | F z ≠ 0} := by
  refine ⟨isOpen_ne_fun (continuousOn_univ.1 hF.continuousOn) continuous_const, fun z => ?_⟩
  rw [mem_closure_iff_frequently]
  intro hz
  obtain ⟨w, hw⟩ := h
  exact hw (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    (hz.mono fun y hy => by simpa using hy) (Set.mem_univ w))

theorem exists_analytic_clear_denominator {J : Type} {f : J → (Fin g → ℂ) → ℂ} {o : (Fin g → ℂ) → ℂ}
    (hf : ∀ s, AnalyticOnNhd ℂ (f s) Set.univ) (ho : AnalyticOnNhd ℂ o Set.univ)
    (Q : MvPolynomial J ℂ) : ∃ (d : ℕ) (F : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ F Set.univ ∧
      ∀ z, o z ≠ 0 → F z = o z ^ d * eval (fun s => f s z / o z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun _ => c, analyticOnNhd_const, by simp⟩
  | add p q hp hq =>
    obtain ⟨d, F, hF, e⟩ := hp
    obtain ⟨d', F', hF', e'⟩ := hq
    refine ⟨d + d', fun z => o z ^ d' * F z + o z ^ d * F' z,
      ((ho.pow _).mul hF).add ((ho.pow _).mul hF'), fun z hz => ?_⟩
    simp only [e z hz, e' z hz, map_add]; ring
  | mul_X p i hp =>
    obtain ⟨d, F, hF, e⟩ := hp
    refine ⟨d + 1, fun z => F z * f i z, hF.mul (hf i), fun z hz => ?_⟩
    simp only [e z hz, map_mul, eval_X]; field_simp; ring

theorem exists_open_dense_eval_ratio_ne_zero {J : Type} {f : J → (Fin g → ℂ) → ℂ} {o : (Fin g → ℂ) → ℂ}
    (hf : ∀ s, AnalyticOnNhd ℂ (f s) Set.univ) (ho : AnalyticOnNhd ℂ o Set.univ)
    (Q : MvPolynomial J ℂ) (h : ¬ ∀ z, o z ≠ 0 → eval (fun s => f s z / o z) Q = 0) :
    ∃ U : Set (Fin g → ℂ), IsOpen U ∧ Dense U ∧ ∀ z ∈ U, eval (fun s => f s z / o z) Q ≠ 0 := by
  obtain ⟨d, F, hF, e⟩ := exists_analytic_clear_denominator hf ho Q
  push Not at h
  obtain ⟨w, hw, hw'⟩ := h
  have := isOpen_dense_ne_zero_of_analytic (F := fun z => o z * F z) (ho.mul hF)
    ⟨w, mul_ne_zero hw (by rw [e w hw]; exact mul_ne_zero (pow_ne_zero _ hw) hw')⟩
  refine ⟨_, this.1, this.2, fun z hz => ?_⟩
  have h2 := right_ne_zero_of_mul hz
  rw [e z (left_ne_zero_of_mul hz)] at h2
  exact right_ne_zero_of_mul h2

end MumfordTateTateForms
