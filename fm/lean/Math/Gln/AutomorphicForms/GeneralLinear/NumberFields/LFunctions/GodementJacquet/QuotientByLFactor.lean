import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.EpsilonFactors₂ (eul')

namespace Quotient
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {Φ : Mx n (v.adicCompletion K) → ℂ} {c : GLv v n → ℂ} {β : Multiset ℂ} {F : ℂ → ℂ}

theorem i_add (c' : GLv v n → ℂ) (s : ℂ) : integrand Φ (c + c') s = fun x => integrand Φ c s x + integrand Φ c' s x := by
  funext x; simp only [integrand, ex0, Pi.add_apply]; split_ifs <;> ring
theorem i_smul (a s : ℂ) : integrand Φ (a • c) s = fun x => a * integrand Φ c s x := by
  funext x; simp only [integrand, ex0, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
theorem i_smul' (a s : ℂ) : integrand (a • Φ) c s = fun x => a * integrand Φ c s x := by
  funext x; simp only [integrand, Pi.smul_apply, smul_eq_mul]; ring
theorem i_bar (s : ℂ) : integrand (star Φ) (star c) s = fun x => conj (integrand Φ c (conj s) x) := by
  funext x
  simp only [integrand, ex0, map_mul, ← exp_conj, apply_dite conj, Pi.star_apply, RCLike.star_def]
  simp [map_ofNat]

theorem i_move (h : GLv v n) (s : ℂ) : integrand (fun x => Φ (of.symm (of x * h.val))) (fun g => c (g * h)) s =
    fun x => exp (-(s - (n + 1) / 2) * Real.log ‖h.val.det‖) * integrand Φ c s (of.symm (of x * h.val)) := by
  funext x
  simp only [integrand, ex0]
  by_cases u : IsUnit (of x)
  · have u' : IsUnit (of (of.symm (of x * h.val))) := u.mul h.isUnit
    have d : Real.log ‖(of (of.symm (of x * h.val))).det‖ = Real.log ‖(of x).det‖ + Real.log ‖h.val.det‖ := by
      rw [Equiv.apply_symm_apply, det_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 ((isUnit_iff_isUnit_det _).1 u).ne_zero)
        (norm_ne_zero_iff.2 ((isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero)]
    rw [dif_pos u, dif_pos u', show u'.unit = u.unit * h from Units.ext rfl, d, mul_left_comm (exp _), ← exp_add, ofReal_add]
    congr 2; ring
  · rw [dif_neg u, dif_neg fun u' : IsUnit (of (of.symm (of x * h.val))) => u ((Units.isUnit_mul_units _ h).1 u')]; ring

def right (h : GLv v n) : Mx n (v.adicCompletion K) ≃ₜ Mx n (v.adicCompletion K) where
  toFun x := of.symm (of x * h.val)
  invFun x := of.symm (of x * h⁻¹.val)
  left_inv x := by
    show of.symm (of x * h.val * h⁻¹.val) = x
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
  right_inv x := by
    show of.symm (of x * h⁻¹.val * h.val) = x
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
  continuous_toFun := by
    show Continuous fun x : Matrix (Fin n) (Fin n) (v.adicCompletion K) => x * h.val
    exact continuous_id.matrix_mul continuous_const
  continuous_invFun := by
    show Continuous fun x : Matrix (Fin n) (Fin n) (v.adicCompletion K) => x * h⁻¹.val
    exact continuous_id.matrix_mul continuous_const

theorem pow_mem (j : ℤ) : (fun s => qs v s ^ j) ∈ laurent v := Submodule.subset_span ⟨j, rfl⟩

variable {μ : Measure (v.adicCompletion K)} [μ.IsAddHaarMeasure]
theorem change (h : GLv v n) {f : Mx n (v.adicCompletion K) → ℂ} (hf : Integrable f (muM μ n n)) : Integrable (fun x => f (of.symm (of x * h.val))) (muM μ n n) ∧
    ∫ x, f (of.symm (of x * h.val)) ∂muM μ n n = ((‖h.val.det‖⁻¹ ^ n : ℝ) : ℂ) * ∫ x, f x ∂muM μ n n := by
  have := (s_GodementJacquet_St_lcF K v).1
  have hL : (muM μ n n).map (right h) = _ := ((s_GodementJacquet_St_lin _ μ _ _ (s_GodementJacquet_St_lcF2 K v μ inferInstance)).2 n n).2.2.2 h
  have e := (right h).measurableEmbedding
  refine ⟨e.integrable_map_iff.1 (hL ▸ hf.smul_measure ENNReal.ofReal_ne_top), (e.integral_map f).symm.trans ?_⟩
  rw [hL, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), real_smul]

theorem api (L : LaurentRingRules v) (hF : IsQuotient μ β Φ c F) : ZetaQuotientRules μ β Φ c F where
  uniq F' h := L.same _ _ h.1 _ hF.1 fun s hs => (h.2 s hs.le).2.trans (hF.2 s hs.le).2.symm
  add c' F' h := ⟨add_mem hF.1 h.1, fun s hs => by
    rw [i_add, integral_add (hF.2 s hs).1 (h.2 s hs).1, Pi.add_apply, (hF.2 s hs).2, (h.2 s hs).2, mul_add]
    exact ⟨(hF.2 s hs).1.add (h.2 s hs).1, rfl⟩⟩
  smul a := ⟨⟨Submodule.smul_mem _ a hF.1, fun s hs => by
    rw [i_smul, integral_const_mul, Pi.smul_apply, (hF.2 s hs).2, smul_eq_mul, mul_left_comm]
    exact ⟨(hF.2 s hs).1.const_mul a, rfl⟩⟩, Submodule.smul_mem _ a hF.1, fun s hs => by
    rw [i_smul', integral_const_mul, Pi.smul_apply, (hF.2 s hs).2, smul_eq_mul, mul_left_comm]
    exact ⟨(hF.2 s hs).1.const_mul a, rfl⟩⟩
  bar := ⟨(L.bar F hF.1).1, fun s hs => by
    have h := hF.2 (conj s) (by simpa using hs)
    beta_reduce
    rw [i_bar, integral_conj, h.2, map_mul, ← EpsilonFactors₂.Loc.eul_conj, EpsilonFactors₂.Loc.residueCpow_conj, conj_conj]
    exact ⟨(conjCLE.integrable_comp_iff).2 h.1, rfl⟩⟩
  move h j hj := ⟨by
    have := Submodule.smul_mem _ (qs v (((n : ℂ) - 1) / 2) ^ j) (L.mul _ (pow_mem j) F hF.1)
    convert this using 1
    funext s; simp [mul_assoc], fun s hs => by
    have hc := change h (hF.2 s hs).1
    beta_reduce
    rw [i_move, integral_const_mul, hc.2, (hF.2 s hs).2]
    refine ⟨hc.1.const_mul _, ?_⟩
    have q0 := one_pos.trans (EpsilonFactors₂.Loc.q1 v)
    have e : ((‖h.val.det‖⁻¹ ^ n : ℝ) : ℂ) = exp (-(n * (j * Real.log (q v)))) := by
      rw [hj, ← Real.exp_log (pow_pos (inv_pos.2 (zpow_pos q0 j)) n), Real.log_pow, Real.log_inv, Real.log_zpow, ofReal_exp]
      congr 1; simp
    have e' : qs v (((n : ℂ) - 1) / 2) ^ j * qs v s ^ j = exp (-(s - (n + 1) / 2) * Real.log ‖h.val.det‖) * exp (-(n * (j * Real.log (q v)))) := by
      rw [hj, Real.log_zpow, EpsilonFactors₂.Loc.residueCpow_eq_exp, EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_int_mul, ← exp_int_mul, ← exp_add, ← exp_add, ofReal_mul, ofReal_intCast]
      congr 1; ring
    simp only [e, e']; ring⟩

theorem le (L : LaurentRingRules v) {C : Set (GLv v n → ℂ)} {β' : Multiset ℂ} (h : IsLFactor C β) (h' : IsLFactor C β') : β ≤ β' := by
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  have key : ∀ F ∈ laurent v, ∃ A ∈ laurent v, ∀ s, F s * eulerFactorPolynomial β' (qs v s) = A s * eulerFactorPolynomial β (qs v s) := fun F hF => by
    rw [← (h.2 μ).2] at hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨Φ, hΦ, c, hc, hF⟩ := hF
      obtain ⟨A, hA⟩ := (h'.2 μ).1 Φ hΦ c hc
      refine ⟨A, hA.1, congrFun (L.same (((n : ℝ) + 1) / 2) _ (L.mul _ hF.1 _ (L.euler β').1) _ (L.mul _ hA.1 _ (L.euler β).1) fun s hs => ?_)⟩
      show F s * eulerFactorPolynomial β' (qs v s) = A s * eulerFactorPolynomial β (qs v s)
      rw [(hF.2 s hs.le).2, (hA.2 s hs.le).2]; ring
    | zero => exact ⟨0, zero_mem _, fun s => by simp⟩
    | add F F' _ _ a b =>
      obtain ⟨A, hA, a⟩ := a
      obtain ⟨A', hA', b⟩ := b
      exact ⟨A + A', add_mem hA hA', fun s => by rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, a, b]⟩
    | smul z F _ a =>
      obtain ⟨A, hA, a⟩ := a
      exact ⟨z • A, Submodule.smul_mem _ z hA, fun s => by rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, a]⟩
  obtain ⟨A, hA, e⟩ := key _ (pow_mem 0)
  exact L.dvd β β' h.1 A hA fun s => by simpa using e s

theorem star_mem_testFunction (h : Φ ∈ TsF (v.adicCompletion K) n) : star Φ ∈ TsF (v.adicCompletion K) n := ⟨h.1.comp star, h.2.comp_left (star_zero ℂ)⟩

theorem bar (L : LaurentRingRules v) {C : Set (GLv v n → ℂ)} (h : IsLFactor C β) : IsLFactor {c | star c ∈ C} (β.map conj) := by
  refine ⟨by simpa using h.1, fun μ _ => ⟨fun Φ hΦ c hc => ?_, le_antisymm (Submodule.span_le.2 fun F ⟨_, _, _, _, hF⟩ => hF.1) fun F hF => ?_⟩⟩
  · obtain ⟨F, hF⟩ := (h.2 μ).1 _ (star_mem_testFunction hΦ) _ hc
    exact ⟨_, by simpa using (api L hF).bar⟩
  · have key : ∀ A ∈ laurent v, (fun s => conj (A (conj s))) ∈ Submodule.span ℂ {F | ∃ Φ ∈ TsF (v.adicCompletion K) n, ∃ c ∈ {c | star c ∈ C}, IsQuotient μ (β.map conj) Φ c F} := fun A hA => by
      rw [← (h.2 μ).2] at hA
      induction hA using Submodule.span_induction with
      | mem A hA =>
        obtain ⟨Φ, hΦ, c, hc, hA⟩ := hA
        exact Submodule.subset_span ⟨_, star_mem_testFunction hΦ, star c, by simpa using hc, (api L hA).bar⟩
      | zero => convert Submodule.zero_mem _ using 1; funext s; simp
      | add A A' _ _ a b => convert add_mem a b using 1; funext s; simp
      | smul z A _ a => convert Submodule.smul_mem _ (conj z) a using 1; funext s; simp
    simpa using key _ (L.bar F hF).1
end Quotient

theorem s_quotient (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h1 : St_laurent K) : St_quotient K := fun v _ =>
  ⟨fun _ _ _ _ _ _ => Quotient.api (h1 v), fun _ _ h => ⟨fun _ h' => le_antisymm (Quotient.le (h1 v) h' h) (Quotient.le (h1 v) h h'), Quotient.bar (h1 v) h⟩⟩

end GeneralLinearForms.GodementJacquetLocalFactors
