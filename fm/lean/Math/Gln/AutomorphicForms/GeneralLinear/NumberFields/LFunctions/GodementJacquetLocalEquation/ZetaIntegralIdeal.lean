import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

namespace StandardLc
open GeneralLinearForms.Main.Top GeneralLinearForms.LocalZetaFunction
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {μ : Measure (kv v)} {ψ : AddChar (kv v) ℂ} {β β' : Multiset ℂ} {Φ : Mx n (kv v) → ℂ} {c : GLv v n → ℂ} {F F' P P' : ℂ → ℂ}

theorem far {A : ℂ → Prop} : (∀ᶠ s in comap re atTop, A s) ↔ ∃ σ : ℝ, ∀ s : ℂ, σ ≤ s.re → A s := by
  simp only [eventually_comap, eventually_atTop]
  exact exists_congr fun σ => ⟨fun h s hs => h _ hs s rfl, fun h _ hb s e => h s (e ▸ hb)⟩
theorem same (h : F ∈ laurent v) (h' : F' ∈ laurent v) (e : ∀ᶠ s in comap re atTop, F s = F' s) : F = F' :=
  have ⟨σ, a⟩ := far.1 e; Laurent.same σ h h' fun s hs => a s hs.le
theorem unique (h : IsZeta μ β Φ c F) (h' : IsZeta μ β Φ c F') : F = F' := same h.1 h'.1 ((h.2.and h'.2).mono fun _ a => a.1.2.trans a.2.2.symm)
theorem eul_add (β β' : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (β + β') X = eulerFactorPolynomial β X * eulerFactorPolynomial β' X := by simp [eulerFactorPolynomial]
theorem more (h : IsZeta μ β Φ c F) (β' : Multiset ℂ) : IsZeta μ (β' + β) Φ c fun s => eulerFactorPolynomial β' (qs v s) * F s :=
  ⟨Laurent.mul (Laurent.euler β').1 h.1, h.2.mono fun s a => ⟨a.1, by beta_reduce; rw [a.2, eul_add, mul_assoc]⟩⟩
theorem of_quotient (h : IsQuotient μ β Φ c F) : IsZeta μ β Φ c F := ⟨h.1, far.2 ⟨_, h.2⟩⟩
theorem residueCardPow_add_eq_mul (s z : ℂ) : qs v (s + z) = qs v s * qs v z := by rw [qs, qs, qs, neg_add, cpow_add _ _ (EpsilonFactors₂.Loc.q0 v)]
theorem shift_mem (h : F ∈ laurent v) (z : ℂ) : (fun s => F (s + z)) ∈ laurent v := by
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨j, rfl⟩ := hx
    simpa only [residueCardPow_add_eq_mul, mul_zpow, mul_comm] using Laurent.const_mul_zpow_mem_laurent (v := v) (qs v z ^ j) j
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul c _ _ a => exact (laurent v).smul_mem c a
theorem i_twist (z s : ℂ) : integrand Φ (Pairs.twist (absPow z) c) s = integrand Φ c (s + z) := by
  funext x
  simp only [integrand, ex0]
  split_ifs with u
  · rw [Pairs.twist, absPow, show (GeneralLinearGroup.det u.unit).val = (of x).det from rfl, mul_right_comm _ (exp _), mul_assoc _ (exp _), ← exp_add]
    congr 2; ring
  · simp
theorem twist (h : IsZeta μ β Φ c F) (z : ℂ) : IsZeta μ (β.map (· * qs v z)) Φ (Pairs.twist (absPow z) c) fun s => F (s + z) := by
  obtain ⟨σ, a⟩ := far.1 h.2
  refine ⟨shift_mem h.1 z, far.2 ⟨σ - z.re, fun s hs => ?_⟩⟩
  have := a (s + z) (by rw [add_re]; linarith)
  rw [i_twist]
  refine ⟨this.1, this.2.trans ?_⟩
  simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp, residueCardPow_add_eq_mul, mul_assoc, mul_comm (qs v s)]
theorem equation_twist {π π' : Irr v n} {z : ℂ} (T : π.Twist π' (absPow z)) (h : π.Equation μ ψ β β' P) :
    π'.Equation μ ψ (β.map (· * qs v z)) (β'.map (· * qs v (-z))) fun s => P (s + z) := fun Φ hΦ c hc => by
  obtain ⟨c', hc', rfl⟩ := (Irr.Twist.mem_coeffs (χ := absHom z) T (continuous_absHom z)).1 hc
  obtain ⟨F, F', a, a', e⟩ := h Φ hΦ c' hc'
  refine ⟨_, fun s => F' (s + -z), twist a z, ?_, fun s => by rw [← e]; exact congrArg F' (by ring)⟩
  convert twist a' (-z) using 2 with g
  simp only [Pairs.twist, map_inv, absPow_neg]
  rfl
theorem quotients_le {C : Set (GLv v n → ℂ)} : quotients μ β C ≤ laurent v := Submodule.span_le.2 fun _ ⟨_, _, _, _, h⟩ => h.1
theorem mem_quotients {C : Set (GLv v n → ℂ)} (hΦ : Φ ∈ TsF (kv v) n) (hc : c ∈ C) (h : IsZeta μ β Φ c F) : F ∈ quotients μ β C := Submodule.subset_span ⟨Φ, hΦ, c, hc, h⟩
theorem quotients_more {C : Set (GLv v n → ℂ)} (h : F ∈ quotients μ β C) (β' : Multiset ℂ) : (fun s => eulerFactorPolynomial β' (qs v s)) * F ∈ quotients μ (β' + β) C := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨Φ, a, c, b, h⟩ := h; exact mem_quotients a b (more h β')
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
  | smul _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
theorem dual_subset {π π' : Irr v n} (h : π.IsContragredient π') : dualCoeffs π.ρ ⊆ coeffs π'.ρ := fun c hc => by
  obtain ⟨e, x, l, a, b, d⟩ := π.mem_coeffs.1 hc
  rw [← (Irr.dual_iff.1 h).coeffs_eq]
  refine ⟨⟨l, smooth_dual_iff.2 ⟨e, b⟩⟩, π.pairing x, smooth_dual_iff.2 ⟨e, fun κ k y => congrArg y.1 (a _ (Level.inv_mem k))⟩, funext fun g => ?_⟩
  exact (congrArg c (inv_inv g).symm).trans (congrFun d g⁻¹)
theorem coeffs_dual {π π' : Irr v n} (h : π.IsContragredient π') : coeffs π'.ρ = dualCoeffs π.ρ :=
  Set.Subset.antisymm (fun c hc => dual_subset h.symm (by simpa [dualCoeffs] using hc)) (dual_subset h)

variable [μ.IsAddHaarMeasure]
theorem move (hF : IsZeta μ β Φ c F) (h : GLv v n) (j : ℤ) (hj : ‖h.val.det‖ = q v ^ j) :
    IsZeta μ β (fun x => Φ (of.symm (of x * h.val))) (fun g => c (g * h)) fun s => qs v (((n : ℂ) - 1) / 2) ^ j * qs v s ^ j * F s :=
  ⟨Laurent.mul (Laurent.const_mul_zpow_mem_laurent _ j) hF.1, hF.2.mono fun s hs => by
    have hc := Quotient.change h hs.1
    beta_reduce
    rw [Quotient.i_move, integral_const_mul, hc.2, hs.2]
    refine ⟨hc.1.const_mul _, ?_⟩
    have q0 := one_pos.trans (EpsilonFactors₂.Loc.q1 v)
    have e : ((‖h.val.det‖⁻¹ ^ n : ℝ) : ℂ) = exp (-(n * (j * Real.log (q v)))) := by
      rw [hj, ← Real.exp_log (pow_pos (inv_pos.2 (zpow_pos q0 j)) n), Real.log_pow, Real.log_inv, Real.log_zpow, ofReal_exp]
      congr 1; simp
    have e' : qs v (((n : ℂ) - 1) / 2) ^ j * qs v s ^ j = exp (-(s - (n + 1) / 2) * Real.log ‖h.val.det‖) * exp (-(n * (j * Real.log (q v)))) := by
      rw [hj, Real.log_zpow, EpsilonFactors₂.Loc.residueCpow_eq_exp, EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_int_mul, ← exp_int_mul, ← exp_add, ← exp_add, ofReal_mul, ofReal_intCast]
      congr 1; ring
    simp only [e, e']; ring⟩
theorem ideal (π : Irr v n) {A : ℂ → ℂ} (hA : A ∈ laurent v) (h : F ∈ quotients μ β (coeffs π.ρ)) : A * F ∈ quotients μ β (coeffs π.ρ) := by
  induction hA using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | smul _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a
  | mem _ hA =>
    obtain ⟨j, rfl⟩ := hA
    obtain ⟨y, hy⟩ := Factor.det_onto (v := v) π.pos j
    induction h using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
    | mem F h =>
      obtain ⟨Φ, a, _, ⟨x, l, b, rfl⟩, h⟩ := h
      have := mem_quotients (C := coeffs π.ρ) (Factor.testFunction_mul_right a y) ⟨π.ρ y x, l, b, funext fun g => congrArg l (rep_mul g y x)⟩ (move h y j hy)
      rw [← Submodule.smul_mem_iff _ (zpow_ne_zero j (EpsilonFactors₂.Loc.residueCpow_ne_zero (v := v) (((n : ℂ) - 1) / 2)))]
      convert this using 1
      funext s; simp [mul_assoc]
omit [μ.IsAddHaarMeasure] in
theorem exists_unit (e : Level v) {x : Matrix (Fin n) (Fin n) (kv v)} (hx : ∀ a b, ‖(x - 1) a b‖ ≤ ‖e.1‖) : ∃ κ ∈ e.grp n, κ.val = x :=
  Proofs₂.CongruenceIndicator₂.exists_mem_congruenceSubgroup_val_eq (adelic_analysis_basis_statement K) v e.1 e.2.2 x hx
variable [AdeleTopologyProperties K]
theorem eul_mem (π : Irr v n) : (fun s => eulerFactorPolynomial β (qs v s)) ∈ quotients μ β (coeffs π.ρ) := by
  obtain ⟨x, x0⟩ := exists_ne (0 : π.V)
  obtain ⟨e, he⟩ := π.exists_level x
  obtain ⟨l, b, l1⟩ := π.exists_smooth_functional x0
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  have V : (ballVolume μ n ‖e.1‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (pow_pos (mul_pos (norm_pos_iff.2 e.2.1) (s_LocalZetaFunction_ballIndicatorTransform K v 0 μ D 1 0 0 ‹_› hD one_ne_zero).1) _).ne'
  have i s : integrand (BallIndicator v e.1 (of.symm 1)) (fun g => l (π.ρ g x)) s = BallIndicator v e.1 (of.symm 1) := funext fun y => by
    by_cases hy : ‖y - of.symm 1‖ ≤ ‖e.1‖
    · obtain ⟨κ, k, hv⟩ := exists_unit e (x := of y) fun a b => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).1 ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).1 hy a) b
      have u : IsUnit (of y) := hv ▸ κ.isUnit
      rw [integrand, ex0, dite_eq_left u, show u.unit = κ from Units.ext hv.symm, he κ k, l1, ← hv, Level.norm_det k]
      simp
    · simp only [integrand, BallIndicator, ite_eq_right hy]; simp
  have w := Fourier.vol (n := n) μ hD e.2.1 (of.symm 1)
  rw [← Submodule.smul_mem_iff _ V]
  refine mem_quotients (Factor.ball_indicator_mem_testFunction e.2.1 e.2.2) ⟨x, l, b, rfl⟩ ⟨Submodule.smul_mem _ _ (Laurent.euler β).1, .of_forall fun s => ?_⟩
  rw [i, w]
  exact ⟨.of_integral_ne_zero (w ▸ V), mul_comm _ _⟩
omit [μ.IsAddHaarMeasure] [AdeleTopologyProperties K] in
theorem fourier_eq (S : IsStandard μ ψ) : fourier μ ψ Φ = transform μ Φ := funext fun y => by simp only [fourier, transform, S.1]
theorem fourier_mem (S : IsStandard μ ψ) (h : Φ ∈ TsF (kv v) n) : fourier μ ψ Φ ∈ TsF (kv v) n := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨e⟩ := Level.nonempty v
  have a := s_LocalZetaFunction_St_fvT K v n μ Φ h
  let E : Mx n (kv v) ≃ₜ Mx n (kv v) :=
    { toFun y a b := -y b a, invFun y a b := -y b a, left_inv y := by simp, right_inv y := by simp, continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have : fourier μ ψ Φ = LocalMatrixFourierTransform₂ v μ Φ ∘ E := funext fun y => by
    rw [fourier_eq S, (s_fourier K v μ n D e.1 hD e.2.1 e.2.2).flat, ConjTransposeFourierTransform, conj_conj]; rfl
  rw [this]
  exact ⟨a.1.comp_continuous E.continuous, a.2.comp_homeomorph E⟩
theorem across (S : IsStandard μ ψ) {π : Irr v n} (E : π.Equation μ ψ β β' P) (h : F ∈ quotients μ β (coeffs π.ρ)) :
    (fun s => P (1 - s) * F (1 - s)) ∈ quotients μ β' (dualCoeffs π.ρ) := by
  induction h using Submodule.span_induction with
  | mem F h =>
    obtain ⟨Φ, a, c, b, h⟩ := h
    obtain ⟨_, F', d, d', e⟩ := E Φ a c b
    obtain rfl := unique h d
    convert mem_quotients (fourier_mem S a) (C := dualCoeffs π.ρ) (by simpa [dualCoeffs] using b) d' using 2 with s
    rw [← e, sub_sub_cancel]
  | zero => convert Submodule.zero_mem _ using 2; simp
  | add _ _ _ _ a b => convert add_mem a b using 2; simp [mul_add]
  | smul z _ _ a => convert Submodule.smul_mem _ z a using 2; simp [mul_left_comm]
end StandardLc

end GeneralLinearForms.LocalBijection
