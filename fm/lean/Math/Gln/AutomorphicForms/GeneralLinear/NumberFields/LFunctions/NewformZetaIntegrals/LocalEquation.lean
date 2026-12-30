import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Newforms.NewformLocalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction
section
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {β : Multiset ℂ} {P Q : ℂ[X]}
def Sgn (v : Pl K) (f : Form K) (e : ℂ) : Prop := ∀ φ, InCuspidalClass f φ → ∀ g, φ (g * finitePlaceEmbedding v (-1)) = e * φ g
def eul' (v : Pl K) (β : Multiset ℂ) (X : ℂ) : ℂ := conj (eulerFactorPolynomial β (conj (1 / (q v * X))))
def Dif (d : Pl K → ℕ) : Prop := ∀ D, IsDif D → ∀ v, ‖pv v D.val‖ = q v ^ d v
def Poles (v : Pl K) (o : ℂ → ℤ) (β : Multiset ℂ) : Prop := ∀ z, (β.count z : ℤ) = if z ≠ 0 ∧ ‖z‖ ^ 2 < q v then o z else 0

theorem q1 (v : Pl K) : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
theorem q0 (v : Pl K) : (q v : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans (q1 v)).ne'
theorem residueCardCpow_eq_exp (s : ℂ) : qs v s = exp (Real.log (q v) * -s) := by rw [qs, cpow_def_of_ne_zero (q0 v), ofReal_log (one_pos.trans (q1 v)).le]
theorem residueCardCpow_ne_zero (s : ℂ) : qs v s ≠ 0 := residueCardCpow_eq_exp (v := v) s ▸ exp_ne_zero _
theorem residueCardCpow_conj (s : ℂ) : qs v (conj s) = conj (qs v s) := by rw [residueCardCpow_eq_exp, residueCardCpow_eq_exp, ← exp_conj, map_mul, conj_ofReal, map_neg]
theorem residueCardCpow_zpow (N : ℤ) (s : ℂ) : ((q v ^ N : ℝ) : ℂ) ^ (-s) = qs v s ^ N := by
  have := zpow_pos (one_pos.trans (q1 v)) N
  rw [residueCardCpow_eq_exp, ← exp_int_mul, cpow_def_of_ne_zero (ofReal_ne_zero.2 this.ne'), ← ofReal_log this.le, Real.log_zpow]
  congr 1; push_cast; ring
theorem conj_euler_residueCardCpow_reflect (s : ℂ) : conj (eulerFactorPolynomial β (qs v (1 - conj s))) = eul' v β (qs v s) := by
  have : qs v (1 - s) = 1 / (q v * qs v s) := by
    rw [eq_div_iff (mul_ne_zero (q0 v) (residueCardCpow_ne_zero s)), qs, qs, mul_left_comm, ← cpow_add _ _ (q0 v), show -(1 - s) + -s = -1 by ring, cpow_neg_one, mul_inv_cancel₀ (q0 v)]
  rw [eul', ← this, ← residueCardCpow_conj, map_sub, map_one]
theorem eul_conj (X : ℂ) : eulerFactorPolynomial (β.map conj) (conj X) = conj (eulerFactorPolynomial β X) := by simp [eulerFactorPolynomial, map_multiset_prod]
theorem eul'_eq (X : ℂ) : eul' v β X = eulerFactorPolynomial (β.map conj) ((q v : ℂ)⁻¹ * X⁻¹) := by rw [eul', ← eul_conj, conj_conj, one_div, mul_inv]
theorem eul_diff (β : Multiset ℂ) : Differentiable ℂ (eulerFactorPolynomial β) := by
  induction β using Multiset.induction_on with
  | empty => simp [show eulerFactorPolynomial 0 = fun _ => 1 from funext fun _ => by simp [eulerFactorPolynomial]]
  | cons z β ih => rw [show eulerFactorPolynomial (z ::ₘ β) = fun X => (1 - z * X) * eulerFactorPolynomial β X from funext fun _ => by simp [eulerFactorPolynomial]]; fun_prop
theorem eul_lim (β : Multiset ℂ) (t : ℂ) : Tendsto (fun X => eulerFactorPolynomial β (t * X⁻¹)) (Bornology.cobounded ℂ) (𝓝 1) := by
  simpa [eulerFactorPolynomial, Function.comp_def] using ((eul_diff β).continuous.tendsto _).comp ((tendsto_inv₀_cobounded (α := ℂ)).const_mul t)

def Rel (v : Pl K) (P Q : ℂ[X]) (β : Multiset ℂ) (j : ℤ) (C : ℂ) : Prop := ∀ X ≠ 0, P.eval X * eulerFactorPolynomial β X = C * X ^ j * Q.eval X * eul' v β X

theorem ext_residueCardCpow {A B : ℂ → ℂ} {σ : ℝ} (hA : ∀ X ≠ 0, DifferentiableAt ℂ A X) (hB : ∀ X ≠ 0, DifferentiableAt ℂ B X) (h : ∀ s : ℂ, σ < s.re → A (qs v s) = B (qs v s)) : ∀ X ≠ 0, A X = B X := fun X hX => by
  have d : Differentiable ℂ (qs v) := by rw [_root_.funext residueCardCpow_eq_exp]; fun_prop
  have e := AnalyticOnNhd.eq_of_eventuallyEq (f := A ∘ qs v) (g := B ∘ qs v) (z₀ := σ + 1)
    (analyticOnNhd_univ_iff_differentiable.2 fun s => (hA _ (residueCardCpow_ne_zero s)).comp s (d s)) (analyticOnNhd_univ_iff_differentiable.2 fun s => (hB _ (residueCardCpow_ne_zero s)).comp s (d s))
    (((isOpen_lt continuous_const continuous_re).eventually_mem (by simp)).mono h)
  have l : (Real.log (q v) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos (q1 v)).ne'
  have := congrFun e (-(log X / Real.log (q v)))
  rwa [Function.comp, Function.comp, residueCardCpow_eq_exp, neg_neg, mul_div_cancel₀ _ l, exp_log hX] at this

theorem far (v : Pl K) (hQ : Q ≠ 0) : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Q.eval (qs v s) ≠ 0 := by
  have : Tendsto (qs v) (comap re atTop) (𝓝[≠] 0) := by
    rw [_root_.funext residueCardCpow_eq_exp]
    refine tendsto_exp_comap_re_atBot_nhdsNE.comp (tendsto_comap_iff.2 ?_)
    simpa [Function.comp_def, -ofReal_log] using (tendsto_neg_atTop_atBot.comp (tendsto_comap (f := re))).const_mul_atBot (Real.log_pos (q1 v))
  obtain ⟨σ, h⟩ := eventually_atTop.1 (eventually_comap.1 ((this.mono_right (nhdsNE_le_cofinite 0)).eventually (eventually_eval_ne_zero_cofinite hQ)))
  exact ⟨σ, fun s hs => h _ hs.le s rfl⟩

theorem lead {c c' : ℂ} {j j' : ℤ} {F F' : ℂ → ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hF : Tendsto F (Bornology.cobounded ℂ) (𝓝 1)) (hF' : Tendsto F' (Bornology.cobounded ℂ) (𝓝 1))
    (hQ : Q ≠ 0) (h : ∀ X ≠ 0, Q.eval X * (c * X ^ j * F X) = Q.eval X * (c' * X ^ j' * F' X)) : j = j' ∧ c = c' := by
  have t : Tendsto (fun X : ℂ => X ^ (j - j')) (Bornology.cobounded ℂ) (𝓝 (c' * 1 / (c * 1))) := by
    refine ((hF'.const_mul c').div (hF.const_mul c) (by simpa)).congr' ?_
    filter_upwards [hF.eventually_ne one_ne_zero, Bornology.eventually_ne_cobounded 0, Bornology.le_cofinite ℂ (eventually_eval_ne_zero_cofinite hQ)] with X h1 h2 h3
    have := zpow_ne_zero j' h2
    rw [Pi.div_apply, zpow_sub₀ h2, div_eq_div_iff (mul_ne_zero hc h1) this]
    linear_combination -mul_left_cancel₀ h3 (h X h2)
  have t2 := t.comp (tendsto_mul_left_cobounded (two_ne_zero' ℂ))
  simp only [Function.comp_def, mul_zpow] at t2
  have e := left_eq_mul₀ (by simp [hc, hc']) |>.1 ((tendsto_nhds_unique t2 (t.const_mul _)).trans (mul_comm _ _))
  have e' : j - j' = 0 := zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num) (by simpa using congrArg norm e)
  simp only [e', zpow_zero, tendsto_const_nhds_iff, mul_one] at t
  exact ⟨by omega, by rw [eq_div_iff hc] at t; simpa using t⟩

theorem Rel.uniq {c c' : ℂ} {j j' : ℤ} (h : Rel v P Q β j c) (h' : Rel v P Q β j' c') (hc : c ≠ 0) (hc' : c' ≠ 0) (hQ : Q ≠ 0) : j = j' ∧ c = c' :=
  lead hc hc' (eul_lim (β.map conj) (q v : ℂ)⁻¹) (eul_lim _ _) hQ fun X hX => by rw [← eul'_eq]; linear_combination h' X hX - h X hX

theorem Rel.poles {c : ℂ} {j : ℤ} {o : ℂ → ℤ} (h : Rel v P Q β j c) (hP : P ≠ 0) (hβ : ∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ^ 2 < q v)
    (ho : ∀ z ≠ 0, o z = (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹) : Poles v o β := fun z => by
  split_ifs with hz
  swap
  · rw [Multiset.count_eq_zero.2 fun m => hz (hβ z m)]; rfl
  obtain ⟨γ, rfl⟩ : ∃ γ : Multiset ℂ, β = γ.map (·⁻¹) := ⟨β.map (·⁻¹), by simp⟩
  have g0 : ∀ w ∈ γ, w ≠ 0 := fun w m => by simpa using (hβ _ (Multiset.mem_map_of_mem _ m)).1
  have e : P * (γ.map fun r => X - C r).prod * (C (γ.map fun w => -w⁻¹).prod * X ^ (γ.card + (-j).toNat)) =
      Q * (((γ.map fun w : ℂ => conj (1 / (q v * w))).map fun r => X - C r).prod * (C c * X ^ j.toNat)) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun x hx => ?_)
    have ea : x ^ j * x ^ (-j).toNat = x ^ j.toNat := by rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx]; congr 1; omega
    have := h x hx
    rw [Proofs₂.SelbergMembership_loc.eulerFactor_map_inv_eq_prod_mul_eval γ g0, eul'] at this
    simp only [Set.mem_setOf_eq, eval_mul, eval_C, eval_pow, eval_X, ← Proofs₂.SelbergMembership_loc.conj_eulerFactor_map_inv_mul_pow γ _ x hx, ← ea, pow_add]
    linear_combination x ^ γ.card * x ^ (-j).toNat * this
  have n1 : ¬ (C (γ.map fun w => -w⁻¹).prod * X ^ (γ.card + (-j).toNat) : ℂ[X]).IsRoot z⁻¹ := by simpa [hz.1] using fun m => g0 0 m rfl
  have n0 := mul_ne_zero (mul_ne_zero hP (monic_multisetProd_X_sub_C γ).ne_zero) (mt (fun e0 => (congrArg (eval z⁻¹) e0).trans eval_zero) n1)
  have n2 := right_ne_zero_of_mul (e ▸ n0)
  have r := congrArg (rootMultiplicity z⁻¹) e
  rw [rootMultiplicity_mul n0, rootMultiplicity_mul (left_ne_zero_of_mul n0), rootMultiplicity_mul (p := Q) (e ▸ n0), rootMultiplicity_mul n2, rootMultiplicity_eq_zero n1,
    rootMultiplicity_eq_zero (p := C c * _) (by simpa [hz.1] using fun c0 => n2 (by simp [c0])), ← count_roots (Multiset.prod _), ← count_roots (Multiset.prod _),
    roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C, Multiset.count_eq_zero_of_notMem (s := γ.map _) fun m => ?_] at r
  · rw [ho z hz.1, ← inv_inv z, Multiset.count_map_eq_count' _ γ inv_injective, inv_inv]
    omega
  · obtain ⟨w, m, e⟩ := Multiset.mem_map.1 m
    have h1 := (hβ _ (Multiset.mem_map_of_mem _ m)).2
    have h2 : ‖z‖ * ‖w⁻¹‖ = q v := by
      have := congrArg (‖·⁻¹‖) e
      simp only [one_div, map_inv₀, inv_inv, norm_conj, norm_mul, norm_real, Real.norm_of_nonneg (one_pos.trans (q1 v)).le] at this
      rw [← this, norm_inv, mul_inv_cancel_right₀ (norm_ne_zero_iff.2 (g0 w m))]
    nlinarith [hz.2, sq_nonneg (‖z‖ - ‖w⁻¹‖)]

end
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {β : Multiset ℂ} {P Q : ℂ[X]} {μ : Measure (v.adicCompletion K)} [μ.IsAddHaarMeasure] {c : ℤ → ℂ} {N : ℤ} {w r e : ℂ}

def F4 (v : Pl K) (μ : Measure (v.adicCompletion K)) {n : ℕ} (Ψ : ℝ → Mx n (v.adicCompletion K) → ℂ) (φ : G K n → ℂ) (β : Multiset ℂ) (N : ℤ) (w r : ℂ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g, w * qs v s ^ N * eulerFactorPolynomial β (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (Ψ R) φ s g = r * eul' v β (qs v s) * φ g

section
variable {n : ℕ} {φ : G K n → ℂ}
theorem haar (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] : (muM μ n n).IsAddHaarMeasure := by
  have := (s_GodementJacquet_St_lcF K v).1
  have : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  exact Measure.pi.isAddHaarMeasure _

theorem zetaIntegral_comp_neg₂ (h : ∀ g, φ (g * finitePlaceEmbedding v (-1)) = e * φ g) (Ψ s g) : LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => Ψ (-x)) φ s g = e * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := haar (n := n) μ
  have := Measure.IsAddHaarMeasure.isNegInvariant_of_regular (muM μ n n)
  rw [LocalGodementJacquetZeta, LocalGodementJacquetZeta, ← integral_neg_eq_self, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have d : ‖(of (-x)).det‖ = ‖(of x).det‖ := by rw [← neg_of, det_neg]; simp
  simp only [neg_neg, d]
  by_cases u : IsUnit (of x)
  · have u' : IsUnit (of (-x)) := u.neg
    rw [dif_pos u, dif_pos u', show u'.unit = u.unit * -1 from Units.ext (by simp [neg_of]), map_mul, ← mul_assoc, h]; ring
  · rw [dif_neg u, dif_neg fun u' : IsUnit (of (-x)) => u ((IsUnit.neg_iff _).1 u')]; ring

theorem zetaIntegral_haar_scaling (μ μ' : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] (n : ℕ) :
    ∃ t > (0 : ℝ), ∀ Ψ (φ : G K n → ℂ) s g, LocalGodementJacquetZeta μ' (finitePlaceEmbedding v) Ψ φ s g = t * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := haar (n := n) μ
  have := haar (n := n) μ'
  refine ⟨_, NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (muM μ' n n) (muM μ n n)), fun Ψ φ s g => ?_⟩
  rw [LocalGodementJacquetZeta, LocalGodementJacquetZeta, ← real_smul, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← Measure.isAddLeftInvariant_eq_smul]
end

variable {f : Form K} {φ : G K f.n → ℂ} {d : Pl K → ℕ} {a : ℤ}
theorem f4_iff (hG : HasScalarZetaCoefficients v μ f c) (hR : Rep v f.n c P Q) (hφ : InCuspidalClass f φ) (hw : w ≠ 0) : F4 v μ (TruncatedTraceCharacter₂ v f.n) φ β N w r ↔ Rel v P Q β (-N) (r / w) := by
  obtain ⟨hQ, σ, hσ⟩ := hR
  have k : ∀ᶠ R : ℝ in atTop, ∀ s : ℂ, max σ ((f.n + 1) / 2) < s.re → ∀ g, Q.eval (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (TruncatedTraceCharacter₂ v f.n R) φ s g = P.eval (qs v s) * φ g :=
    (s_LocalZetaFunction_St_gs3 K v μ f c φ hG hφ).mono fun R h s hs g =>
      ((h s g (max_lt_iff.1 hs).2.le).mul_left _).unique (by simpa only [mul_assoc] using (hσ s (max_lt_iff.1 hs).1).mul_right (φ g))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨R, k, τ, h⟩ := (k.and h).exists
    obtain ⟨g, hg : φ g ≠ 0⟩ := Function.ne_iff.1 hφ.1.ne
    refine ext_residueCardCpow (v := v) (fun X _ => P.differentiableAt.mul (eul_diff β X)) (fun X hX => ?_) fun s (hs : max τ (max σ ((f.n + 1) / 2)) < _) => ?_
    · simp only [eul'_eq]
      exact (((differentiableAt_zpow.2 (.inl hX)).const_mul _).mul Q.differentiableAt).mul ((eul_diff _ _).comp X ((differentiableAt_inv hX).const_mul _))
    have := zpow_ne_zero N (residueCardCpow_ne_zero (v := v) s)
    rw [_root_.zpow_neg]
    field_simp
    apply mul_right_cancel₀ hg
    linear_combination Q.eval (qs v s) * h s (max_lt_iff.1 hs).1 g - w * qs v s ^ N * eulerFactorPolynomial β (qs v s) * k s (max_lt_iff.1 hs).2 g
  · obtain ⟨τ, hτ⟩ := far v hQ
    refine k.mono fun R k => ⟨max τ (max σ ((f.n + 1) / 2)), fun s hs g => mul_left_cancel₀ (hτ s (max_lt_iff.1 hs).1) ?_⟩
    have := zpow_ne_zero N (residueCardCpow_ne_zero (v := v) s)
    have h := h _ (residueCardCpow_ne_zero (v := v) s)
    rw [_root_.zpow_neg] at h
    field_simp at h
    linear_combination φ g * h + w * qs v s ^ N * eulerFactorPolynomial β (qs v s) * k s (max_lt_iff.1 hs).2 g

theorem e4_iff {D : (Ad K)ˣ} (hd : ‖pv v D.val‖ = q v ^ d v) : (∀ᶠ R : ℝ in atTop, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g, w * ((q v ^ a * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (-s) * eulerFactorPolynomial β (qs v s) *
    LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v f.n R (-x)) φ s g = r * conj (eulerFactorPolynomial β (qs v (1 - conj s))) * φ g) ↔ F4 v μ (fun R x => TruncatedTraceCharacter₂ v f.n R (-x)) φ β (a + f.n * d v) w r := by
  rw [hd, ← pow_mul', ← zpow_natCast, ← zpow_add₀ (one_pos.trans (q1 v)).ne']
  simp only [residueCardCpow_zpow, conj_euler_residueCardCpow_reflect, F4, Nat.cast_mul]

theorem neg_iff (hG : HasScalarZetaCoefficients v μ f c) (hR : Rep v f.n c P Q) (hφ : InCuspidalClass f φ) (hw : w ≠ 0) (he : Sgn v f e) :
    F4 v μ (fun R x => TruncatedTraceCharacter₂ v f.n R (-x)) φ β N w r ↔ Rel v P Q β (-N) (r * (e / w)) := by
  obtain ⟨g, hg : φ g ≠ 0⟩ := Function.ne_iff.1 hφ.1.ne
  have e2 : e * e = 1 := mul_right_cancel₀ hg (by rw [mul_assoc, ← he φ hφ, ← he φ hφ, mul_assoc, ← map_mul]; simp)
  have e0 := left_ne_zero_of_mul_eq_one e2
  rw [show r * (e / w) = r / (w * e) by field_simp; linear_combination r * e2, ← f4_iff hG hR hφ (mul_ne_zero hw e0)]
  simp only [F4, zetaIntegral_comp_neg₂ (he φ hφ), mul_assoc, mul_left_comm e]

theorem dif : ∃ d : Pl K → ℕ, Dif d ∧ ∀ᶠ v in cofinite, d v = 0 := by
  have B := adelic_analysis_basis_statement K
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  have : ∀ v, ∃ d : ℕ, ‖pv v D.val‖ = q v ^ d := fun v => by
    have h := ((B.nrm v (pv v D.val)).2.1 (-WithZero.log (Valued.v (pv v D.val)))).1 (by rw [neg_neg, WithZero.exp_log (by simpa using (D.isUnit.map (pv v)).ne_zero)])
    have l := hD.2.1 v
    rw [map_units_inv, norm_inv, h, ← _root_.zpow_neg, zpow_le_one_iff_right₀ (q1 v), neg_nonpos] at l
    exact ⟨_, by rw [h, ← zpow_natCast, Int.toNat_of_nonneg l]⟩
  choose d hd using this
  refine ⟨d, fun D' h v => hd v ▸ (Proofs₂.UnramifiedAdditiveCharacterProof.dif_le B v h hD).antisymm (Proofs₂.UnramifiedAdditiveCharacterProof.dif_le B v hD h), (B.ae D.val).mono fun v h => ?_⟩
  by_contra d0
  exact (one_lt_pow₀ (q1 v) d0).not_ge (hd v ▸ h)

theorem n0 (h : ‖w‖ = 1) : w ≠ 0 := norm_ne_zero_iff.1 (h ▸ one_ne_zero)

theorem neg_one : blockScalarDiagonal f.n (-1) = (-1 : GL (Fin f.n) (v.adicCompletion K)) := Units.ext (by simp [blockScalarDiagonal, ← diagonal_neg])

theorem sgn (v : Pl K) (hf : Eigen f) : ∃ e, e ^ 2 = 1 ∧ Sgn v f e := by
  obtain ⟨φ, hφ⟩ := s_LocalZetaFunction_eigenformClassNonempty K f hf
  obtain ⟨ω, -, hω⟩ := Base.au hf
  obtain ⟨y, hy⟩ : ∃ z, finitePlaceEmbedding v (blockScalarDiagonal f.n (-1) : GL (Fin f.n) (v.adicCompletion K)) = blockScalarDiagonal f.n z := Proofs₂.ScalarMatricesCentral.embedding_scalarMatrix _ _ _
  have he : Sgn v f (ω y) := fun ψ hψ g => by rw [← neg_one, hy, ← Proofs₂.FiniteTemperedness_ptF.scalar_mul_comm_gl₂, (hω ψ (.inr hψ)).2.2]
  obtain ⟨g, hg : φ g ≠ 0⟩ := Function.ne_iff.1 hφ.1.ne
  exact ⟨_, mul_right_cancel₀ hg (by rw [sq, mul_assoc, ← he φ hφ, ← he φ hφ, mul_assoc, ← map_mul]; simp), he⟩

end GeneralLinearForms.Newforms.NewformLocalEquation
