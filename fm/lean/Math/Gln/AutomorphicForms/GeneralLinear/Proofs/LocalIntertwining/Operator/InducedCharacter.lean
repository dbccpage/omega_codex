import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.TorusConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.TateIntegrals.ShellSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis

section
variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem one_lt_q : 1 < q v := by
  unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v

theorem norm_ex (Bs : AdeleComponentProperties k) {z : v.adicCompletion k} (hz : z ≠ 0) : ∃ e : ℤ, ‖z‖ = (q v : ℝ) ^ e := by
  by_contra h
  refine hz (GeneralLinearForms.Proofs₂.TateDiagonalIntegral.sh_union v z fun hm => h ?_)
  obtain ⟨e, he⟩ := Set.mem_iUnion.1 hm
  exact ⟨-e, (GeneralLinearForms.Proofs₂.TateDiagonalIntegral.sh_norm Bs).1 he⟩

theorem ball_meas (r : ℝ) : MeasurableSet {y : v.adicCompletion k | ‖y‖ ≤ r} := (isClosed_le continuous_norm continuous_const).measurableSet

theorem shift (Bs : AdeleComponentProperties k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : v.adicCompletion k → ℂ) (c : v.adicCompletion k) (r : ℝ) (hc : ‖c‖ ≤ r) :
    ∫ y in {y | ‖y‖ ≤ r}, f (y + c) ∂μ = ∫ y in {y | ‖y‖ ≤ r}, f y ∂μ := by
  rw [← integral_indicator (ball_meas r), ← integral_indicator (ball_meas r)]
  calc _ = ∫ y, Set.indicator {y | ‖y‖ ≤ r} f (y + c) ∂μ := by
        congr 1; funext y
        simp only [Set.indicator, Set.mem_ofPred_eq]
        refine if_congr ⟨fun h => ((Bs.nrm v y).2.2 c).2.trans (max_le h hc), fun h => ?_⟩ rfl rfl
        have := ((Bs.nrm v (y + c)).2.2 (-c)).2
        rw [add_neg_cancel_right, norm_neg] at this
        exact this.trans (max_le h hc)
    _ = _ := integral_add_right_eq_self _ c

theorem scale (μ : Measure (v.adicCompletion k)) (r : v.adicCompletion k) (hr : r ≠ 0) (hsc : μ.map (r * ·) = ENNReal.ofReal ‖r‖⁻¹ • μ) (f : v.adicCompletion k → ℂ) (ρ : ℝ) :
    ∫ y in {y | ‖y‖ ≤ ρ}, f (y * r) ∂μ = ((‖r‖⁻¹ : ℝ) : ℂ) * ∫ y in {y | ‖y‖ ≤ ρ * ‖r‖}, f y ∂μ := by
  have h1 : ∫ y, Set.indicator {y | ‖y‖ ≤ ρ * ‖r‖} f y ∂(μ.map (r * ·)) = ∫ y, Set.indicator {y | ‖y‖ ≤ ρ * ‖r‖} f (r * y) ∂μ :=
    (Homeomorph.mulLeft₀ r hr).measurableEmbedding.integral_map _
  rw [hsc, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h1
  rw [← integral_indicator (ball_meas _), ← integral_indicator (ball_meas _), ← Complex.real_smul, h1]
  congr 1; funext y
  simp only [Set.indicator, Set.mem_ofPred_eq, norm_mul, mul_comm y r]
  refine if_congr ?_ rfl rfl
  rw [mul_comm ‖r‖, mul_le_mul_iff_left₀ (norm_pos_iff.2 hr)]

theorem intg [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : v.adicCompletion k → ℂ) (hf : Continuous f) (r : ℝ) :
    IntegrableOn f {y | ‖y‖ ≤ r} μ := by
  have : {y : v.adicCompletion k | ‖y‖ ≤ r} = Metric.closedBall 0 r := by ext; simp
  rw [this]; exact hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)

theorem gd (A C : List ℂ) (a b : ℂ) (l : ℕ) : (A ++ a :: b :: C).getD l 1 = if l = A.length then a else if l = A.length + 1 then b else (A ++ b :: a :: C).getD l 1 := by
  induction A generalizing l with
  | nil =>
    match l with
    | 0 => simp
    | 1 => simp
    | l + 2 => simp
  | cons x A ih =>
    match l with
    | 0 => simp
    | l + 1 =>
      have := ih l
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.add_right_cancel_iff]
      exact this

theorem unramifiedCharacter_eq_zpow_of_norm (L : List ℂ) (l : ℕ) (t : (v.adicCompletion k)ˣ) (e : ℤ) (h : ‖t.val‖ = (q v : ℝ) ^ e) : IwahoriForms.chU v L l t = L.getD l 1 ^ (-e) := by
  have hl : Real.log (q v) ≠ 0 := (Real.log_pos one_lt_q).ne'
  unfold IwahoriForms.chU
  rw [h, Real.log_zpow]
  have : (-((e : ℝ) * Real.log (q v)) / Real.log (q v) : ℝ) = ((-e : ℤ) : ℝ) := by push_cast; field_simp
  rw [this, Complex.ofReal_intCast, Complex.cpow_intCast]

theorem unramifiedCharacter_congr_getD (L L' : List ℂ) (l l' : ℕ) (t : (v.adicCompletion k)ˣ) (h : L.getD l 1 = L'.getD l' 1) : IwahoriForms.chU v L l t = IwahoriForms.chU v L' l' t := by
  unfold IwahoriForms.chU; rw [h]

theorem prod_ite_two_points {n : ℕ} (ii jj : Fin n) (h : ii ≠ jj) (x y : ℂ) : ∏ l : Fin n, (if l = ii then x else if l = jj then y else 1) = x * y := by
  rw [Finset.prod_eq_mul ii jj h (fun c _ hc => by rw [if_neg hc.1, if_neg hc.2]) (by simp) (by simp), if_pos rfl, if_neg h.symm, if_pos rfl]

def ph (v : Pl k) (n : ℕ) (L : List ℂ) (l : ℕ) (t : (v.adicCompletion k)ˣ) : ℂ := IwahoriForms.chU v L l t * ((‖(t : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - l) : ℝ) : ℂ)

theorem prod_inducingCharacter_comp_swap {n : ℕ} (A C : List ℂ) (a b : ℂ) (ii jj : Fin n) (h1 : ii.val = A.length) (h2 : jj.val = A.length + 1) (τ : Fin n → (v.adicCompletion k)ˣ) :
    ∏ l : Fin n, ph v n (A ++ a :: b :: C) l ((τ ∘ Equiv.swap ii jj) l) = (∏ l : Fin n, ph v n (A ++ b :: a :: C) l (τ l)) * (((‖(τ ii).val‖⁻¹ * ‖(τ jj).val‖ : ℝ)) : ℂ) := by
  have hne : ii ≠ jj := fun e => by rw [e] at h1; omega
  have e1 := Equiv.prod_comp (Equiv.swap ii jj) (fun l => ph v n (A ++ a :: b :: C) (Equiv.swap ii jj l) (τ l))
  simp only [Equiv.swap_apply_self] at e1
  simp only [Function.comp]
  rw [e1, Complex.ofReal_mul, ← prod_ite_two_points ii jj hne (‖(τ ii).val‖⁻¹ : ℝ) (‖(τ jj).val‖ : ℝ), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hn : ∀ l, ‖(τ l).val‖ ≠ 0 := fun l => norm_ne_zero_iff.2 (τ l).ne_zero
  by_cases l1 : l = ii
  · subst l1
    rw [if_pos rfl, Equiv.swap_apply_left, ph, ph, unramifiedCharacter_congr_getD _ (A ++ b :: a :: C) _ l.val, h2, ← h1, mul_assoc, ← Complex.ofReal_mul]
    · congr 2
      have : ((n : ℝ) - 1) / 2 - ((l.val + 1 : ℕ) : ℝ) = ((n : ℝ) - 1) / 2 - l.val - 1 := by push_cast; ring
      rw [this, Real.rpow_sub_one (hn l), div_eq_mul_inv]
    · rw [gd, gd A C b a, h1, h2]; simp
  by_cases l2 : l = jj
  · subst l2
    rw [if_neg l1, if_pos rfl, Equiv.swap_apply_right, ph, ph, unramifiedCharacter_congr_getD _ (A ++ b :: a :: C) _ l.val, mul_assoc, ← Complex.ofReal_mul]
    · congr 2
      have : ((n : ℝ) - 1) / 2 - (l.val : ℝ) = ((n : ℝ) - 1) / 2 - ii.val - 1 := by rw [h2, h1]; push_cast; ring
      rw [this, Real.rpow_sub_one (hn l), div_mul_cancel₀ _ (hn l)]
    · rw [gd, gd A C b a, h1, h2]; simp
  · rw [if_neg l1, if_neg l2, mul_one, Equiv.swap_apply_of_ne_of_ne l1 l2, ph, ph, unramifiedCharacter_congr_getD _ (A ++ b :: a :: C) _ l.val]
    rw [gd, if_neg (fun e => l1 (Fin.ext (e.trans h1.symm))), if_neg (fun e => l2 (Fin.ext (e.trans h2.symm)))]

theorem prod_inducingCharacter_swap_parameters {n : ℕ} (A C : List ℂ) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (ii jj : Fin n) (h1 : ii.val = A.length) (h2 : jj.val = A.length + 1) (τ : Fin n → (v.adicCompletion k)ˣ)
    (e1 e2 : ℤ) (he1 : ‖(τ ii).val‖ = (q v : ℝ) ^ e1) (he2 : ‖(τ jj).val‖ = (q v : ℝ) ^ e2) :
    ∏ l : Fin n, ph v n (A ++ a :: b :: C) l (τ l) = (∏ l : Fin n, ph v n (A ++ b :: a :: C) l (τ l)) * (a / b) ^ (e2 - e1) := by
  have hne : ii ≠ jj := fun e => by rw [e] at h1; omega
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  rw [sub_eq_neg_add, zpow_add₀ hab, ← prod_ite_two_points ii jj hne ((a / b) ^ (-e1)) ((a / b) ^ e2), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases l1 : l = ii
  · subst l1
    rw [if_pos rfl, ph, ph, unramifiedCharacter_eq_zpow_of_norm _ _ _ e1 he1, unramifiedCharacter_eq_zpow_of_norm _ _ _ e1 he1, gd, gd A C b a, h1, if_pos rfl, if_pos rfl, div_zpow]
    have := zpow_ne_zero (-e1) hb
    field_simp
  by_cases l2 : l = jj
  · subst l2
    rw [if_neg l1, if_pos rfl, ph, ph, unramifiedCharacter_eq_zpow_of_norm _ _ _ e2 he2, unramifiedCharacter_eq_zpow_of_norm _ _ _ e2 he2, gd, gd A C b a, h2, if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl, div_zpow, _root_.zpow_neg, _root_.zpow_neg]
    have := zpow_ne_zero e2 hb
    have := zpow_ne_zero e2 ha
    field_simp
  · rw [if_neg l1, if_neg l2, mul_one, ph, ph, unramifiedCharacter_congr_getD _ (A ++ b :: a :: C) _ l.val]
    rw [gd, if_neg (fun e => l1 (Fin.ext (e.trans h1.symm))), if_neg (fun e => l2 (Fin.ext (e.trans h2.symm)))]
end

end GeneralLinearForms.Proofs₂.LocalIntertwiningEquivariance
