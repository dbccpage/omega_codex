import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SeriesEvaluation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Taylor
open Filter Topology MvPowerSeries MumfordTateTateForms.LG

variable {p : ℕ} [Fact p.Prime] {U : Filter ℕ} {c : ℂ_[p]}

abbrev Series (p : ℕ) [Fact p.Prime] := MvPowerSeries (Fin 1) ℂ_[p]

def limits (p : ℕ) [Fact p.Prime] (U : Filter ℕ) : Subring ((ℕ → Series p) × ℂ_[p]) where
  carrier := {f | (∀ j, constantCoeff (f.1 j) = f.2) ∧ ∀ δ, ∀ᶠ j in U, C δ * (f.1 j - C f.2) ∈ IntS p 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' {f} hf := ⟨by simp [hf.1], fun δ => (hf.2 δ).mono fun j h => by
    convert neg_mem h using 1
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, map_neg]
    ring⟩
  add_mem' {f g} hf hg := ⟨by simp [hf.1, hg.1], fun δ => by
    filter_upwards [hf.2 δ, hg.2 δ] with j h h'
    convert add_mem h h' using 1
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
    ring⟩
  mul_mem' {f g} hf hg := ⟨by simp [hf.1, hg.1], fun δ => by
    filter_upwards [hf.2 δ, hg.2 1, hf.2 (δ * g.2), hg.2 (δ * f.2)] with j h₁ h₂ h₃ h₄
    convert add_mem (mul_mem h₁ h₂) (add_mem h₃ h₄) using 1
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, map_one]
    ring⟩

def limit : limits p U →+* ℂ_[p] := (RingHom.snd _ _).comp (Subring.subtype _)

def term (j : ℕ) : limits p U →+* Series p :=
  (Pi.evalRingHom (fun _ => Series p) j).comp ((RingHom.fst _ _).comp (Subring.subtype _))

def constant (c : ℂ_[p]) : limits p U := ⟨(fun _ => C c, c), by simp, by simp⟩

@[simp] theorem limit_constant : limit (constant (U := U) c) = c := rfl

@[simp] theorem term_constant (j : ℕ) : term j (constant (U := U) c) = C c := rfl

theorem constantCoeff_eval (Q : Polynomial (limits p U)) (j : ℕ) (f : Series p) :
    constantCoeff ((Q.map (term j)).eval f) = (Q.map limit).eval (constantCoeff f) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
  exact congrArg (Polynomial.eval₂ · _ Q) (RingHom.ext fun g => g.2.1 j)

theorem eventually_term_mem (f : limits p U) (h : ‖limit f‖ ≤ 1) : ∀ᶠ j in U, term j f ∈ IntS p 1 :=
  (f.2.2 1).mono fun j hj => by
    rw [map_one, one_mul] at hj
    exact (sub_add_cancel (term j f) (C (limit f))) ▸ add_mem hj (C_mem_integralSeries h)

theorem eventually_norm_mul_le_one (c : ℂ_[p]) : ∀ᶠ ε in 𝓝 (0 : ℂ_[p]), ‖c * ε‖ ≤ 1 :=
  ((continuous_const.mul continuous_id).norm.tendsto' 0 0 (by simp)).eventually_le_const one_pos

theorem eventually_rescale_integral {q : Polynomial ℂ_[p]} (h : q.eval c = 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ_[p]), ∀ k,
      ‖(ε * q.derivative.eval c)⁻¹ * ((q.taylor c).coeff k * ε ^ k)‖ ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_norm_mul_le_one 1),
    nhdsWithin_le_nhds ((q.taylor c).support.eventually_all.2 fun k _ =>
      eventually_norm_mul_le_one ((q.taylor c).coeff k / q.derivative.eval c))] with ε h0 h1 hq k
  by_cases hk : (q.taylor c).coeff k = 0
  · simp [hk]
  obtain _ | _ | k := k
  · simp [h]
  · rw [Polynomial.taylor_coeff_one, pow_one, mul_comm ε, norm_mul, norm_inv]
    exact inv_mul_le_one
  convert (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (n := k) (norm_nonneg _) h1)).trans
    (hq _ (Polynomial.mem_support_iff.2 hk)) using 1
  rw [← norm_pow, ← norm_mul, mul_inv, pow_succ, pow_succ]
  have : ε ≠ 0 := h0
  congr 1
  field_simp

theorem mem_limits_of_simple_root {f : ℕ → Series p} (hf : ∀ j, constantCoeff (f j) = c)
    (Q : Polynomial (limits p U)) (hQ : ∀ j, (Q.map (term j)).eval (f j) = 0)
    (hc : (Q.map limit).derivative.eval c ≠ 0) : (f, c) ∈ limits p U := by
  refine ⟨hf, fun δ => ?_⟩
  have hroot : (Q.map limit).eval c = 0 := by rw [← hf 0, ← constantCoeff_eval Q 0, hQ, map_zero]
  obtain ⟨ε, hε, (h0 : ε ≠ 0), hδ⟩ := ((eventually_rescale_integral hroot).and
    (eventually_mem_nhdsWithin.and
      ((eventually_norm_mul_le_one δ).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨a, ha⟩ : ∃ a, a = (ε * (Q.map limit).derivative.eval c)⁻¹ := ⟨_, rfl⟩
  let R : Polynomial (limits p U) :=
    .C (constant a) * (Q.comp (.X + .C (constant c))).comp (.C (constant ε) * .X)
  have hR k : (R.map limit).coeff k = a * (((Q.map limit).taylor c).coeff k * ε ^ k) := by
    rw [← Polynomial.comp_C_mul_X_coeff, ← Polynomial.coeff_C_mul]
    congr 1
    simp [R, Polynomial.map_comp, Polynomial.taylor_apply]
  filter_upwards [R.support.eventually_all.2 fun k _ =>
    eventually_term_mem (R.coeff k) (by rw [← Polynomial.coeff_map, hR, ha]; exact hε k)] with j hj
  obtain ⟨g, hg0, hg⟩ : ∃ g : Series p, constantCoeff g = 0 ∧ C ε * g = f j - C c :=
    ⟨C ε⁻¹ * (f j - C c), by simp [hf], by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h0, map_one, one_mul]⟩
  rw [← hg, ← mul_assoc, ← map_mul]
  refine mul_mem (C_mem_integralSeries hδ) (hensel_int g (R.map (term j)) (fun k => ?_) ?_ (by simp [hg0]) ?_)
  · rw [Polynomial.coeff_map]
    by_cases hk : R.coeff k = 0
    · rw [hk, map_zero]; exact zero_mem _
    · exact hj k (Polynomial.mem_support_iff.2 hk)
  · simp [R, Polynomial.map_comp, hg, hQ]
  · rw [Polynomial.derivative_map, constantCoeff_eval, hg0, ← Polynomial.derivative_map,
      ← Polynomial.taylor_coeff_one, Polynomial.taylor_zero, hR, Polynomial.taylor_coeff_one, pow_one,
      ha, mul_comm ε, inv_mul_cancel₀ (mul_ne_zero hc h0), norm_one]

end MainClauses.AnabelianReciprocity.ProP.Index.Taylor
