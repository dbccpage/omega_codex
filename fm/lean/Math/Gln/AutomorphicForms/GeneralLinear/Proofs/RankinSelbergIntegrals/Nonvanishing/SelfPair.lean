import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Nonvanishing.LogarithmSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergNonvanishing₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.ResidueCardinalityPowerLemmas

variable {k : Type} [Field k] [NumberField k]

def Self (S : Finset (Pl k)) (a : Sys k) (H : ℂ → ℂ) : Prop := DifferentiableOn ℂ H {s | 0 < s.re} ∧ H 1 ≠ 0 ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (TT a a v) (qs v.1 s))⁻¹) (H s / (s - 1))

theorem half_open : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re

theorem analyticAt_conj_comp_conj (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (x : ℝ) (hx : (x : ℂ) ∈ U) :
    AnalyticAt ℂ (conj ∘ f ∘ conj) x := by
  have hV : IsOpen ((starRingEnd ℂ) ⁻¹' U) := hU.preimage continuous_conj
  have : DifferentiableOn ℂ (conj ∘ f ∘ conj) ((starRingEnd ℂ) ⁻¹' U) := fun s hs =>
    (differentiableAt_conj_conj_iff.2 (hf.differentiableAt (hU.mem_nhds hs))).differentiableWithinAt
  exact this.analyticAt (hV.mem_nhds (by simpa using hx))

theorem ne_zero_on_line_one (h1 : NumberFieldPlaces.St_q1) (hp : EulerProductPoles.PowerSumTensorRules) (hlog : St_log) (hlp : St_lp) (hpos : St_pos1) (S : Finset (Pl k)) (a b : Sys k)
    (n m : ℕ) (hn : 0 < n) (na : Nice S a n) (nb : Nice S b m) (hA : Cv S (TT a a)) (hB : Cv S (TT b b)) (Ha Hb : ℂ → ℂ)
    (sa : Self S a Ha) (sb : Self S b Hb) (K : ℂ → ℂ) (U : Set ℂ) (t : ℝ) (hU : IsOpen U) (dK : DifferentiableOn ℂ K U)
    (hray : ∀ x : ℝ, 0 < x → (x + t * I : ℂ) ∈ U) (hK : ∀ x : ℝ, 1 < x → K (x + t * I) = exp (Lam S (TT a b) (x + t * I))) :
    K (1 + t * I) ≠ 0 := by
  intro h0
  set U' : Set ℂ := (fun s : ℂ => s + t * I) ⁻¹' U with hU'
  have oU' : IsOpen U' := hU.preimage (continuous_id.add continuous_const)
  have mU' : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ U' := hray
  set K₁ : ℂ → ℂ := dslope (fun s => K (s + t * I)) 1 with hK₁
  have dK₁ : DifferentiableOn ℂ K₁ U' :=
    (differentiableOn_dslope (oU'.mem_nhds (by simpa using mU' 1 one_pos))).2
      (dK.comp (differentiable_id.add_const _).differentiableOn (fun s hs => hs))
  have vK₁ : ∀ x : ℝ, 1 < x → K₁ x = K (x + t * I) / (x - 1) := fun x hx => by
    have : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
    rw [hK₁, dslope_of_ne _ this, slope_def_field, h0, sub_zero]
  have nc := nice_twistedSum h1 S a b t n m na nb
  have cv := converges_tensor_combined h1 hp S a b t hA hB
  obtain ⟨x, hx0, hx⟩ := hlp k S (cc a b t) (n + m) (by omega) (fun v hv => ⟨(nc v hv).1, (nc v hv).2.1⟩)
  refine hx (hpos k S (cc a b t) (n + m) 1 0 1 (fun s => Ha s * Hb s * K₁ s * (conj ∘ K₁ ∘ conj) s)
    (fun v hv => ⟨(nc v hv).1.le, fun z hz => by rw [Real.rpow_one]; exact (nc v hv).2.2 z hz⟩) (fun y hy => ?_) (fun y hy => ?_) x hx0)
  · have hy' : (y : ℂ) ∈ {s : ℂ | 0 < s.re} := by simpa using hy
    exact (((sa.1.analyticAt (half_open.mem_nhds hy')).mul (sb.1.analyticAt (half_open.mem_nhds hy'))).mul
      (dK₁.analyticAt (oU'.mem_nhds (mU' y hy)))).mul (analyticAt_conj_comp_conj K₁ U' oU' dK₁ y (mU' y hy))
  · have hy' : 1 < (y : ℂ).re := by simpa using hy
    have eA := (Lam_prod hlog S _ hA y hy').unique (sa.2.2 y hy')
    have eB := (Lam_prod hlog S _ hB y hy').unique (sb.2.2 y hy')
    have := Lam_prod hlog S _ cv y hy'
    rw [logSeries_tensor_twistedSum_eq h1 hp S a b t hA hB y hy, exp_add, exp_add, exp_add, eA, eB, ← hK y hy, exp_conj, ← hK y hy] at this
    convert this using 1
    · rfl
    simp only [Function.comp, conj_ofReal, vK₁ y hy, map_div₀, map_sub, map_one]
    ring

end GeneralLinearForms.Proofs₂.RankinSelbergNonvanishing₂
