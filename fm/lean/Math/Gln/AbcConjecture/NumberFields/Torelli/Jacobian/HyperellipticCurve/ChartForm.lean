import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.ChartTransition

noncomputable section

namespace AbcNumberFields.Torelli.Abel.ChartForm

open Complex Set Filter Topology OnePoint AbcNumberFields.Torelli.Abel.OddHyperelliptic AbcNumberFields.Torelli.Abel.ChartTransition
  AbcNumberFields.Torelli.Abel.ChartAway AbcNumberFields.Torelli.Abel.ChartBranch

variable {g : ℕ} {r : ℂ}

structure HasForm (e : OpenPartialHomeomorph (Points g) ℂ) (Ω : ℂ → ℂ) : Prop where
  analyticAt : ∀ z ∈ e.target, AnalyticAt ℂ Ω z
  eq_deriv : ∀ z ∈ e.target, e.symm z ≠ ∞ → coordY (e.symm z) ≠ 0 →
    Ω z = deriv (fun v => coordX (e.symm v)) z / coordY (e.symm z)

theorem eq_mul_deriv_transition {e e' : OpenPartialHomeomorph (Points g) ℂ} {G G' : ℂ → ℂ → ℂ}
    (he : IsAlgebraic e G) (he' : IsAlgebraic e' G') {Ω Ω' : ℂ → ℂ} (hf : HasForm e Ω) (hf' : HasForm e' Ω')
    {z : ℂ} (hz : z ∈ e.target) (hz' : e.symm z ∈ e'.source) (hinf : e.symm z ≠ ∞)
    (hy : coordY (e.symm z) ≠ 0) :
    Ω z = Ω' (e' (e.symm z)) * deriv (fun v => e' (e.symm v)) z := by
  set T : ℂ → ℂ := fun v => e' (e.symm v) with hTdef
  have hT : AnalyticAt ℂ T z := analyticAt_transition he he' hz hz' hinf
  have hw : T z ∈ e'.target := e'.map_source hz'
  have hsymm : e'.symm (T z) = e.symm z := e'.left_inv hz'
  have hinf' : e'.symm (T z) ≠ ∞ := by rw [hsymm]; exact hinf
  have hc : ContinuousAt e.symm z := e.continuousAt_symm hz
  have h1 : ∀ᶠ v in 𝓝 z, e.symm v ∈ e'.source := hc.preimage_mem_nhds (e'.open_source.mem_nhds hz')
  have heq : (fun v => coordX (e.symm v)) =ᶠ[𝓝 z] (fun w => coordX (e'.symm w)) ∘ T := by
    filter_upwards [h1] with v hv
    simp only [Function.comp_apply, hTdef, e'.left_inv hv]
  have hX' : AnalyticAt ℂ (fun w => coordX (e'.symm w)) (T z) := he'.analyticAt_x _ hw hinf'
  have hderiv : deriv (fun v => coordX (e.symm v)) z =
      deriv (fun w => coordX (e'.symm w)) (T z) * deriv T z := by
    rw [heq.deriv_eq]
    exact deriv_comp z hX'.differentiableAt hT.differentiableAt
  have hy' : coordY (e'.symm (T z)) ≠ 0 := by rw [hsymm]; exact hy
  rw [hf.eq_deriv z hz hinf hy, hf'.eq_deriv _ hw hinf' hy', hderiv, hsymm]
  field_simp

theorem hasForm_chartAway {c : ℂ} (hc : c ≠ 0) : HasForm (chartAway g c hc) fun x => (branch g c x)⁻¹ where
  analyticAt z hz := (analyticAt_branch hc hz).inv (branch_ne_zero hc hz)
  eq_deriv z _ _ _ := by
    simp only [coordX_symm, coordY_symm, deriv_id'', one_div]

theorem form_chartAway_ne_zero {c : ℂ} (hc : c ≠ 0) {x : ℂ} (hx : x ∈ (chartAway g c hc).target) :
    (branch g c x)⁻¹ ≠ 0 :=
  inv_ne_zero (branch_ne_zero hc hx)

theorem deriv_branchX (hr : r ^ (2 * g + 1) = 1) {y : ℂ} (hy : y ∈ (chartBranch g r hr).target) :
    ((2 * g + 1 : ℕ) : ℂ) * branchX g r y ^ (2 * g) * deriv (branchX g r) y = 2 * y := by
  have hA : AnalyticAt ℂ (branchX g r) y := analyticAt_coordX_symm hr hy
  have h1 := hA.differentiableAt.hasDerivAt.pow (2 * g + 1)
  have h2 : HasDerivAt (fun v => branchX g r v ^ (2 * g + 1)) (2 * y) y := by
    have e : (fun v => branchX g r v ^ (2 * g + 1)) = fun v => 1 + v ^ 2 := funext (branchX_pow hr)
    rw [e]
    simpa using ((hasDerivAt_id y).pow 2).const_add 1
  have := h1.unique h2
  simpa [Nat.add_sub_cancel] using this

theorem hasForm_chartBranch (hr : r ^ (2 * g + 1) = 1) :
    HasForm (chartBranch g r hr) fun y => 2 / ((2 * g + 1 : ℕ) * branchX g r y ^ (2 * g)) where
  analyticAt z hz := by
    have hA : AnalyticAt ℂ (branchX g r) z := analyticAt_coordX_symm hr hz
    have h0 : branchX g r z ≠ 0 := coordX_symm_ne_zero hr hz
    refine analyticAt_const.div (analyticAt_const.mul (hA.pow _)) ?_
    exact mul_ne_zero (by exact_mod_cast (by omega : 2 * g + 1 ≠ 0)) (pow_ne_zero _ h0)
  eq_deriv z hz _ hy := by
    have h0 : branchX g r z ≠ 0 := coordX_symm_ne_zero hr hz
    have hd := deriv_branchX hr hz
    change 2 / ((2 * g + 1 : ℕ) * branchX g r z ^ (2 * g)) = deriv (branchX g r) z / z
    change z ≠ 0 at hy
    have hn : ((2 * g + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * g + 1 ≠ 0)
    field_simp
    linear_combination (-1 : ℂ) * hd

theorem form_chartBranch_ne_zero (hr : r ^ (2 * g + 1) = 1) {y : ℂ} (hy : y ∈ (chartBranch g r hr).target) :
    2 / ((2 * g + 1 : ℕ) * branchX g r y ^ (2 * g)) ≠ 0 := by
  have h0 : branchX g r y ≠ 0 := coordX_symm_ne_zero hr hy
  have hn : ((2 * g + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * g + 1 ≠ 0)
  exact div_ne_zero two_ne_zero (mul_ne_zero hn (pow_ne_zero _ h0))

end AbcNumberFields.Torelli.Abel.ChartForm
