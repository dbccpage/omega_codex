import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.CurveAtlas
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.ChartForm
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.FormInfinity

noncomputable section

namespace AbcNumberFields.Torelli.Abel.CurveForm

open Complex Set Filter Topology OnePoint AbcNumberFields.Torelli.Abel.OddHyperelliptic AbcNumberFields.Torelli.Abel.ChartTransition
  AbcNumberFields.Torelli.Abel.ChartAway AbcNumberFields.Torelli.Abel.ChartBranch AbcNumberFields.Torelli.Abel.ChartInfinity
  AbcNumberFields.Torelli.Abel.ChartForm AbcNumberFields.Torelli.Abel.FormInfinity AbcNumberFields.Torelli.Abel.CurveAtlas

variable {g : ℕ}

def coefOf (g : ℕ) : Points g → ℂ → ℂ :=
  OnePoint.rec (fun s => -2 * s ^ (2 * g - 2) / rootAtZero g s) fun p =>
    if p.1.2 = 0 then fun y => 2 / ((2 * g + 1 : ℕ) * branchX g p.1.1 y ^ (2 * g))
    else fun x => (branch g p.1.2 x)⁻¹

theorem coefOf_infty : coefOf g ∞ = fun s => -2 * s ^ (2 * g - 2) / rootAtZero g s := rfl

theorem coefOf_coe (p : affine g) : coefOf g (p : Points g) =
    if p.1.2 = 0 then fun y => 2 / ((2 * g + 1 : ℕ) * branchX g p.1.1 y ^ (2 * g))
    else fun x => (branch g p.1.2 x)⁻¹ := rfl

theorem hasForm_chartOf (hg : 1 ≤ g) (P : Points g) : HasForm (chartOf P) (coefOf g P) := by
  induction P using OnePoint.rec with
  | infty => rw [chartOf_infty, coefOf_infty]; exact hasForm_chartInfinity hg
  | coe p =>
    by_cases h : p.1.2 = 0
    · simp only [chartOf_coe, coefOf_coe, h, ↓reduceDIte, ↓reduceIte]; exact hasForm_chartBranch _
    · simp only [chartOf_coe, coefOf_coe, h, ↓reduceDIte, ↓reduceIte]; exact hasForm_chartAway h

theorem coefOf_ne_zero (p : affine g) {z : ℂ} (hz : z ∈ (chartOf (p : Points g)).target) :
    coefOf g p z ≠ 0 := by
  by_cases h : p.1.2 = 0
  · simp only [chartOf_coe, h, ↓reduceDIte] at hz
    simp only [coefOf_coe, h, ↓reduceIte]
    exact form_chartBranch_ne_zero _ hz
  · simp only [chartOf_coe, h, ↓reduceDIte] at hz
    simp only [coefOf_coe, h, ↓reduceIte]
    exact form_chartAway_ne_zero h hz

def form (g : ℕ) (Q : Points g) : ℂ := coefOf g Q (chartOf Q Q)

theorem symm_eq_of_degenerate (P : Points g) {z : ℂ} (hz : z ∈ (chartOf P).target)
    (h : (chartOf P).symm z = ∞ ∨ coordY ((chartOf P).symm z) = 0) : (chartOf P).symm z = P := by
  induction P using OnePoint.rec with
  | infty =>
    by_cases hinf : (chartOf (∞ : Points g)).symm z = ∞
    · exact hinf
    · have hy := (h.resolve_left hinf)
      rw [chartOf_infty] at hz hy hinf
      exact absurd hy (coordY_ne_zero_of_mem ((chartInfinity g).map_target hz) hinf).1
  | coe p =>
    by_cases hp : p.1.2 = 0
    · have hr := pow_eq_one_of_coordY p hp
      have h0 : (0 : ℂ) ^ 2 = p.1.1 ^ (2 * g + 1) - 1 := by rw [← hp]; exact eq_of_coord p
      simp only [chartOf_coe, hp, ↓reduceDIte] at hz h ⊢
      have hinf : (chartBranch g p.1.1 hr).symm z ≠ ∞ := OnePoint.coe_ne_infty _
      rw [eq_center_of_coordY_eq_zero hr h0 ((chartBranch g p.1.1 hr).map_target hz) (h.resolve_left hinf)]
      exact ((coe_eq_point p h0).mpr ⟨rfl, hp⟩).symm
    · simp only [chartOf_coe, hp, ↓reduceDIte] at hz h ⊢
      exfalso
      rcases h with h | h
      · exact OnePoint.coe_ne_infty _ h
      · exact branch_ne_zero hp hz h

theorem form_mul_deriv (hg : 1 ≤ g) (P : Points g) {z : ℂ} (hz : z ∈ (chartOf P).target) :
    form g ((chartOf P).symm z) * deriv (fun v => chartOf ((chartOf P).symm z) ((chartOf P).symm v)) z =
      coefOf g P z := by
  by_cases hdeg : (chartOf P).symm z = ∞ ∨ coordY ((chartOf P).symm z) = 0
  · have hQP : (chartOf P).symm z = P := symm_eq_of_degenerate P hz hdeg
    have hzP : chartOf P P = z := by
      have := (chartOf P).right_inv hz
      rwa [hQP] at this
    have hid : (fun v => chartOf P ((chartOf P).symm v)) =ᶠ[𝓝 z] id := by
      filter_upwards [(chartOf P).open_target.mem_nhds hz] with v hv using (chartOf P).right_inv hv
    rw [hQP, hid.deriv_eq, deriv_id, mul_one, form, hzP]
  · rw [not_or] at hdeg
    obtain ⟨G, hG⟩ := exists_isAlgebraic P
    obtain ⟨G', hG'⟩ := exists_isAlgebraic ((chartOf P).symm z)
    exact (eq_mul_deriv_transition hG hG' (hasForm_chartOf hg P) (hasForm_chartOf hg _) hz
      (mem_chartOf_source _) hdeg.1 hdeg.2).symm

theorem meromorphicOrderAt_coefOf (hg : 1 ≤ g) (P : Points g) :
    meromorphicOrderAt (coefOf g P) (chartOf P P) =
      ((Finsupp.single (∞ : Points g) (2 * (g : ℤ) - 2) P : ℤ) : WithTop ℤ) := by
  induction P using OnePoint.rec with
  | infty =>
    rw [Finsupp.single_eq_same, chartOf_infty, coefOf_infty, infty_mem_source.2,
      meromorphicOrderAt_form_infinity hg]
    congr 1
    push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * g)]
    ring
  | coe p =>
    rw [Finsupp.single_eq_of_ne (OnePoint.coe_ne_infty p)]
    have hz : chartOf (p : Points g) p ∈ (chartOf (p : Points g)).target :=
      (chartOf (p : Points g)).map_source (mem_chartOf_source _)
    have ha := (hasForm_chartOf hg (p : Points g)).analyticAt _ hz
    have h0 := (meromorphicOrderAt_eq_int_iff (n := 0) ha.meromorphicAt).mpr
      ⟨_, ha, coefOf_ne_zero p hz, Eventually.of_forall fun _ => by simp⟩
    simpa using h0

end AbcNumberFields.Torelli.Abel.CurveForm
