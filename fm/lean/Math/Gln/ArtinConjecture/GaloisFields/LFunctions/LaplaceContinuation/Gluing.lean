import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.StripContinuation
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.a12_s3

theorem uniq {H : ℂ → ℂ} {a b : ℝ} {f₁ f₂ : ℂ → ℂ} (h1 : DifferentiableOn ℂ f₁ {u | -2 < u.re ∧ u.re < a})
    (h2 : DifferentiableOn ℂ f₂ {u | -2 < u.re ∧ u.re < b})
    (e1 : ∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → f₁ u = u * H u)
    (e2 : ∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → f₂ u = u * H u) :
    ∀ u : ℂ, -2 < u.re → u.re < a → u.re < b → f₁ u = f₂ u := by
  intro u hu ha hb
  by_cases hc : u.re < -1 / 2
  · exact (e1 u hu hc).trans (e2 u hu hc).symm
  replace hc : -1 / 2 ≤ u.re := not_lt.1 hc
  set c := min a b
  have hca : c ≤ a := min_le_left _ _
  have hcb : c ≤ b := min_le_right _ _
  have huc : u.re < c := lt_min ha hb
  have hS := strip_open (-2) c
  have d1 : DifferentiableOn ℂ f₁ {u : ℂ | -2 < u.re ∧ u.re < c} := h1.mono fun w hw => ⟨hw.1, lt_of_lt_of_le hw.2 hca⟩
  have d2 : DifferentiableOn ℂ f₂ {u : ℂ | -2 < u.re ∧ u.re < c} := h2.mono fun w hw => ⟨hw.1, lt_of_lt_of_le hw.2 hcb⟩
  have hV : IsOpen {w : ℂ | -2 < w.re ∧ w.re < -1 / 2} := strip_open _ _
  have hm : (-1 : ℂ) ∈ {w : ℂ | -2 < w.re ∧ w.re < -1 / 2} :=
    ⟨by simp only [Complex.neg_re, Complex.one_re]; norm_num, by simp only [Complex.neg_re, Complex.one_re]; norm_num⟩
  have hm' : (-1 : ℂ) ∈ {w : ℂ | -2 < w.re ∧ w.re < c} :=
    ⟨by simp only [Complex.neg_re, Complex.one_re]; norm_num, by simp only [Complex.neg_re, Complex.one_re]; linarith⟩
  have := (d1.analyticOnNhd hS).eqOn_of_preconnected_of_eventuallyEq (d2.analyticOnNhd hS) (strip_conn _ _) hm'
    (Filter.eventuallyEq_of_mem (hV.mem_nhds hm) fun w (hw : -2 < w.re ∧ w.re < -1 / 2) =>
      (e1 w hw.1 hw.2).trans (e2 w hw.1 hw.2).symm)
  exact this ⟨hu, huc⟩

theorem glue_holds : ∀ (M₀ : ℝ) (H : ℂ → ℂ), 0 < M₀ →
    (∀ M, M₀ < M → M < 2 * M₀ → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {u | -2 < u.re ∧ u.re < M} ∧
        ∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g u = u * H u) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {u | -2 < u.re ∧ u.re < 2 * M₀} ∧
      (∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g u = u * H u) ∧
      ∀ (M : ℝ) (g' : ℂ → ℂ), DifferentiableOn ℂ g' {u | -2 < u.re ∧ u.re < M} →
        (∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g' u = u * H u) →
        ∀ u : ℂ, -2 < u.re → u.re < M → u.re < 2 * M₀ → g' u = g u := by
  intro M₀ H hM₀ hex
  classical
  set Mf : ℂ → ℝ := fun u => (max u.re M₀ + 2 * M₀) / 2
  have hMf : ∀ u : ℂ, u.re < 2 * M₀ → M₀ < Mf u ∧ Mf u < 2 * M₀ ∧ u.re < Mf u := by
    intro u hu
    have h1 := le_max_left u.re M₀
    have h2 := le_max_right u.re M₀
    have h3 : max u.re M₀ < 2 * M₀ := max_lt hu (by linarith)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Mf] <;> linarith
  set gs : ℂ → ℂ → ℂ := fun u => if h : u.re < 2 * M₀ then (hex (Mf u) (hMf u h).1 (hMf u h).2.1).choose else fun _ => 0
  have gs_spec : ∀ u : ℂ, u.re < 2 * M₀ → DifferentiableOn ℂ (gs u) {w | -2 < w.re ∧ w.re < Mf u} ∧
      ∀ w : ℂ, -2 < w.re → w.re < -1 / 2 → gs u w = w * H w := by
    intro u hu
    simp only [gs, dif_pos hu]
    exact (hex (Mf u) (hMf u hu).1 (hMf u hu).2.1).choose_spec
  set g : ℂ → ℂ := fun u => gs u u
  have hloc : ∀ u : ℂ, -2 < u.re → u.re < 2 * M₀ → ∀ w : ℂ, -2 < w.re → w.re < Mf u → w.re < 2 * M₀ → g w = gs u w := by
    intro u hu hu' w hw hw1 hw2
    exact uniq (gs_spec w hw2).1 (gs_spec u hu').1 (gs_spec w hw2).2 (gs_spec u hu').2 w hw (hMf w hw2).2.2 hw1
  refine ⟨g, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hu1, hu2⟩ := hu
    have hN : {w : ℂ | -2 < w.re ∧ w.re < min (Mf u) (2 * M₀)} ∈ nhds u :=
      (strip_open _ _).mem_nhds ⟨hu1, lt_min (hMf u hu2).2.2 hu2⟩
    have heq : g =ᶠ[nhds u] gs u := Filter.eventuallyEq_of_mem hN fun w (hw : -2 < w.re ∧ w.re < min (Mf u) (2 * M₀)) =>
      hloc u hu1 hu2 w hw.1 (lt_of_lt_of_le hw.2 (min_le_left _ _)) (lt_of_lt_of_le hw.2 (min_le_right _ _))
    have hd : DifferentiableAt ℂ (gs u) u :=
      ((gs_spec u hu2).1 u ⟨hu1, (hMf u hu2).2.2⟩).differentiableAt ((strip_open _ _).mem_nhds ⟨hu1, (hMf u hu2).2.2⟩)
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
  · intro u h1 h2
    have hu2 : u.re < 2 * M₀ := by linarith
    exact (gs_spec u hu2).2 u h1 h2
  · intro M g' hg' he' u h1 h2 h3
    exact uniq hg' (gs_spec u h3).1 he' (gs_spec u h3).2 u h1 h2 (hMf u h3).2.2

end ArtinGaloisProofs.a12_s3
