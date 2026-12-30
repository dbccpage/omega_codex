import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.TraceMinima

set_option autoImplicit false
namespace AndrePinkZannierTheory.P
open SiegelZilberPink Matrix Den
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem den : AndrePinkZannierTheory.WeaklySpecialDensity := by
  intro g 𝔥 τ₀ hN₀
  have h9 := L9_holds g 𝔥 τ₀ hN₀
  have hs₀ : τ₀ ∈ siegel g := hN₀.1
  have hcont : ContinuousOn (cx (g := g)) (siegel g) := (L1_holds g).2.2.1
  have hsq : ∀ τ ∈ siegel g, cx τ * cx τ = -1 := fun τ hτ => ((L1_holds g).1 τ hτ).1
  have htr₀ : -(cx τ₀ * cx τ₀).trace = (2 * g : ℝ) := by
    rw [hsq τ₀ hs₀, Matrix.trace_neg, Matrix.trace_one]
    simp [two_mul]
  obtain ⟨V, hV, hCM⟩ := near (cx τ₀)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hV
  have hU₁ : cx ⁻¹' W₁ ∈ nhdsWithin τ₀ (siegel g) := hcont τ₀ hs₀ hW₁
  obtain ⟨U₁, hU₁n, hU₁s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU₁
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨K, B, hK, hB, h₀K, h₀B, hBK, hKU, hKint⟩ :=
    exists_compact_chart hN₀ (U ∩ U₁) (Filter.inter_mem hU hU₁n)
  have hKs : K ⊆ siegel g := fun x hx => (hKU hx).2.1
  have hf : ∀ M : Mat g ℝ, Continuous fun N : Mat g ℝ => -(M * N).trace := fun M =>
    (continuous_const.matrix_mul continuous_id).matrix_trace.neg
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ B, (2 * g : ℝ) + δ ≤ -(cx τ₀ * cx τ).trace := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨τb, hτb, hmin⟩ :=
        hB.exists_isMinOn h ((hf (cx τ₀)).comp_continuousOn (hcont.mono (hBK.trans hKs)))
      have hne : τb ≠ τ₀ := fun h => h₀B (h ▸ hτb)
      have hlt := TraceForm.two_mul_lt_neg_trace τ₀ τb hs₀ (hKs (hBK hτb)) hne
      refine ⟨-(cx τ₀ * cx τb).trace - 2 * g, by linarith, fun τ hτ => ?_⟩
      have := isMinOn_iff.1 hmin τ hτ
      simp only [Function.comp] at this
      linarith
  have hE := eventually_trace_close K hK hKs (cx τ₀) (δ / 2) (by linarith)
  obtain ⟨A, hA, hZ⟩ := (L5_holds g 𝔥 τ₀ hN₀).2.2.2.2.1
  obtain ⟨Z, eZ⟩ : ∃ Z, cx τ₀ = A + Z := ⟨_, (add_sub_cancel A _).symm⟩
  rw [sub_eq_of_eq_add' eZ] at hZ
  have zc : ∀ τ ∈ ws 𝔥 τ₀, cx τ * Z = Z * cx τ ∧ (Z * cx τ).trace = (Z * cx τ₀).trace := fun τ h => by
    obtain ⟨Y, eY⟩ : ∃ Y, cx τ = cx τ₀ + Y := ⟨_, (add_sub_cancel _ _).symm⟩
    have y := hZ _ h.2
    rw [sub_eq_of_eq_add' eY] at y
    rw [eY]
    exact ⟨by rw [eZ, add_mul, add_mul, mul_add, mul_add, (hZ A hA).1, y.1], by rw [mul_add, Matrix.trace_add, y.2, add_zero]⟩
  have hcl := ((L3_holds g).2.2 𝔥).2.2.2.2 hA
  rw [mem_closure_iff_nhds] at hcl
  obtain ⟨t', ⟨hE', hW₂'⟩, t, ht, rfl⟩ := hcl _ (((continuous_id.add continuous_const).tendsto' A _ eZ.symm) (Filter.inter_mem hE hW₂))
  replace hE' : ∀ τ ∈ K, |((toR t + Z) * cx τ).trace - (cx τ₀ * cx τ).trace| < δ / 2 := hE'
  replace hW₂' : toR t + Z ∈ W₂ := hW₂'
  obtain ⟨τ₁, hτ₁K, hmin⟩ :=
    hK.exists_isMinOn ⟨τ₀, h₀K⟩ ((hf (toR t + Z)).comp_continuousOn (hcont.mono hKs))
  have hmin' : ∀ τ ∈ K, -((toR t + Z) * cx τ₁).trace ≤ -((toR t + Z) * cx τ).trace := fun τ hτ => isMinOn_iff.1 hmin τ hτ
  have hτ₁B : τ₁ ∉ B := by
    intro hb
    have h1 := hmin' τ₀ h₀K
    have h2 := abs_lt.1 (hE' τ₁ hτ₁K)
    have h3 := abs_lt.1 (hE' τ₀ h₀K)
    have h4 := hδB τ₁ hb
    linarith [h2.1, h2.2, h3.1, h3.2]
  have hws₁ : τ₁ ∈ ws 𝔥 τ₀ := (hKU hτ₁K).2
  have hs₁ : τ₁ ∈ siegel g := hws₁.1
  obtain ⟨hN₁, hws_eq, -⟩ := h9.2.1 τ₁ hws₁
  have hloc : ∀ᶠ τ in nhdsWithin τ₁ (ws 𝔥 τ₁),
      -(toR t * cx τ₁).trace ≤ -(toR t * cx τ).trace := by
    rw [hws_eq]
    filter_upwards [hKint τ₁ ⟨hτ₁K, hτ₁B⟩] with τ hτ
    have := hmin' τ hτ
    rw [add_mul, add_mul, Matrix.trace_add, Matrix.trace_add, (zc τ (hKU hτ).2).2, (zc τ₁ hws₁).2] at this
    linarith
  have hcomm := commute_of_trace_eq_zero 𝔥 τ₁ t hN₁ ht
    (trace_mul_eq_zero_of_localMin 𝔥 τ₁ t hN₁ hloc)
  refine ⟨τ₁, (hKU hτ₁K).1.1, hws₁, t, ht, fun τ hτ => ⟨fun c => (L1_holds g).2.1 hτ.1 hs₁ ?_, fun e => by rw [e]; exact hcomm⟩⟩
  have cm := hCM (cx τ₁) (toR t + Z) (cx τ) (hsq τ₁ hs₁) (hW ⟨hU₁s ⟨(hKU hτ₁K).1.2, hs₁⟩, hW₂'⟩)
    (by rw [mul_add, add_mul, hcomm, (zc τ₁ hws₁).1]) (by rw [mul_add, add_mul, c, (zc τ hτ).1])
  refine sub_eq_zero.1 ((((L1_holds g).1 τ hτ.1).2.2.1.add ((L1_holds g).1 τ₁ hs₁).2.2.1).isUnit.mul_right_eq_zero.1 ?_)
  rw [qf, qf, ← neg_add, ← mul_add, neg_mul, mul_assoc, add_mul, mul_sub, mul_sub, hsq τ hτ.1, hsq τ₁ hs₁, cm, sub_add_sub_cancel, sub_self, mul_zero, neg_zero]
end AndrePinkZannierTheory.P
