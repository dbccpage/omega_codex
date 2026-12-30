import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FactorRegularityProof

theorem rect {f : ℂ → ℂ} {U : Set ℂ} {y b L R : ℝ} (hy : 0 ≤ y)
    (hU : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ y → w ∈ U) (hf : DifferentiableOn ℂ f U)
    (hL : ∀ x : ℝ, 0 ≤ x → x ≤ y → ‖f (x + L * I)‖ ≤ b) (hR : ∀ x : ℝ, 0 ≤ x → x ≤ y → ‖f (x + R * I)‖ ≤ b) :
    ‖∫ τ in L..R, (f (((0 : ℝ) : ℂ) + τ * I) - f ((y : ℂ) + τ * I))‖ ≤ 2 * y * b := by
  have hH : DifferentiableOn ℂ f (Set.uIcc (0 : ℝ) y ×ℂ Set.uIcc L R) := by
    refine hf.mono fun w hw => ?_
    have h := (Complex.mem_reProdIm.1 hw).1
    rw [Set.uIcc_of_le hy] at h
    exact hU w h.1 h.2
  have e := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨0, L⟩ ⟨y, R⟩ hH
  have hc : ∀ x : ℝ, 0 ≤ x → x ≤ y → IntervalIntegrable (fun τ : ℝ => f ((x : ℂ) + τ * I)) volume L R :=
    fun x h0 h1 => (hf.continuousOn.comp (by fun_prop) fun τ _ =>
      hU _ (by simpa using h0) (by simpa using h1)).intervalIntegrable
  rw [intervalIntegral.integral_sub (hc 0 le_rfl hy) (hc y hy le_rfl)]
  simp only [smul_eq_mul] at e
  set T0 := ∫ x in (0 : ℝ)..y, f (x + L * I)
  set T1 := ∫ x in (0 : ℝ)..y, f (x + R * I)
  set V0 := ∫ τ in L..R, f (((0 : ℝ) : ℂ) + τ * I)
  set V1 := ∫ τ in L..R, f ((y : ℂ) + τ * I)
  have e' : I * (V0 - V1) = T0 - T1 := by linear_combination -e
  have h : ‖V0 - V1‖ = ‖T0 - T1‖ := by rw [← e', norm_mul, norm_I, one_mul]
  have hb : ∀ {r : ℝ}, (∀ x : ℝ, 0 ≤ x → x ≤ y → ‖f (x + r * I)‖ ≤ b) →
      ‖∫ x in (0 : ℝ)..y, f (x + r * I)‖ ≤ b * y := fun {r} hr => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
      (f := fun x : ℝ => f (x + r * I)) (C := b) fun x hx => by
        rw [Set.uIoc_of_le hy] at hx; exact hr x hx.1.le hx.2
    simpa [abs_of_nonneg hy] using this
  rw [h]
  linarith [norm_sub_le T0 T1, hb hL, hb hR]

theorem shear : ArtinGalois.FactorConvergenceClaims.Shear := by
  intro m A lo hi F y b hy hb hA P box hint hdiff hbd
  obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image (fun a => hi a - lo a) hA
  rcases m with _ | k
  · exact a₀.elim0
  let ind : Fin (k + 1) → ℝ := fun a => if a ∈ A then 1 else 0
  let v : Fin k → ℝ := fun a => ind (a₀.succAbove a)
  let Ψ : ℝ × (Fin k → ℝ) → Fin (k + 1) → ℝ := fun z => z.1 • ind + Fin.insertNth (α := fun _ => ℝ) a₀ 0 z.2
  have hskew : MeasurePreserving (fun z : ℝ × (Fin k → ℝ) => (z.1, z.2 + z.1 • v))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun τ u => u + τ • v) (by fun_prop)
      (ae_of_all _ fun τ => (measurePreserving_add_right volume _).map_eq)
  have hΨ : MeasurePreserving Ψ (volume.prod volume) volume := by
    have h := ((volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) a₀).symm _).comp hskew
    have e : Ψ = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) a₀).symm ∘
        fun z : ℝ × (Fin k → ℝ) => (z.1, z.2 + z.1 • v) := by
      funext z a
      induction a using a₀.succAboveCases <;> simp [Ψ, v, ind, ha₀, add_comm]
    rw [e]
    exact h
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h0 : IntegrableOn (fun t => F (P t ((0 : ℝ) : ℂ))) box := hint 0 (Or.inl rfl)
  have hy' : IntegrableOn (fun t => F (P t (y : ℂ))) box := hint y (Or.inr rfl)
  let G : (Fin (k + 1) → ℝ) → ℂ := box.indicator fun t => F (P t ((0 : ℝ) : ℂ)) - F (P t (y : ℂ))
  have hG : Integrable G := (h0.sub hy').integrable_indicator hbox
  have e : (∫ t in box, F (P t 0)) - ∫ t in box, F (P t y) = ∫ u, ∫ τ, G (Ψ (τ, u)) := by
    rw [show (∫ t in box, F (P t 0)) = ∫ t in box, F (P t ((0 : ℝ) : ℂ)) by simp, ← integral_sub h0 hy',
      ← integral_indicator hbox]
    change ∫ t, G t = _
    rw [← integral_prod_symm (f := fun z => G (Ψ z)) (hΨ.integrable_comp_of_integrable hG)]
    have hm : AEStronglyMeasurable G (Measure.map Ψ (volume.prod volume)) := by
      rw [hΨ.map_eq]; exact hG.aestronglyMeasurable
    rw [← integral_map hΨ.measurable.aemeasurable hm, hΨ.map_eq]
  let p : Fin k → ℝ := fun a => lo (a₀.succAbove a) - v a * hi a₀
  let q : Fin k → ℝ := fun a => hi (a₀.succAbove a) - v a * lo a₀
  have exists_place_above₆ : ∀ u, ‖∫ τ, G (Ψ (τ, u))‖ ≤ (Set.Icc p q).indicator (fun _ => 2 * y * b) u := by
    intro u
    by_cases hne : ∃ τ, Ψ (τ, u) ∈ box
    swap
    · rw [show (fun τ => G (Ψ (τ, u))) = fun _ => 0 from
        funext fun τ => Set.indicator_of_notMem (fun h => hne ⟨τ, h⟩) _]
      simpa using Set.indicator_nonneg (fun _ _ => by positivity) u
    obtain ⟨τ₁, hτ₁⟩ := hne
    let s : Fin (k + 1) → ℝ := Fin.insertNth (α := fun _ => ℝ) a₀ 0 u
    have hu : u ∈ Set.Icc p q := by
      have h := fun a => hτ₁ a trivial
      have ha := h a₀
      simp [Ψ, ind, ha₀] at ha
      constructor <;> intro a <;> have := h (a₀.succAbove a) <;>
        by_cases hc : a₀.succAbove a ∈ A <;> simp [Ψ, ind, v, p, q, hc] at this ⊢ <;>
        linarith [this.1, this.2, ha.1, ha.2]
    rw [Set.indicator_of_mem hu]
    let L := A.sup' hA fun a => lo a - s a
    let R := A.inf' hA fun a => hi a - s a
    have hS : ∀ τ, Ψ (τ, u) ∈ box ↔ τ ∈ Set.Icc L R := by
      intro τ
      simp only [Set.mem_Icc, L, R, Finset.sup'_le_iff, Finset.le_inf'_iff]
      constructor
      · intro h
        constructor <;> intro a ha <;> have := h a trivial <;> simp [Ψ, ind, s, ha] at this ⊢ <;>
          linarith [this.1, this.2]
      · rintro ⟨h1, h2⟩ a -
        by_cases ha : a ∈ A
        · have := h1 a ha
          have := h2 a ha
          simp [Ψ, ind, s, ha] at *
          constructor <;> linarith
        · simpa [Ψ, ind, ha] using hτ₁ a trivial
    have hLR : L ≤ R := ((hS τ₁).1 hτ₁).1.trans ((hS τ₁).1 hτ₁).2
    have hP : ∀ (τ x : ℝ), P (Ψ (τ, u)) (x : ℂ) = P s ((x : ℂ) + τ * I) := by
      intro τ x
      funext a
      by_cases ha : a ∈ A <;> simp [P, Ψ, ind, s, ha]; ring
    have eG : (fun τ => G (Ψ (τ, u))) = (Set.Icc L R).indicator fun τ : ℝ =>
        F (P s (((0 : ℝ) : ℂ) + τ * I)) - F (P s ((y : ℂ) + τ * I)) := by
      funext τ
      by_cases h : τ ∈ Set.Icc L R
      · simp only [G, Set.indicator_of_mem h, Set.indicator_of_mem ((hS τ).2 h), hP]
      · simp only [G, Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hS τ).1 h)]
    rw [eG, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hLR]
    obtain ⟨U, -, hU, hUd⟩ := hdiff s
    refine rect (f := fun w => F (P s w)) hy hU hUd (fun x hx hxy => ?_) fun x hx hxy => ?_
    · obtain ⟨a, ha, hLa⟩ := A.exists_mem_eq_sup' hA fun a => lo a - s a
      rw [← hP]
      refine hbd _ ((hS L).2 ⟨le_rfl, hLR⟩) ⟨a, ha, Or.inl ?_⟩ x hx hxy
      simp [Ψ, ind, ha, L, hLa, s]
    · obtain ⟨a, ha, hRa⟩ := A.exists_mem_eq_inf' hA fun a => hi a - s a
      rw [← hP]
      refine hbd _ ((hS R).2 ⟨hLR, le_rfl⟩) ⟨a, ha, Or.inr ?_⟩ x hx hxy
      simp [Ψ, ind, ha, R, hRa, s]
  rw [e]
  refine (norm_integral_le_of_norm_le ?_ (ae_of_all _ exists_place_above₆)).trans ?_
  · exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by exact measure_Icc_lt_top.ne))
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod, Fin.prod_univ_succAbove _ a₀]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp)))
  refine Finset.prod_le_prod₀ (fun a _ => ENNReal.toReal_nonneg) fun a _ => ?_
  rw [ENNReal.toReal_ofReal']
  set l := hi (a₀.succAbove a) - lo (a₀.succAbove a) with hl
  have hl' : l ≤ |l| := le_abs_self l
  have hl0 : 0 ≤ |l| := abs_nonneg l
  refine max_le ?_ (by positivity)
  by_cases hc : a₀.succAbove a ∈ A
  · have := hmin _ hc
    simp [p, q, v, ind, hc]
    nlinarith
  · simp [p, q, v, ind, hc]
    nlinarith

end ArtinGaloisProofs.FactorRegularityProof
