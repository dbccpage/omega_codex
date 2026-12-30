import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.FibreRegularity

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem reduction_at_most_simple_pole_on_fibre [IsAlgClosed Ω] (C : Cv K Ω) (hF : B.IsFunField Ω C.F)
    {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
    {rp : C.CurvePlace₂ → C.CurvePlace₂} (hRj : C.IsCurveReductionAlong L0 s u rd rp) (P0 Q0 : C.CurvePlace₂) (τ : C.F) (hτFL : τ ∈ C.FunctionSubfieldOver L0)
    (ε : Ω) (hε : s.SpecializesTo₂ ε 0) (hτU : B.IsUnif P0 τ)
    (hσU : B.IsUnif Q0 (τ - algebraMap Ω C.F ε))
    (exists_place_above₆ : ∀ x, rp x = P0 → (x ≠ P0 → x.1.valuation τ = 1) ∧
      (x ≠ Q0 → x.1.valuation (τ - algebraMap Ω C.F ε) = 1))
    (f : C.F) (Df : C.Dv) (m : ℕ) (hDf : B.IsDivOf Ω C.F f Df)
    (hD : ∀ x, rp x = P0 → Df x = (if x = Q0 then (m : ℤ) else 0) - (if x = P0 then (m : ℤ) else 0))
    (hm : (m : Ω) ≠ 0) (c a : Ω) (hcw : c ∈ s.w) (hρc : s.ρ ⟨c, hcw⟩ ≠ 0) (ha : a ≠ 0) (h : u)
    (hf : f = algebraMap Ω C.F c + algebraMap Ω C.F a * (h : C.F)) :
    P0.1.valuation (rd h) ≤ P0.1.valuation τ ^ (-1 : ℤ) := by
  have hRj' := hRj
  obtain ⟨-, -, h3, h4, -, -, -, h8, -⟩ := hRj'
  set σ := τ - algebraMap Ω C.F ε with hσdef
  have hτ0 : τ ≠ 0 := fun h0 => B.Voc_unif_ne_zero P0 hτU (by rw [h0, map_zero])
  have hσ0 : σ ≠ 0 := fun h0 => B.Voc_unif_ne_zero Q0 hσU (by rw [h0, map_zero])
  have hreg := valuation_mul_pow_div_pow_eq_one_on_fibre C hF rp P0 Q0 τ σ f Df m hτU hσU exists_place_above₆ hDf hD
  set v := f * τ ^ m / σ ^ m with hvdef
  have hvσ : v * σ ^ m = f * τ ^ m := by rw [hvdef, div_mul_cancel₀ _ (pow_ne_zero _ hσ0)]
  have hZreg : ∀ d : Ω, ∀ x, rp x = P0 →
      (v - algebraMap Ω C.F c) * algebraMap Ω C.F d⁻¹ ∈ x.1 := by
    intro d x hx
    rw [← ValuationSubring.valuation_le_one_iff, map_mul]
    exact mul_le_one' ((Valuation.map_sub _ _ _).trans
      (max_le (hreg x hx).le (place_valuation_algebraMap_le_one₇ x c))) (place_valuation_algebraMap_le_one₇ x _)
  obtain ⟨hτu, hrdτ⟩ := h4 τ hτFL
  obtain ⟨hεw, hρε⟩ := hε
  obtain ⟨hεu, hrdε⟩ := h3 ε hεw
  obtain ⟨hcu, hrdc⟩ := h3 c hcw
  rw [hρε, map_zero] at hrdε
  obtain ⟨Su, hSu⟩ := exists_mul_sub_pow_eq_add_sq_mul (⟨τ, hτu⟩ : u) ⟨_, hεu⟩ m
  have hS : τ * σ ^ m = τ ^ (m + 1) - (m : C.F) * algebraMap Ω C.F ε * τ ^ m +
      (algebraMap Ω C.F ε) ^ 2 * (Su : C.F) := by
    have := congrArg Subtype.val hSu
    push_cast at this
    exact this
  have IDa : algebraMap Ω C.F a * (h : C.F) * τ ^ (m + 1) =
      (v - algebraMap Ω C.F c) * σ ^ m * τ + algebraMap Ω C.F c *
        (-((m : C.F) * algebraMap Ω C.F ε * τ ^ m) + (algebraMap Ω C.F ε) ^ 2 * (Su : C.F)) := by
    linear_combination (-(τ ^ (m + 1))) * hf + (-τ) * hvσ + (algebraMap Ω C.F c) * hS
  have hτ1 : u.valuation τ = 1 :=
    val_u hRj ⟨τ, hτu⟩ (by rw [hrdτ]; exact hτ0)
  have hσ1 : u.valuation σ = 1 := by
    have := val_u hRj ((⟨τ, hτu⟩ : u) - ⟨_, hεu⟩)
      (by rw [map_sub, hrdτ, hrdε, sub_zero]; exact hτ0)
    simpa using this
  have hti : τ⁻¹ * τ = 1 := inv_mul_cancel₀ hτ0
  have h1le : 1 ≤ P0.1.valuation τ ^ (-1 : ℤ) := by
    rw [zpow_neg, zpow_one]
    exact (one_le_inv₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero P0 hτU))).2 hτU.1.le
  by_cases hq : ε / a ∈ s.w
  · obtain ⟨hqu, hrdq⟩ := h3 _ hq
    have hZ : ((v - algebraMap Ω C.F c) * algebraMap Ω C.F a⁻¹) * σ ^ m * τ =
        (h : C.F) * τ ^ (m + 1) + algebraMap Ω C.F c * algebraMap Ω C.F (ε / a) *
          ((m : C.F) * τ ^ m - algebraMap Ω C.F ε * (Su : C.F)) := by
      have ha' : algebraMap Ω C.F a * algebraMap Ω C.F a⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ ha, map_one]
      rw [div_eq_mul_inv, map_mul]
      linear_combination (-(algebraMap Ω C.F a⁻¹)) * IDa + ((h : C.F) * τ ^ (m + 1)) * ha'
    have hZu : (v - algebraMap Ω C.F c) * algebraMap Ω C.F a⁻¹ ∈ u := by
      rw [← ValuationSubring.valuation_le_one_iff]
      have e := congrArg u.valuation hZ
      rw [map_mul, map_mul, map_pow, hσ1, hτ1, one_pow, mul_one, mul_one] at e
      rw [e]
      have hR : (h : C.F) * τ ^ (m + 1) + algebraMap Ω C.F c * algebraMap Ω C.F (ε / a) *
          ((m : C.F) * τ ^ m - algebraMap Ω C.F ε * (Su : C.F)) ∈ u :=
        add_mem (mul_mem h.2 (pow_mem hτu _)) (mul_mem (mul_mem hcu hqu)
          (sub_mem (mul_mem (natCast_mem u m) (pow_mem hτu _)) (mul_mem hεu Su.2)))
      exact (u.valuation_le_one_iff _).2 hR
    have hZeq : (⟨_, hZu⟩ : u) * ((⟨τ, hτu⟩ : u) - ⟨_, hεu⟩) ^ m * ⟨τ, hτu⟩ =
        h * (⟨τ, hτu⟩ : u) ^ (m + 1) + (⟨_, hcu⟩ : u) * ⟨_, hqu⟩ *
          ((m : u) * (⟨τ, hτu⟩ : u) ^ m - ⟨_, hεu⟩ * Su) := by
      apply Subtype.ext; push_cast; exact_mod_cast hZ
    have hrd := congrArg rd hZeq
    simp only [map_mul, map_sub, map_pow, map_add, map_natCast, hrdτ, hrdε, hrdc, hrdq,
      sub_zero, zero_mul] at hrd
    have hZP := (h8 ⟨_, hZu⟩ P0 (fun x hx => hZreg a x hx)).1
    have key : rd h = rd ⟨_, hZu⟩ - algebraMap Ω C.F (s.ρ ⟨c, hcw⟩) *
        algebraMap Ω C.F (s.ρ ⟨ε / a, hq⟩) * (m : C.F) * τ⁻¹ := by
      apply mul_right_cancel₀ (pow_ne_zero (m + 1) hτ0)
      linear_combination (-1 : C.F) * hrd + (algebraMap Ω C.F (s.ρ ⟨c, hcw⟩) *
        algebraMap Ω C.F (s.ρ ⟨ε / a, hq⟩) * (m : C.F) * τ ^ m) * hti
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · exact ((P0.1.valuation_le_one_iff _).2 hZP).trans h1le
    · rw [map_mul, zpow_neg, zpow_one, map_inv₀]
      refine mul_le_of_le_one_left' ?_
      rw [← map_natCast (algebraMap Ω C.F) m, map_mul, map_mul]
      exact mul_le_one' (mul_le_one' (place_valuation_algebraMap_le_one₇ _ _) (place_valuation_algebraMap_le_one₇ _ _))
        (place_valuation_algebraMap_le_one₇ _ _)
  · exfalso
    have hε0 : ε ≠ 0 := by
      rintro rfl; apply hq; rw [zero_div]; exact s.w.zero_mem
    have hq' : a / ε ∈ s.w := by
      rcases s.w.mem_or_inv_mem (ε / a) with h' | h'
      · exact absurd h' hq
      · rwa [inv_div] at h'
    have hρq' : s.ρ ⟨a / ε, hq'⟩ = 0 := specialization_eq_zero_of_inv_notMem s hq' (by rwa [inv_div])
    obtain ⟨hqu, hrdq⟩ := h3 _ hq'
    rw [hρq', map_zero] at hrdq
    have hZ : ((v - algebraMap Ω C.F c) * algebraMap Ω C.F ε⁻¹) * σ ^ m * τ =
        algebraMap Ω C.F (a / ε) * (h : C.F) * τ ^ (m + 1) + algebraMap Ω C.F c *
          ((m : C.F) * τ ^ m - algebraMap Ω C.F ε * (Su : C.F)) := by
      have he' : algebraMap Ω C.F ε * algebraMap Ω C.F ε⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hε0, map_one]
      rw [div_eq_mul_inv, map_mul]
      linear_combination (-(algebraMap Ω C.F ε⁻¹)) * IDa + (algebraMap Ω C.F c * (m : C.F) *
        τ ^ m - algebraMap Ω C.F c * algebraMap Ω C.F ε * (Su : C.F)) * he'
    have hZu : (v - algebraMap Ω C.F c) * algebraMap Ω C.F ε⁻¹ ∈ u := by
      rw [← ValuationSubring.valuation_le_one_iff]
      have e := congrArg u.valuation hZ
      rw [map_mul, map_mul, map_pow, hσ1, hτ1, one_pow, mul_one, mul_one] at e
      rw [e]
      have hR : algebraMap Ω C.F (a / ε) * (h : C.F) * τ ^ (m + 1) + algebraMap Ω C.F c *
          ((m : C.F) * τ ^ m - algebraMap Ω C.F ε * (Su : C.F)) ∈ u :=
        add_mem (mul_mem (mul_mem hqu h.2) (pow_mem hτu _)) (mul_mem hcu
          (sub_mem (mul_mem (natCast_mem u m) (pow_mem hτu _)) (mul_mem hεu Su.2)))
      exact (u.valuation_le_one_iff _).2 hR
    have hZeq : (⟨_, hZu⟩ : u) * ((⟨τ, hτu⟩ : u) - ⟨_, hεu⟩) ^ m * ⟨τ, hτu⟩ =
        (⟨_, hqu⟩ : u) * h * (⟨τ, hτu⟩ : u) ^ (m + 1) + (⟨_, hcu⟩ : u) *
          ((m : u) * (⟨τ, hτu⟩ : u) ^ m - ⟨_, hεu⟩ * Su) := by
      apply Subtype.ext; push_cast; exact_mod_cast hZ
    have hrd := congrArg rd hZeq
    simp only [map_mul, map_sub, map_pow, map_add, map_natCast, hrdτ, hrdε, hrdc, hrdq,
      sub_zero, zero_mul, zero_add] at hrd
    have hZP := (h8 ⟨_, hZu⟩ P0 (fun x hx => hZreg ε x hx)).1
    have key : rd ⟨_, hZu⟩ = algebraMap Ω C.F (s.ρ ⟨c, hcw⟩) * (m : C.F) * τ⁻¹ := by
      apply mul_right_cancel₀ (pow_ne_zero (m + 1) hτ0)
      linear_combination hrd - (algebraMap Ω C.F (s.ρ ⟨c, hcw⟩) * (m : C.F) * τ ^ m) * hti
    have hle := (P0.1.valuation_le_one_iff _).2 hZP
    rw [key, map_mul, map_inv₀] at hle
    have hκ : P0.1.valuation (algebraMap Ω C.F (s.ρ ⟨c, hcw⟩) * (m : C.F)) = 1 := by
      rw [← map_natCast (algebraMap Ω C.F) m, ← map_mul]
      exact place_valuation_algebraMap_eq_one₂₁ P0 (mul_ne_zero hρc hm)
    rw [hκ, one_mul, inv_le_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero P0 hτU))] at hle
    exact absurd hτU.1 (not_lt.2 hle)

end PadicSections.G.ThetaVarieties
