import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.OrbitsAndPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices.Sc
open AbcFoundations HCone MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {g : ℕ}

theorem exists_places_mul_mem_and_tendsto_zero_frames [NumberField K] (hI : Complex.I ∈ K) {Δ : PolarisedTorusThetaData K g} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier (g + g) j}
    {s : ℕ} {gap : ℝ} (E : Big Δ Cr s gap) (H : ℕ → Subgroup (ℂ ≃ₐ[K] ℂ)) (hH : ∀ i, (H i).index ≠ 0) (γ₀ : ℂ ≃ₐ[K] ℂ)
    (et r : ℕ → ℝ) (h3 : ∀ i, E.S.H₀ i ≤ et i) (h4 : ∀ i, 1 ≤ r i)
    (h5 : Tendsto (fun i => (H i).index * et i / r i) E.S.U (𝓝 0)) :
    ∃ O : E.Eye, O.V.s.r = r ∧ O.V.s.et = et ∧ (∀ i p, O.γ i p * γ₀ ∈ H i) ∧
      O.V.s.NormalizedTendsto (fun i => et i * card ((E.S.G i × E.S.σ i) × B (E.S.L i))) 0 := by
  choose P fP σ γ p1 p2 p3 p4 p5 using fun i =>
    places hI (E.dat i).ι (E.dat i).κ (E.dat i).ι_κ (E.dat i).ext (H i) (hH i) γ₀
  obtain ⟨V, v1, v2, v3, v4⟩ := sight E.S.reg P σ p1 (fun i => Module.finrank ℚ K * (H i).index) et r p4
    (fun i => by exact_mod_cast p5 i) h3 h4 (by
      simpa only [mul_zero, mul_div_assoc, mul_assoc] using h5.const_mul (Module.finrank ℚ K : ℝ))
  choose q hq using v3
  have u : ∀ i δ, IsUnit (Aff.lin (C := E.S.C i) (Cr.θ _ (Δ.rho (E.S.N i) δ)ᵀ)) := fun i δ =>
    (((isUnit_transpose _).2 ((Group.isUnit δ).map (rhoH Δ _))).map _).map _
  have uo : (Cr.θ ℂ (Om' Δ)).det ≠ 0 := ((isUnit_iff_isUnit_det _).1
    (((isUnit_transpose _).2 (isUnit_nonsing_inv_iff.2 E.unit)).map (Cr.θ ℂ))).ne_zero
  have d : (Cr.θ ℂ (Om' Δ) * diagonal (Function.update 1 (Cr.sp 0) (Cr.θ ℂ (Om' Δ)).det⁻¹)).det = 1 := by
    rw [det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp [uo]
  have ua := (isUnit_iff_isUnit_det _).2 (d ▸ isUnit_one : IsUnit (det _))
  exact ⟨{ V := V, et := fun i => by rw [v2]; exact h3 i, γ := fun i p => γ i (q i p),
           σ_eq := fun i p x => by rw [hq]; exact p2 _ _ _, k := fun i p => (u i _).unit, k_eq := fun _ _ => rfl,
           a := ua.unit, a_det := d, a_eq := ⟨_, rfl⟩ }, v1, v2, fun i p => p3 _ _, v4⟩

theorem card_aff (R C : Type) [Fintype R] [DecidableEq R] [Fintype C] (N : ℕ) [NeZero N] :
    card (Aff R C (ZMod N))ˣ ≤ N ^ (card R * (card R + card C)) := by
  classical
  have := card_le_of_injective (fun h : (Aff R C (ZMod N))ˣ => fun (r : R) => Sum.elim (h.1.a r) (h.1.b r)) fun a b e =>
    Units.ext (Aff.ext (funext fun r => funext fun x => congrFun (congrFun e r) (.inl x))
      (funext fun r => funext fun x => congrFun (congrFun e r) (.inr x)))
  rwa [card_fun, card_fun, ZMod.card, card_sum, ← pow_mul, mul_comm] at this

theorem log_card (hT : MonomialMatrixTauStatement) (R Kd : Type) [Fintype R] [DecidableEq R] [Fintype Kd] (C : ℝ) : ∃ c : ℝ, |C| ≤ c ∧
    ∀ (N J T : ℕ) [NeZero N] (L : Type) [Field L] [NumberField L] (w : ℝ), 1 ≤ w → T + 1 ≤ N → J ≤ w → Real.log N ≤ w →
    Real.log (card (B L)) ≤ C * Real.log N → Real.log (2 * card (((Aff R (Kd × Fin J) (ZMod N))ˣ ×
      Mon (R × (Kd × Fin J ⊕ Fin J)) T) × B L) + 2) ≤ c * w ^ 2 := by
  refine ⟨|C| + (3 + card R * (card R + card Kd) + card R * (card Kd + 1)), le_add_of_nonneg_right (by positivity),
    fun N J T _ L _ _ w w1 hT' hJ hN hB => ?_⟩
  have a := card_aff R (Kd × Fin J) N
  have b := ((hT.2 (R × (Kd × Fin J ⊕ Fin J)) T).card_le.1).trans (Nat.pow_le_pow_left hT' _)
  have a0 : 0 < card (Aff R (Kd × Fin J) (ZMod N))ˣ := card_pos
  have b0 : 0 < card (Mon (R × (Kd × Fin J ⊕ Fin J)) T) := card_pos
  have c0 : 0 < card (B L) := by rw [card_B]; exact Module.finrank_pos
  rw [card_prod, card_prod]
  simp only [card_prod, card_sum, card_fin] at a b
  generalize card (Aff R (Kd × Fin J) (ZMod N))ˣ = x at *
  generalize card (Mon (R × (Kd × Fin J ⊕ Fin J)) T) = y at *
  generalize card (B L) = z at *
  have l0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have la := Real.log_le_log (by exact_mod_cast a0) (show (x : ℝ) ≤ (N : ℝ) ^ _ by exact_mod_cast a)
  have lb := Real.log_le_log (by exact_mod_cast b0) (show (y : ℝ) ≤ (N : ℝ) ^ _ by exact_mod_cast b)
  rw [Real.log_pow] at la lb
  push_cast at la lb ⊢
  have m : (1 : ℝ) ≤ x * y * z := by exact_mod_cast Nat.mul_pos (Nat.mul_pos a0 b0) c0
  have l1 : Real.log (2 * (x * y * z) + 2) ≤ Real.log 4 + (Real.log x + Real.log y + Real.log z) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have l4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have w2 : w ≤ w ^ 2 := by nlinarith
  have t1 : (card R : ℝ) * (card R + card Kd * J) * Real.log N ≤ card R * (card R * w + card Kd * w) * w := by
    gcongr; exact le_mul_of_one_le_right (by positivity) w1
  have t2 : (card R : ℝ) * (card Kd * J + J) * Real.log N ≤ card R * (card Kd * w + w) * w := by gcongr
  have t3 : C * Real.log N ≤ |C| * w ^ 2 := mul_le_mul (le_abs_self C) (hN.trans w2) l0 (abs_nonneg C)
  nlinarith

theorem good_of {n N : ℕ} {J : Type} [Fintype J] {j : J → ℕ} (Cr : Carrier n j) (x Z : Idx n j → ZMod N) :
    Function.extend Cr.top x 0 ⬝ᵥ Function.extend Cr.top Z 0 = ∑ a, x a * Z a := by
  classical
  rw [dotProduct]
  refine (Fintype.sum_of_injective Cr.top Cr.top.injective _ _ (fun r hr => ?_) fun a => ?_).symm
  · rw [Function.extend_apply' _ _ _ hr]; simp
  · rw [Cr.top.injective.extend_apply, Cr.top.injective.extend_apply]

theorem ev_poly {l : ℕ} (hl : 2 ≤ l) (A : ℝ) (k : ℕ) : ∀ᶠ i : ℕ in atTop, A * (i : ℝ) ^ k ≤ (l : ℝ) ^ i := by
  have h1 : (1 : ℝ) < l := by exact_mod_cast hl
  have := (tendsto_pow_const_div_const_pow_of_one_lt k h1).const_mul A
  rw [mul_zero] at this
  filter_upwards [this.eventually_le_const zero_lt_one] with i hi
  rwa [← mul_div_assoc, div_le_one (by positivity)] at hi

end HeightLimitLattices.Sc
