import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Dyadic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
open Matrix Filter MumfordTateTateForms MumfordTateTateForms.LG Comparison

variable {K₀ : IntermediateField ℚ ℂ} {n g p d e : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}
  {𝓖 : Filter (Fin g → ℂ)} {s : (Fin g → ℂ) → ℂ} {M : ℝ}

theorem eventually_ne_zero_of_norm (G : IsGoodFibre Φ ι r y Z)
    (h : ∀ᶠ u in 𝓖, ‖ι (s u)‖ = thetaNorm Φ ι y u ^ d) : ∀ᶠ u in 𝓖, s u ≠ 0 :=
  h.mono fun u hu h0 => (pow_pos (thetaNorm_pos G u) d).ne (by simpa [h0] using hu)

theorem IsGenericFilter.div_le_iff (h𝓖 : IsGenericFilter Φ ι y 𝓖) (G : IsGoodFibre Φ ι r y Z) :
    (∀ᶠ u in 𝓖, NormLE ι M (s u / form Φ r y none u ^ d)) ↔
      ∀ᶠ u in 𝓖, ‖ι (s u)‖ ≤ M * thetaNorm Φ ι y u ^ d :=
  eventually_congr <| (eventually_norm_form G h𝓖).mono fun u hu => by
    rw [NormLE, map_div₀, norm_div, map_pow, norm_pow, hu, div_le_iff₀ (pow_pos (thetaNorm_pos G u) d)]

theorem IsGenericFilter.heisenberg_le (h𝓖 : IsGenericFilter Φ ι y 𝓖) (G : IsGoodFibre Φ ι r y Z)
    (h : ∀ᶠ u in 𝓖, ‖ι (s u)‖ ≤ M * thetaNorm Φ ι y u ^ d) {t} (ht : IsDyadic t) :
    ∀ᶠ u in 𝓖, NormLE ι M (heisenberg Φ y d t s u / form Φ r y none u ^ d) := by
  refine (h𝓖.div_le_iff G).2 (((h𝓖.tendsto_add (Φ.P y *ᵥ t)).eventually h).mono fun u hu => ?_)
  rw [← ht.norm_psi G, norm_psi_eq, heisenberg_apply, map_mul, norm_mul, map_pow, norm_pow, mul_pow,
    mul_left_comm]
  gcongr

theorem norm_dimension (G : IsGoodFibre Φ ι r y Z) (j : ℕ) : ‖ι ((16 * (2 ^ j : ℕ)) ^ g)‖ = 1 := by
  rw [show (16 : ℂ) = 2 ^ 4 by norm_num]
  simp [norm_two G]

theorem maximumPrinciple (hS : SchurRelation p) : MaximumPrinciple p := by
  intro K₀ n g Φ ι' r y Z G 𝓖 j M h𝓖 s hs h
  have S := hS _ _ _ Φ ι' r y Z G (2 ^ j) (by positivity) s hs _ (pow_mem_theta (form_mem_theta G none) _)
  generalize (ι' : ℂ →+* ℂ_[p]) = ι at *
  have := h𝓖.neBot
  have ht (m : Fin (g + g) → Fin (16 * 2 ^ j)) := isDyadic_rationalVector j (LevelRing.iz m)
  obtain ⟨u, h0, hu⟩ :=
    ((eventually_form_ne_zero G h𝓖).and (eventually_all.2 fun m => h𝓖.heisenberg_le G h (ht m))).exists
  have hM := (hu fun _ => ⟨0, by positivity⟩).nonneg
  obtain ⟨c, hc, rfl⟩ : ∃ c : (Fin (g + g) → Fin (16 * 2 ^ j)) → ℂ, (∀ m, NormLE ι M (c m)) ∧ s =
      fun v => ∑ m, c m * heisenberg Φ y 1 (-rq (4 * 2 ^ j) (LevelRing.iz m)) (form Φ r y none) v ^ 2 ^ j := by
    refine ⟨_, fun m => (hu m).div (norm_dimension G j), funext fun v => ?_⟩
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [eq_div_iff (by simp), eq_div_iff (pow_ne_zero _ h0)]
    have := S u v
    simp only [heisenberg_apply, pow_one, mul_pow] at this ⊢
    linear_combination -this
  have hd (t) := differentiable_heisenberg (Φ := Φ) (y := y) (d := 1) (form_mem_theta G none).1 t
  refine ⟨NormLE.sum hM fun m => ((((ht m).neg.form_le G none).pow _).mul (hc m)).of_eq (mul_comm _ _),
    fun k => ?_⟩
  rw [pd, fderiv_combination fun m => (hd _).fun_pow _]
  refine NormLE.sum hM fun m => (((((NormLE.natCast (2 ^ j)).mul (((ht m).neg.form_le G none).pow
    (2 ^ j - 1))).mul ((ht m).neg.normLE_partialDeriv_heisenberg_form G none k))).mul (hc m)).of_eq ?_
  rw [((hd _ 0).hasFDerivAt.pow _).fderiv, mul_comm (c m)]
  simp [pd]

end MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
