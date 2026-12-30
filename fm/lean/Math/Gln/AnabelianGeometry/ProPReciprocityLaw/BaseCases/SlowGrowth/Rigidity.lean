import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Maximum

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
open Matrix Filter MumfordTateTateForms MumfordTateTateForms.LG Comparison

variable {K₀ : IntermediateField ℚ ℂ} {n g p d e : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}
  {𝓖 : Filter (Fin g → ℂ)} {P Q : (Fin g → ℂ) → ℂ} {M : ℝ} {a : Fin g → ℂ}

theorem secondKind_period (G : IsGoodFibre Φ ι r y Z) (hP : P ∈ LevelRing.Th Φ y e) (hQ : Q ∈ LevelRing.Th Φ y e)
    (m) {u} (h0 : form Φ r y none u ≠ 0) : secondKind Φ r y a P Q u =
      secondKind Φ r y a P Q (Φ.P y *ᵥ zc (4 • m) + u) - (Φ.η y *ᵥ zc (4 • m)) ⬝ᵥ a := by
  have hϑ := form_mem_theta G none
  have h1 := right_ne_zero_of_mul (theta_period hϑ m u ▸ h0)
  rw [secondKind, secondKind, fderiv_period hϑ m u, ← theta_period hϑ m u, ← theta_period hP m u,
    ← theta_period hQ m u]
  simp only [mul_div_mul_left _ _ (pow_ne_zero _ (factor_ne_zero _ _)), sub_div,
    mul_div_cancel_right₀ _ h1]
  push_cast
  ring

theorem secondKind_translate_le (G : IsGoodFibre Φ ι r y Z) (h𝓖 : IsGenericFilter Φ ι y 𝓖)
    (hP : P ∈ LevelRing.Th Φ y e) (hQ : Q ∈ LevelRing.Th Φ y e)
    (h : ∀ᶠ u in 𝓖, NormLE ι M (secondKind Φ r y a P Q (u + u) - 2 * secondKind Φ r y a P Q u))
    {t} (ht : IsDyadic t) : ∀ᶠ u in 𝓖, NormLE ι M
      (secondKind Φ r y a P Q (Φ.P y *ᵥ t + u) - (Φ.η y *ᵥ t) ⬝ᵥ a - secondKind Φ r y a P Q u) := by
  refine ht.induction (fun m => ?_) fun t _ ih => ?_
  · filter_upwards [h, eventually_form_ne_zero G h𝓖] with u hu h0
    rw [← secondKind_period G hP hQ m h0]
    simpa [NormLE] using hu.nonneg
  · filter_upwards [h, (h𝓖.tendsto_add (Φ.P y *ᵥ t)).eventually h, h𝓖.tendsto_double.eventually ih]
      with u h1 h2 h3
    refine .of_mul (norm_two G) (((h3.sub h2).add h1).of_eq ?_)
    rw [mulVec_add, mulVec_add, add_dotProduct, add_add_add_comm]
    ring

theorem connection_sub_scalar_le (G : IsGoodFibre Φ ι r y Z) (h𝓖 : IsGenericFilter Φ ι y 𝓖)
    {J : Type} [Fintype J] {c : J → ℂ} {t : J → Fin (g + g) → ℂ} {s f : (Fin g → ℂ) → ℂ} (hM : 0 ≤ M)
    (hc : ∀ m, NormLE ι 1 (c m)) (ht : ∀ m, IsDyadic (t m))
    (S : ∀ q ∈ LevelRing.Th Φ y d, ∀ u, ∑ m, c m * heisenberg Φ y d (t m) q u = s u * q 0)
    (hP : P ∈ LevelRing.Th Φ y d) (hQ : Q ∈ LevelRing.Th Φ y d) (h0 : Q 0 = 1)
    (h1 : ∀ᶠ u in 𝓖, ‖ι (Q u)‖ ≤ 1 * thetaNorm Φ ι y u ^ d)
    (hf : ∀ᶠ u in 𝓖, fderiv ℂ Q u a = P u + d * f u * Q u)
    (h : ∀ m, ∀ᶠ u in 𝓖, NormLE ι M (f (Φ.P y *ᵥ t m + u) - (Φ.η y *ᵥ t m) ⬝ᵥ a - f u)) :
    ∀ᶠ u in 𝓖, NormLE ι M ((fderiv ℂ s u a - s u * P 0 - d * f u * s u) / form Φ r y none u ^ d) := by
  filter_upwards [eventually_all.2 h, eventually_all.2 fun m => h𝓖.heisenberg_le G h1 (ht m),
    eventually_all.2 fun m => (h𝓖.tendsto_add (Φ.P y *ᵥ t m)).eventually hf] with u h h1 hf
  have E : s = fun u => ∑ m, c m * heisenberg Φ y d (t m) Q u := by simp [S Q hQ, h0]
  rw [← S P hP, E, fderiv_combination fun _ => differentiable_heisenberg hQ.1 _]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine .sum hM fun m => ((((hc m).mul (.natCast d)).mul (h1 m)).mul (h m)).of_eq ?_
  rw [fderiv_heisenberg hQ.1, hf, heisenberg_apply, heisenberg_apply]
  ring

theorem rigidity (hS : SchurRelation p) : Rigidity p := by
  intro K₀ n g Φ ι' r y Z G 𝓖 e j a M h𝓖 he P hP Q hQ hQ0 hQ1 h k
  have S := hS _ _ _ Φ ι' r y Z G (2 ^ j) (by positivity)
  have hmax (j M) := maximumPrinciple hS _ _ _ Φ ι' r y Z G 𝓖 j M h𝓖
  generalize (ι' : ℂ →+* ℂ_[p]) = ι at *
  have := h𝓖.neBot
  have hM : 0 ≤ M := h.exists.elim fun _ => NormLE.nonneg
  have hϑ := form_mem_theta G
  have hQ' := mul_mem_theta hQ (hϑ none)
  have hQ1' : ∀ᶠ u in 𝓖, ‖ι (Q u * form Φ r y none u)‖ ≤ 1 * thetaNorm Φ ι y u ^ (e + 1) := by
    filter_upwards [hQ1, eventually_norm_form G h𝓖] with u h1 h2
    simp [h1, h2, pow_succ]
  obtain ⟨R, hR, hf⟩ : ∃ R ∈ LevelRing.Th Φ y (e + 1), ∀ᶠ u in 𝓖,
      fderiv ℂ (fun u => Q u * form Φ r y none u) u a =
        R u + (e + 1 : ℕ) * secondKind Φ r y a P Q u * (Q u * form Φ r y none u) := by
    refine ⟨_, add_mem_theta (wronskian_mem_theta hQ (hϑ none) a)
      (const_mul_mem_theta (e + 1) (mul_mem_theta hP (hϑ none))), ?_⟩
    filter_upwards [eventually_ne_zero_of_norm G hQ1, eventually_form_ne_zero G h𝓖] with u h1 h2
    simp [fderiv_fun_mul (hQ.1 u) ((hϑ none).1 u), secondKind]
    field_simp
    ring
  have key (i) : ∀ᶠ u in 𝓖, NormLE ι M ((fderiv ℂ (form Φ r y i) u a * form Φ r y none u -
      form Φ r y i u * fderiv ℂ (form Φ r y none) u a) / form Φ r y none u ^ 2 +
      form Φ r y i u / form Φ r y none u * ((e + 1) * (P u / Q u) - R 0)) := by
    have ht (m : Fin (g + g) → Fin (16 * 2 ^ j)) := isDyadic_rationalVector j (LevelRing.iz m)
    have hs := mul_mem_theta (pow_mem_theta (hϑ none) e) (hϑ i)
    have := connection_sub_scalar_le (s := fun u => form Φ r y none u ^ e * form Φ r y i u) G h𝓖 hM
      (fun m => ((((ht m).neg.form_le G none).pow e).mul ((ht m).neg.form_le G i)).div
        (norm_dimension G j)) ht (fun q hq u => ?_) hR hQ' (by simp [hQ0, G.form_zero]) hQ1' hf
      fun m => secondKind_translate_le G h𝓖 hP hQ h (ht m)
    · filter_upwards [this, eventually_form_ne_zero G h𝓖] with u hu h0
      refine hu.of_eq ?_
      have E : e * form Φ r y none u ^ (e - 1) = e * form Φ r y none u ^ e / form Φ r y none u := by
        cases e <;> simp [pow_succ, mul_div_assoc, h0]
      rw [((((hϑ none).1 u).hasFDerivAt.pow e).fun_mul ((hϑ i).1 u).hasFDerivAt).fderiv, secondKind]
      generalize P u / Q u = x
      simp [E]
      field_simp
      ring
    · simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [he] at hq hs
      rw [div_eq_iff (by simp), mul_comm _ (_ ^ g), ← S q hq _ hs u 0]
      refine Finset.sum_congr rfl fun m _ => ?_
      generalize rq _ (LevelRing.iz m) = t
      simp only [heisenberg_apply, ← he]
      ring
  have hconst : ∀ᶠ u in 𝓖, NormLE ι M ((e + 1) * (P u / Q u) - R 0) := by
    filter_upwards [key none, eventually_form_ne_zero G h𝓖] with u hu h0
    exact hu.of_eq (by rw [div_self h0]; ring)
  constructor
  · have := (hmax 1 M _ (wronskian_mem_theta (hϑ (some k)) (hϑ none) a) ((h𝓖.div_le_iff G).1 ?_)).1
    · simpa [fderiv_form_zero G, G.form_zero] using this
    filter_upwards [key (some k), hconst, (h𝓖.div_le_iff G (M := 1) (d := 1)
      (s := form Φ r y (some k))).2 (.of_forall fun u => by simpa using norm_form_le G (some k) u)]
      with u h1 h2 h3
    exact (h1.sub (h3.mul h2)).of_eq (by simp)
  have hmax := hmax j
  rw [← he] at hmax
  have hT := mul_mem_theta (sub_mem_theta (const_mul_mem_theta (e + 1) hP)
    (const_mul_mem_theta (R 0) hQ)) (hϑ none)
  obtain ⟨h1, h2⟩ := hmax M _ hT <| (h𝓖.div_le_iff G).1 <| by
    filter_upwards [hconst, (h𝓖.div_le_iff G).2 hQ1', eventually_ne_zero_of_norm G hQ1] with u h1 h2 h0
    exact (h2.mul h1).of_eq (by field_simp)
  refine NormLE.of_mul (x := (e + 1 : ℕ)) (by rw [he]; simp [norm_two G])
    ((NormLE.sub (h2 k) (NormLE.mul ((hmax 1 _ hQ' hQ1').2 k) h1)).of_eq ?_)
  have dP := (hP.1 0).hasFDerivAt
  have dQ := (hQ.1 0).hasFDerivAt
  have dϑ := ((hϑ none).1 0).hasFDerivAt
  have dI : HasFDerivAt (fun u => (Q u)⁻¹) _ 0 :=
    (hasDerivAt_inv (by simp [hQ0])).comp_hasFDerivAt 0 dQ
  simp only [pd, div_eq_mul_inv]
  rw [(((dP.const_mul _).fun_sub (dQ.const_mul _)).fun_mul dϑ).fderiv, (dQ.fun_mul dϑ).fderiv,
    (dP.fun_mul dI).fderiv]
  simp [fderiv_form_zero G, G.form_zero, hQ0]
  ring

end MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
