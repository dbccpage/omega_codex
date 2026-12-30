import Mathlib

open MeasureTheory Complex

namespace GeneralLinearForms.GodementJacquet.PeriodicFourierVanishing

theorem four_all {X : Type*} [MeasurableSpace X] {w : ℝ} [Fact (0 < w)] (ρ : Measure X)
    (q : X → AddCircle w) (hq : Measurable q) (G : X → ℂ) (hG : Integrable G ρ)
    (h : ∀ n : ℤ, ∫ x, G x * fourier n (q x) ∂ρ = 0) (f : C(AddCircle w, ℂ)) :
    ∫ x, G x * f (q x) ∂ρ = 0 := by
  have hI : ∀ g : C(AddCircle w, ℂ), Integrable (fun x => G x * g (q x)) ρ := fun g =>
    hG.mul_bdd (g.continuous.measurable.comp hq).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm (q x))
  let L : C(AddCircle w, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ x, G x * g (q x) ∂ρ
      map_add' := fun g g' => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (hI g) (hI g')
      map_smul' := fun a g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1; ext x; ring }
  let Lc : C(AddCircle w, ℂ) →L[ℂ] ℂ := L.mkContinuous (∫ x, ‖G x‖ ∂ρ) fun g => by
    show ‖∫ x, G x * g (q x) ∂ρ‖ ≤ (∫ x, ‖G x‖ ∂ρ) * ‖g‖
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hG.norm.mul_const _)
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)
  have hsp : Submodule.span ℂ (Set.range (@fourier w)) ≤ LinearMap.ker (Lc : C(AddCircle w, ℂ) →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact h n
  have hcl := Submodule.topologicalClosure_minimal _ hsp Lc.isClosed_ker
  rw [span_fourier_closure_eq_top] at hcl
  exact LinearMap.mem_ker.mp (hcl Submodule.mem_top)

theorem win {N : ℝ → ℝ → ℂ} {w : ℝ} {c : ℂ} (hw : 0 < w) (hc : c ≠ 0)
    (hadd : ∀ a m b, a ≤ m → m ≤ b → N a b = N a m + N m b)
    (hemp : ∀ a b, b ≤ a → N a b = 0)
    (hsh : ∀ a b, N (a + w) (b + w) = c * N a b)
    (hwin : ∀ s t, 0 ≤ s → s ≤ t → t ≤ w → N s t = 0) : ∀ a b, N a b = 0 := by
  have hz : ∀ j : ℤ, ∀ s t, 0 ≤ s → s ≤ t → t ≤ w → N (s + j * w) (t + j * w) = 0 := by
    intro j s t h0 h1 h2
    induction j using Int.induction_on with
    | zero => simpa using hwin s t h0 h1 h2
    | succ i ih =>
      have := hsh (s + ((i : ℤ) : ℝ) * w) (t + ((i : ℤ) : ℝ) * w)
      rw [ih, mul_zero] at this
      convert this using 2 <;> push_cast <;> ring
    | pred i ih =>
      have := hsh (s + ((-(i : ℤ) - 1 : ℤ) : ℝ) * w) (t + ((-(i : ℤ) - 1 : ℤ) : ℝ) * w)
      have e1 : s + ((-(i : ℤ) - 1 : ℤ) : ℝ) * w + w = s + ((-(i : ℤ) : ℤ) : ℝ) * w := by
        push_cast; ring
      have e2 : t + ((-(i : ℤ) - 1 : ℤ) : ℝ) * w + w = t + ((-(i : ℤ) : ℤ) : ℝ) * w := by
        push_cast; ring
      rw [e1, e2, ih] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hc
  have h2 : ∀ a b, b ≤ a + w → N a b = 0 := by
    intro a b hb
    rcases le_or_gt b a with hab | hab
    · exact hemp a b hab
    have hj1 : ((⌊a / w⌋ : ℤ) : ℝ) * w ≤ a := by
      have := Int.floor_le (a / w); rwa [le_div_iff₀ hw] at this
    have hj2 : a < ((⌊a / w⌋ : ℤ) : ℝ) * w + w := by
      have := Int.lt_floor_add_one (a / w); rwa [div_lt_iff₀ hw, add_mul, one_mul] at this
    rcases le_or_gt b (((⌊a / w⌋ : ℤ) : ℝ) * w + w) with hb2 | hb2
    · have := hz ⌊a / w⌋ (a - ((⌊a / w⌋ : ℤ) : ℝ) * w) (b - ((⌊a / w⌋ : ℤ) : ℝ) * w)
        (by linarith) (by linarith) (by linarith)
      rwa [sub_add_cancel, sub_add_cancel] at this
    · rw [hadd a (((⌊a / w⌋ : ℤ) : ℝ) * w + w) b (by linarith) (by linarith)]
      have h3 := hz ⌊a / w⌋ (a - ((⌊a / w⌋ : ℤ) : ℝ) * w) w (by linarith) (by linarith) le_rfl
      rw [sub_add_cancel, add_comm w] at h3
      have h4 := hz (⌊a / w⌋ + 1) 0 (b - (((⌊a / w⌋ : ℤ) : ℝ) * w + w)) le_rfl (by linarith)
        (by linarith)
      rw [h3, zero_add]
      convert h4 using 2 <;> push_cast <;> ring
  have h3 : ∀ n : ℕ, ∀ a b, b ≤ a + n * w → N a b = 0 := by
    intro n
    induction n with
    | zero => intro a b hb; exact hemp a b (by simpa using hb)
    | succ n ih =>
      intro a b hb
      rcases le_or_gt b (a + w) with hb1 | hb1
      · exact h2 a b hb1
      · rw [hadd a (a + w) b (by linarith) hb1.le, h2 a (a + w) le_rfl, zero_add]
        exact ih (a + w) b (by push_cast at hb; linarith)
  intro a b
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / w)
  apply h3 n
  rw [div_le_iff₀ hw] at hn
  linarith

end GeneralLinearForms.GodementJacquet.PeriodicFourierVanishing
