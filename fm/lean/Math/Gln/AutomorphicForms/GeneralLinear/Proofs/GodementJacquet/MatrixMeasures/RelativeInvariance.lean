import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section

namespace GeneralLinearForms.GodementJacquet.ZetaRelationTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

lemma meas_lm (g : GL (Fin n) K) : Measurable (fun x : Mx n K => of.symm (g.val * of x)) := by
  apply measurable_pi_lambda
  intro a
  apply measurable_pi_lambda
  intro b
  simp only [of_symm_apply, Matrix.mul_apply, of_apply]
  exact Finset.measurable_sum _ (fun c _ => (((measurable_pi_apply b).comp (measurable_pi_apply c) :
    Measurable fun x : Mx n K => x c b).const_mul _))

def lm (g : GL (Fin n) K) : Mx n K ≃ᵐ Mx n K where
  toFun x := of.symm (g.val * of x)
  invFun x := of.symm (g⁻¹.val * of x)
  left_inv x := by simp [← Matrix.mul_assoc]
  right_inv x := by simp [← Matrix.mul_assoc]
  measurable_toFun := meas_lm g
  measurable_invFun := meas_lm g⁻¹

end

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) {n : ℕ}
  {H : Type} [Group H]

lemma localGodementJacquetZeta_lt_inv (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (Φ : H → ℂ) (s : ℂ) (g : H) (κ : GL (Fin n) K)
    (hκ : ‖κ.val.det‖ = 1) (hm : (muM μ n n).map (fun x => of.symm (κ.val * of x)) = muM μ n n) :
    LocalGodementJacquetZeta μ j (lt κ⁻¹ Ψ) Φ s g = LocalGodementJacquetZeta μ j Ψ Φ s (g * j κ) := by
  have hp : MeasurePreserving (lm κ) (muM μ n n) (muM μ n n) := ⟨(lm κ).measurable, hm⟩
  unfold LocalGodementJacquetZeta
  rw [← hp.integral_comp']
  congr 1
  funext x
  have e1 : of (lm κ x) = κ.val * of x := rfl
  have e2 : lt κ⁻¹ Ψ (lm κ x) = Ψ x := by
    unfold lt
    rw [e1, ← Matrix.mul_assoc]
    simp
    rfl
  have e3 : ‖(of (lm κ x)).det‖ = ‖(of x).det‖ := by
    rw [e1, Matrix.det_mul, norm_mul, hκ, one_mul]
  rw [e2, e3]
  by_cases hx : IsUnit (of x)
  · have hx' : IsUnit (of (lm κ x)) := by rw [e1]; exact (Units.isUnit_units_mul κ _).2 hx
    rw [dif_pos hx', dif_pos hx]
    have hu : hx'.unit = κ * hx.unit := Units.ext (by simp [e1])
    rw [hu, map_mul, ← mul_assoc g]
  · have hx' : ¬ IsUnit (of (lm κ x)) := by rw [e1]; exact fun h' => hx ((Units.isUnit_units_mul κ _).1 h')
    rw [dif_neg hx', dif_neg hx]

lemma localGodementJacquetZeta_mul_right_of_commute (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (Φ : H → ℂ) (s : ℂ) (g y : H)
    (hy : ∀ x, y * j x = j x * y) :
    LocalGodementJacquetZeta μ j Ψ (fun h => Φ (h * y)) s g = LocalGodementJacquetZeta μ j Ψ Φ s (g * y) := by
  unfold LocalGodementJacquetZeta
  congr 1
  funext x
  by_cases hx : IsUnit (of x)
  · simp only [dif_pos hx]
    rw [mul_assoc g y, hy, ← mul_assoc]
  · simp only [dif_neg hx]

variable (Ts : ∀ n, Set (Mx n K → ℂ)) (j : GL (Fin n) K →* H) (𝒜 : Submodule ℂ (H → ℂ)) (s₀ : ℂ) (m : ℕ)
  (hf : ℂ → ℂ)

lemma rel_zero : Rel μ Ts j 𝒜 s₀ m hf 0 :=
  ⟨Fin 0, Fin 0, inferInstance, inferInstance, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
    fun r => r.elim0, fun r => r.elim0, 0, fun r => r.elim0, fun r => r.elim0, by simp, fun s _ g => by simp⟩

lemma rel_add (Φ₁ Φ₂ : H → ℂ) : Rel μ Ts j 𝒜 s₀ m hf Φ₁ → Rel μ Ts j 𝒜 s₀ m hf Φ₂ →
    Rel μ Ts j 𝒜 s₀ m hf (Φ₁ + Φ₂) := by
  rintro ⟨ι, ι', _, _, a, Ψ, Φ, t, Φ', σ, h1, h2, h3, h4⟩ ⟨ν, ν', _, _, b, Ψ2, Φ2, u, Φ2', τ, k1, k2, k3, k4⟩
  refine ⟨ι ⊕ ν, ι' ⊕ ν', inferInstance, inferInstance, Sum.elim a b, Sum.elim Ψ Ψ2, Sum.elim Φ Φ2, Sum.elim t u,
    Sum.elim Φ' Φ2', max σ τ, ?_, ?_, ?_, ?_⟩
  · rintro (r | r)
    exacts [h1 r, k1 r]
  · rintro (r | r)
    exacts [h2 r, k2 r]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h3, k3]
  · intro s hs g
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [mul_add, mul_add, h4 s (lt_of_le_of_lt (le_max_left _ _) hs) g,
      k4 s (lt_of_le_of_lt (le_max_right _ _) hs) g]

lemma rel_smul (c : ℂ) (Φ₀ : H → ℂ) : Rel μ Ts j 𝒜 s₀ m hf Φ₀ → Rel μ Ts j 𝒜 s₀ m hf (c • Φ₀) := by
  rintro ⟨ι, ι', _, _, a, Ψ, Φ, t, Φ', σ, h1, h2, h3, h4⟩
  refine ⟨ι, ι', inferInstance, inferInstance, fun r s => c * a r s, Ψ, Φ, fun r s => c * t r s, Φ', σ,
    fun r => ⟨(h1 r).1.const_mul c, (h1 r).2⟩, fun r => ⟨(h2 r).1.const_mul c, (h2 r).2⟩, ?_, ?_⟩
  · rw [← h3, Finset.smul_sum]
    simp only [mul_smul]
  · intro s hs g
    have := h4 s hs g
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm, this]
    ring

lemma rel_mono (Φ₀ : H → ℂ) (𝒜' : Submodule ℂ (H → ℂ)) (hle : 𝒜 ≤ 𝒜') :
    Rel μ Ts j 𝒜 s₀ m hf Φ₀ → Rel μ Ts j 𝒜' s₀ m hf Φ₀ := by
  rintro ⟨ι, ι', _, _, a, Ψ, Φ, t, Φ', σ, h1, h2, h3, h4⟩
  exact ⟨ι, ι', inferInstance, inferInstance, a, Ψ, Φ, t, Φ', σ, fun r => ⟨(h1 r).1, (h1 r).2.1, hle (h1 r).2.2⟩,
    fun r => ⟨(h2 r).1, hle (h2 r).2⟩, h3, h4⟩

end

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) {n : ℕ}
  {H : Type} [Group H] (Ts : ∀ n, Set (Mx n K → ℂ)) (j : GL (Fin n) K →* H) (𝒜 : Submodule ℂ (H → ℂ)) (s₀ : ℂ)
  (m : ℕ) (hf : ℂ → ℂ)

lemma rel_tr (Φ₀ : H → ℂ) (κ : GL (Fin n) K) (y : H) (hκ : ‖κ.val.det‖ = 1)
    (hm : (muM μ n n).map (fun x => of.symm (κ.val * of x)) = muM μ n n)
    (hT : ∀ Ψ ∈ Ts n, lt κ⁻¹ Ψ ∈ Ts n) (hy : ∀ x, y * j x = j x * y)
    (hA : ∀ F ∈ 𝒜, (fun g => F (g * y)) ∈ 𝒜 ∧ (fun g => F (g * j κ)) ∈ 𝒜) :
    Rel μ Ts j 𝒜 s₀ m hf Φ₀ → Rel μ Ts j 𝒜 s₀ m hf fun g => Φ₀ (g * (j κ * y)) := by
  rintro ⟨ι, ι', _, _, a, Ψ, Φ, t, Φ', σ, h1, h2, h3, h4⟩
  have hA2 : ∀ F ∈ 𝒜, (fun g => F (g * (j κ * y))) ∈ 𝒜 := by
    intro F hF
    have e : (fun g => F (g * (j κ * y))) = fun g => (fun g' => F (g' * j κ)) (g * y) := by
      funext g
      simp only [mul_assoc, hy κ]
    rw [e]
    exact (hA _ (hA F hF).2).1
  refine ⟨ι, ι', inferInstance, inferInstance, a, fun r => lt κ⁻¹ (Ψ r), fun r g => Φ r (g * y), t,
    fun r g => Φ' r (g * (j κ * y)), σ, fun r => ⟨(h1 r).1, hT _ (h1 r).2.1, (hA _ (h1 r).2.2).1⟩,
    fun r => ⟨(h2 r).1, hA2 _ (h2 r).2⟩, ?_, ?_⟩
  · funext g
    rw [← h3]
    simp [Finset.sum_apply]
  · intro s hs g
    have e : ∀ r, LocalGodementJacquetZeta μ j (lt κ⁻¹ (Ψ r)) (fun g => Φ r (g * y)) s g = LocalGodementJacquetZeta μ j (Ψ r) (Φ r) s (g * (j κ * y)) := by
      intro r
      rw [localGodementJacquetZeta_lt_inv μ j _ _ s g κ hκ hm, localGodementJacquetZeta_mul_right_of_commute μ j _ _ s _ y hy, mul_assoc]
    simp only [e]
    exact h4 s hs _

end

theorem main : St_lin → St_rel := by
  intro hlin K _ _ _ _ μ Kp Ts hL n H _ j 𝒜 s₀ m hf
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ⟨fun 𝒜' h𝒜 => rel_mono μ Ts j 𝒜 s₀ m hf Φ 𝒜' h𝒜 hΦ,
    fun κ hκ y hy hA => ?_⟩⟩
  · induction hΦ using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact rel_zero μ Ts j 𝒜 s₀ m hf
    | add x y _ _ hx hy => exact rel_add μ Ts j 𝒜 s₀ m hf x y hx hy
    | smul c x _ hx => exact rel_smul μ Ts j 𝒜 s₀ m hf c x hx
  · have hdet : ‖κ.val.det‖ = 1 := ((hL.cpt n).2 κ hκ).2.1
    have hm : (muM μ n n).map (fun x => of.symm (κ.val * of x)) = muM μ n n := by
      rw [((hlin K μ Kp Ts hL).2 n n).2.2.1 κ, hdet]
      simp
    have hT : ∀ Ψ ∈ Ts n, lt κ⁻¹ Ψ ∈ Ts n := fun Ψ hΨ => (hL.dec n Ψ hΨ).2.2.2.1 κ⁻¹ (inv_mem hκ)
    exact rel_tr μ Ts j 𝒜 s₀ m hf Φ κ y hdet hm hT hy hA hΦ

end GeneralLinearForms.GodementJacquet.ZetaRelationTranslation
