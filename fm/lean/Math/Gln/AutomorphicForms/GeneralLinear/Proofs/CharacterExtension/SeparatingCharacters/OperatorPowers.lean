import Gln.AutomorphicForms.GeneralLinear.Proofs.CharacterExtension.SeparatingCharacters.RightTranslation

open Filter Complex Set MeasureTheory
open scoped Classical Topology NNReal ENNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparatingCharacters₂

theorem growth (b : ℕ → ℝ) (h0 : 0 < b 0) (h1 : 0 < b 1) (hb : ∀ n, b (n + 1) ^ 2 ≤ b (n + 2) * b n) :
    ∀ n, (b 1 / b 0) ^ n * b 0 ≤ b n := by
  have hP : ∀ n, 0 < b n ∧ b 1 * b n ≤ b 0 * b (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by rw [mul_comm]⟩
    | succ n ih =>
      obtain ⟨hn, hr⟩ := ih
      have hn1 : 0 < b (n + 1) := by
        by_contra hc
        push Not at hc
        have : 0 < b 1 * b n := mul_pos h1 hn
        nlinarith
      refine ⟨hn1, ?_⟩
      have h2 := hb n
      have h3 : b 1 * b (n + 1) * b n ≤ b 0 * b (n + 2) * b n := by nlinarith
      exact le_of_mul_le_mul_right h3 hn
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := (hP n).2
    rw [pow_succ]
    have h3 : (b 1 / b 0) ^ n * (b 1 / b 0) * b 0 = (b 1 / b 0) * ((b 1 / b 0) ^ n * b 0) := by ring
    rw [h3]
    calc b 1 / b 0 * ((b 1 / b 0) ^ n * b 0) ≤ b 1 / b 0 * b n := mul_le_mul_of_nonneg_left ih (div_pos h1 h0).le
      _ ≤ b (n + 1) := by rw [div_mul_eq_mul_div, div_le_iff₀ h0]; linarith

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

def ContinuousToL2₂ : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ

theorem inner_JJ_eq_integral (f g : C(G, ℂ)) : inner ℂ (ContinuousToL2₂ μ f) (ContinuousToL2₂ μ g) = ∫ x, g x * conj (f x) ∂μ := ContinuousMap.inner_toLp μ f g

def Sym (T : C(G, ℂ) →L[ℂ] C(G, ℂ)) : Prop := ∀ u w, inner ℂ (ContinuousToL2₂ μ w) (ContinuousToL2₂ μ (T u)) = inner ℂ (ContinuousToL2₂ μ (T w)) (ContinuousToL2₂ μ u)

theorem adj_U (y : G) (u w : C(G, ℂ)) : inner ℂ (ContinuousToL2₂ μ w) (ContinuousToL2₂ μ (U y u)) = inner ℂ (ContinuousToL2₂ μ (U y⁻¹ w)) (ContinuousToL2₂ μ u) := by
  rw [inner_JJ_eq_integral, inner_JJ_eq_integral]
  have h := integral_mul_right_eq_self (μ := μ) (fun x => u x * conj (w (x * y⁻¹))) y
  rw [← show (∫ x, u x * conj ((U y⁻¹ w) x) ∂μ) = ∫ x, u x * conj (w (x * y⁻¹)) ∂μ from rfl] at h
  rw [← h]
  congr 1
  funext x
  rw [U_apply, mul_assoc x y, mul_inv_cancel, mul_one]

def DD (g : G) : C(G, ℂ) →L[ℂ] C(G, ℂ) := (2 : ℂ) • 1 - U g - U g⁻¹

theorem symmetric_DD (g : G) : Sym μ (DD g) := by
  intro u w
  have e : ∀ f : C(G, ℂ), DD g f = (2 : ℂ) • f - U g f - U g⁻¹ f := fun f => rfl
  rw [e, e]
  simp only [map_sub, map_smul, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left]
  rw [adj_U μ g u w, adj_U μ g⁻¹ u w, inv_inv]
  have : conj (2 : ℂ) = 2 := Complex.conj_eq_iff_real.2 ⟨2, by norm_num⟩
  rw [this]
  ring

theorem symmetric_averagingOperator (φ : C(G, ℂ)) (hr : ∀ y, conj (φ y) = φ y) (hs : ∀ y, φ y⁻¹ = φ y) : Sym μ (AA μ φ) := by
  intro u w
  have h1 := clm_AA_eq_integral μ ((innerSL ℂ (ContinuousToL2₂ μ w)).comp (ContinuousToL2₂ μ)) φ u
  have h2 := clm_AA_eq_integral μ ((innerSL ℂ (ContinuousToL2₂ μ u)).comp (ContinuousToL2₂ μ)) φ w
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul] at h1 h2
  rw [h1, ← inner_conj_symm, h2, ← integral_conj]
  have h3 := integral_inv_eq_self (μ := μ) (fun y => φ y * inner ℂ (ContinuousToL2₂ μ (U y w)) (ContinuousToL2₂ μ u))
  have h4 : (∫ y, conj (φ y * inner ℂ (ContinuousToL2₂ μ u) (ContinuousToL2₂ μ (U y w))) ∂μ) = ∫ y, φ y * inner ℂ (ContinuousToL2₂ μ (U y w)) (ContinuousToL2₂ μ u) ∂μ := by
    congr 1
    funext y
    rw [map_mul, hr, inner_conj_symm]
  rw [h4, ← h3]
  congr 1
  funext y
  rw [hs, adj_U]

theorem sym_mul {T T' : C(G, ℂ) →L[ℂ] C(G, ℂ)} (h : Sym μ T) (h' : Sym μ T') (hc : T * T' = T' * T) : Sym μ (T * T') := by
  intro u w
  show inner ℂ (ContinuousToL2₂ μ w) (ContinuousToL2₂ μ (T (T' u))) = inner ℂ (ContinuousToL2₂ μ ((T * T') w)) (ContinuousToL2₂ μ u)
  rw [h, h', hc]
  rfl

theorem pow_bound {a : C(G, ℂ) →L[ℂ] C(G, ℂ)} (ha : Sym μ a) (f : C(G, ℂ)) (hf : a f ≠ 0) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n : ℕ, K * c ^ n ≤ ‖a ^ n‖ := by
  have hinj : Function.Injective (ContinuousToL2₂ μ) := ContinuousMap.toLp_injective μ
  have hf0 : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  set b : ℕ → ℝ := fun n => ‖ContinuousToL2₂ μ ((a ^ n) f)‖ with hb
  have b0 : 0 < b 0 := by
    refine norm_pos_iff.2 fun h => hf0 (hinj ?_)
    rw [map_zero]; simpa using h
  have b1 : 0 < b 1 := by
    refine norm_pos_iff.2 fun h => hf (hinj ?_)
    rw [map_zero]; simpa using h
  have hlc : ∀ n, b (n + 1) ^ 2 ≤ b (n + 2) * b n := by
    intro n
    have e1 : (a ^ (n + 2)) f = a ((a ^ (n + 1)) f) := by rw [pow_succ' a (n + 1)]; rfl
    have e2 : (a ^ (n + 1)) f = a ((a ^ n) f) := by rw [pow_succ' a n]; rfl
    have h1 := ha ((a ^ (n + 1)) f) ((a ^ n) f)
    rw [← e1, ← e2, inner_self_eq_norm_sq_to_K] at h1
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (ContinuousToL2₂ μ ((a ^ n) f)) (ContinuousToL2₂ μ ((a ^ (n + 2)) f))
    rw [h1] at h2
    rw [norm_pow, RCLike.norm_ofReal, abs_norm] at h2
    show ‖ContinuousToL2₂ μ ((a ^ (n + 1)) f)‖ ^ 2 ≤ ‖ContinuousToL2₂ μ ((a ^ (n + 2)) f)‖ * ‖ContinuousToL2₂ μ ((a ^ n) f)‖
    linarith [mul_comm ‖ContinuousToL2₂ μ ((a ^ n) f)‖ ‖ContinuousToL2₂ μ ((a ^ (n + 2)) f)‖]
  have hg := growth b b0 b1 hlc
  have hJ : 0 < ‖ContinuousToL2₂ μ‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have := (ContinuousToL2₂ μ).le_opNorm ((a ^ 0) f)
    rw [← h, zero_mul] at this
    exact absurd b0 (not_lt.2 this)
  have hfn : 0 < ‖f‖ := norm_pos_iff.2 hf0
  refine ⟨b 0 / (‖ContinuousToL2₂ μ‖ * ‖f‖), b 1 / b 0, by positivity, by positivity, fun n => ?_⟩
  have h1 : b n ≤ ‖ContinuousToL2₂ μ‖ * (‖a ^ n‖ * ‖f‖) :=
    ((ContinuousToL2₂ μ).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((a ^ n).le_opNorm f) hJ.le)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2 := hg n
  nlinarith

end GeneralLinearForms.Proofs₂.SeparatingCharacters₂
