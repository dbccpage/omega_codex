import Gln.GaussianModel.AllRanks.Values.Defs
import Gln.GaussianModel.AllRanks.Values.Analysis.Convolution
import Gln.GaussianModel.AllRanks.TestFunctions.ExponentExpansion
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

namespace Grand.Value
open MeasureTheory Filter Topology

variable {n : ℕ}

namespace Analysis
variable (b : Exponent.Basis n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ} {k : ℕ}

theorem hasSum_basis (T : Exponent n →ₗ[ℝ] E) (h : ∀ φ, ‖T φ‖ ≤ C * φ.gauge k) (φ) : HasSum (fun i => b.coeff i φ • T (b.fn i)) (T φ) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _) (fun s => le_trans (by simp [norm_sub_rev]) (h _))
    (mul_zero C ▸ (b.tendsto φ k).const_mul C)

theorem exists_series {a : ℕ → E} (h : ∀ i, ‖a i‖ ≤ C * b.weight i ^ k) :
    (∀ φ, Summable fun i => ‖b.coeff i φ • a i‖) ∧ ∃ l, ∃ B ≥ 0, ∀ φ, ‖∑' i, b.coeff i φ • a i‖ ≤ B * φ.gauge l := by
  obtain ⟨l, B, _, c⟩ := b.coeff_le (k + 1)
  have w (i) := one_pos.trans_le (b.one_le i)
  have e (φ i) : ‖b.coeff i φ • a i‖ ≤ (b.weight i)⁻¹ * (|C| * B) * φ.gauge l := by
    have := w i
    grw [mul_assoc, mul_assoc, ← c φ i, norm_smul, h, ← le_abs_self C, Real.norm_eq_abs]
    exact le_of_eq (by field_simp; ring)
  exact ⟨fun φ => ((b.summable.mul_right _).mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) (e φ), l, ∑' i, (b.weight i)⁻¹ * (|C| * B),
    tsum_nonneg fun i => by have := w i; positivity, fun φ => tsum_of_norm_bounded ((b.summable.mul_right _).hasSum.mul_right _) (e φ)⟩

noncomputable def halve : Exponent n →ₗ[ℝ] Exponent n := ⟨⟨fun φ => ⟨Chain.shrink 2 φ.val, by simp [Chain.shrink_apply],
  by simp [Chain.shrink_apply, 𝔸.integral_rat_smul two_ne_zero φ.val]⟩, fun _ _ => Exponent.ext (map_add ..)⟩, fun _ _ => Exponent.ext (map_smul ..)⟩

theorem gauge_halve (n k : ℕ) : ∃ C, ∀ φ : Exponent n, (halve φ).gauge k ≤ C * φ.gauge k := by
  obtain ⟨a, e⟩ : ∃ a, Chain.shrink (n := n) 2 = Test.dilate a := ⟨_, dite_eq_right two_ne_zero⟩
  obtain ⟨C, -, h⟩ := Test.gauge_comp_le (ι := Fin n) (E := ℝ) (a⁻¹.1 • .id) ⟨a.1 • .id, smul_inv_smul a⟩
  exact ⟨C ^ k, fun φ => show (Chain.shrink 2 φ.val).gauge k ≤ _ from e ▸ h φ.val k⟩

variable {I : Type} [MeasurableSpace I] {μ : Measure I} {g : Exponent n → I → ℝ}

theorem ae_series (m : ∀ φ, Measurable (g φ)) (add : ∀ φ ψ, ∀ᵐ x ∂μ, g (φ + ψ) x = g φ x + g ψ x) (le : ∀ φ, ∫⁻ x, ‖g φ x‖ₑ ∂μ ≤ .ofReal (C * φ.gauge k)) :
    (∀ φ, ∀ᵐ x ∂μ, ∑' i, b.coeff i φ • g (b.fn i) x = g φ x) ∧ ∀ᵐ x ∂μ, ∃ (C : ℝ) (k : ℕ), ∀ i, ‖g (b.fn i) x‖ ≤ C * b.weight i ^ k := by
  have i (φ) : Integrable (g φ) μ := ⟨(m φ).aestronglyMeasurable, (le φ).trans_lt ENNReal.ofReal_lt_top⟩
  let Γ : Exponent n →+ I →₁[μ] ℝ := .mk' (fun φ => (i φ).toL1) fun φ ψ => (Integrable.toL1_eq_toL1_iff _ _ (i _) ((i φ).add (i ψ))).2 (add φ ψ)
  have e (φ) : Γ φ =ᵐ[μ] g φ := (i φ).coeFn_toL1
  have l (φ) : ‖Γ φ‖ ≤ |C| * φ.gauge k := (Integrable.norm_toL1_eq_lintegral_enorm _ (i φ)).trans_le <| ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (abs_nonneg C) (Test.gauge_nonneg ..)) ((le φ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (Test.gauge_nonneg ..))))
  clear_value Γ
  have h (c : ℝ) (φ) : Γ (c • φ) = c • Γ φ := by
    let f : ℝ →+ _ := Γ.comp (LinearMap.toSpanSingleton ℝ _ φ).toAddMonoidHom
    simpa [f] using map_real_smul f (AddMonoidHomClass.continuous_of_bound f (|C| * φ.gauge k) fun c => (l (c • φ)).trans_eq (by
      simp only [Exponent.gauge, Exponent.val_smul, Test.gauge_smul]; ring)) c 1
  obtain ⟨p, A, -, a⟩ := b.gauge_le k
  replace a (i) : ‖Γ (b.fn i)‖ ≤ |C| * A * b.weight i ^ p := by grw [l, a, mul_assoc]
  have s {c : ℕ → ℝ} (s : Summable fun i => ‖c i • Γ (b.fn i)‖) : ∀ᵐ x ∂μ, HasSum (fun i => c i • g (b.fn i) x) ((∑' i, c i • Γ (b.fn i) :) x) := by
    filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.2 s),
      ae_all_iff.2 fun i => (Lp.coeFn_smul (c i) _).trans ((e (b.fn i)).const_smul (c i))] with x s e using s.congr_fun fun i => (e i).symm
  have w (i) := one_pos.trans_le (b.one_le i)
  refine ⟨fun φ => ?_, (s (c := fun i => (b.weight i ^ (p + 1))⁻¹) ((b.summable.mul_left (|C| * A)).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_)).mono fun x s => ?_⟩
  · filter_upwards [s ((exists_series b a).1 φ), e φ] with x s e
    rw [s.tsum_eq, ← e, show ∑' i, b.coeff i φ • Γ (b.fn i) = Γ φ from (hasSum_basis b (E := I →₁[μ] ℝ) ⟨Γ.toAddHom, h⟩ l φ).tsum_eq]
  · have := w i
    grw [norm_smul, a, Real.norm_of_nonneg (by positivity)]; exact le_of_eq (by field_simp; ring)
  · obtain ⟨C, c⟩ := s.summable.tendsto_atTop_zero.norm.bddAbove_range
    exact ⟨C, p + 1, fun i => by simpa [abs_of_pos (w i), inv_mul_le_iff₀' (pow_pos (w i) _)] using c ⟨i, rfl⟩⟩

end Analysis
open Analysis

theorem IsOrder.cont {G : Test (Fin n) ℝ →ₗ[ℝ] ℝ} (h : IsOrder G) : Cont G := fun _ => h.bound

theorem IsOrder.continuous {G : Test (Fin n) ℝ →ₗ[ℝ] ℝ} (h : IsOrder G) (φ : Test (Fin n) ℝ) : Continuous fun u => G (Test.translate u φ) := h.cont.continuous φ

theorem exists_isOrder {I : Type} [MeasurableSpace I] {μ : Measure I} {g : Exponent n → I → ℝ} (m : ∀ φ, Measurable (g φ))
    (add : ∀ φ ψ, ∀ᵐ x ∂μ, g (φ + ψ) x = g φ x + g ψ x) (le : ∃ k C, ∀ φ, ∫⁻ x, ‖g φ x‖ₑ ∂μ ≤ .ofReal (C * φ.gauge k))
    (inv : ∀ φ ψ : Exponent n, ψ.val = Chain.shrink 2 φ.val → ∀ᵐ x ∂μ, g ψ x = g φ x) :
    ∃ G : I → Test (Fin n) ℝ →ₗ[ℝ] ℝ, (∀ φ, Measurable (G · φ)) ∧ (∀ x, IsOrder (G x)) ∧ ∀ φ, ∀ᵐ x ∂μ, G x φ.val = g φ x := by
  obtain ⟨b⟩ := Exponent.HasBasis.out n
  obtain ⟨P, fix, -, p⟩ := Exponent.exists_balance n
  obtain ⟨e, l⟩ := ae_series b m add le.choose_spec.choose_spec
  have a : ∀ᵐ x ∂μ, ∃ G, IsOrder G ∧ ∀ φ, G φ = ∑' i, b.coeff i (P φ) • g (b.fn i) x := by
    filter_upwards [l, ae_all_iff.2 fun i => e (halve (b.fn i)), ae_all_iff.2 fun i => inv (b.fn i) (halve _) rfl] with x ⟨_, _, l⟩ e v
    obtain ⟨s, k, B, _, l⟩ := exists_series b l
    let T : Exponent n →ₗ[ℝ] ℝ := ⟨⟨fun φ => ∑' i, b.coeff i φ • g (b.fn i) x, fun φ ψ => by
      simp only [map_add, add_smul, (s φ).of_norm.tsum_add (s ψ).of_norm]⟩, by simp [mul_assoc, tsum_mul_left]⟩
    obtain ⟨A, -, a⟩ := p k
    obtain ⟨C, c⟩ := gauge_halve n k
    refine ⟨T ∘ₗ P, ⟨Test.BoundedAt.of_gauge (T := T ∘ₗ P) (C := B * A) (k := k + (n + 1)) fun φ => (l (P φ)).trans (by grw [a, mul_assoc]), fun φ => ?_⟩, fun _ => rfl⟩
    show T (P (halve φ)) = T (P φ)
    rw [fix, fix]
    exact ((hasSum_basis b (T ∘ₗ halve) (C := B * C) (k := k) (fun φ => (l (halve φ)).trans (by grw [c, mul_assoc])) φ).congr_fun fun i =>
      congrArg _ ((e i).trans (v i)).symm).tsum_eq.symm
  obtain ⟨s, f, o, a⟩ := a.exists_measurable_mem
  replace a (x) : ∃ G, IsOrder G ∧ ∀ φ, G φ = s.indicator (fun x => ∑' i, b.coeff i (P φ) • g (b.fn i) x) x := by
    by_cases h : x ∈ s
    · simpa [h] using a x h
    · exact ⟨0, ⟨fun _ => ⟨0, 0, by simp⟩, by simp⟩, by simp [h]⟩
  choose G r h using a
  refine ⟨G, fun φ => ?_, r, fun φ => ?_⟩ <;> simp only [h, fix]
  · exact (Measurable.tsum fun i => (m _).const_mul _).indicator o
  · filter_upwards [f, e φ] with x f e using by rw [Set.indicator_of_mem f, e]

end Grand.Value
