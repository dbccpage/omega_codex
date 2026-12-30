import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05

noncomputable section

open Classical Matrix Filter Topology

namespace PadicSections.G.ZarhinThetaJacobians

theorem exists_norm_prime_pow_smul_le_one {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] (v : n → ℚ_[l]) :
    ∃ N : ℕ, ∀ i, ‖((l : ℚ_[l]) ^ N • v) i‖ ≤ 1 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ i, ‖v i‖) hl
  refine ⟨N, fun i => ?_⟩
  have hle : ‖v i‖ ≤ ∑ j, ‖v j‖ :=
    Finset.single_le_sum (f := fun j => ‖v j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have hpos : (0 : ℝ) < (l : ℝ) ^ N := pow_pos (by linarith) N
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_pow, _root_.zpow_neg, zpow_natCast]
  rw [inv_mul_le_iff₀ hpos, mul_one]
  linarith

theorem padicVector_lim {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n]
    (W : Submodule ℚ_[l] (n → ℚ_[l])) (Ψ : Matrix n n ℤ_[l])
    (hW : ∀ y, y ∈ W ↔ ∀ x ∈ W, x ⬝ᵥ Ψq Ψ *ᵥ y = 0)
    (S : Submodule ℚ_[l] (Matrix n n ℚ_[l])) (Q : Matrix n n ℚ_[l])
    (hQ : LinearMap.range Q.mulVecLin = W) (c : ℚ_[l]) (hc : c ≠ 0)
    (A B : ℕ → Matrix n n ℚ_[l]) (hA : ∀ a, A a ∈ S)
    (hAi : ∀ a i j, ‖A a i j‖ ≤ 1) (hBi : ∀ a i j, ‖B a i j‖ ≤ 1)
    (hAB : ∀ a, A a * B a = c • Q)
    (hAW : ∀ a (x w : n → ℚ_[l]), (∀ i, ‖x i‖ ≤ 1) → w ∈ W → (∀ i, ‖w i‖ ≤ 1) →
      ‖w ⬝ᵥ Ψq Ψ *ᵥ (A a *ᵥ x)‖ ≤ ‖(l : ℚ_[l]) ^ a‖) :
    ∃ a ∈ S, LinearMap.range a.mulVecLin = W := by
  set K : Set (Matrix n n ℚ_[l]) := (Metric.closedBall (0 : ℚ_[l]) 1).matrix
  have hK : IsCompact (K ×ˢ K) :=
    (isCompact_closedBall (0 : ℚ_[l]) 1).matrix.prod (isCompact_closedBall (0 : ℚ_[l]) 1).matrix
  have hmem : ∀ a, (A a, B a) ∈ K ×ˢ K := fun a =>
    ⟨fun i j => by simpa using hAi a i j, fun i j => by simpa using hBi a i j⟩
  have : FirstCountableTopology (Matrix n n ℚ_[l]) :=
    inferInstanceAs (FirstCountableTopology (n → n → ℚ_[l]))
  obtain ⟨⟨α, β⟩, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hα : Tendsto (fun k => A (φ k)) atTop (𝓝 α) := (continuous_fst.tendsto _).comp hlim
  have hβ : Tendsto (fun k => B (φ k)) atTop (𝓝 β) := (continuous_snd.tendsto _).comp hlim
  refine ⟨α, S.closed_of_finiteDimensional.mem_of_tendsto hα (Eventually.of_forall fun k => hA _), ?_⟩
  have hαβ : α * β = c • Q := by
    have h1 : Tendsto (fun k => A (φ k) * B (φ k)) atTop (𝓝 (α * β)) := hα.mul hβ
    have h2 : (fun k => A (φ k) * B (φ k)) = fun _ => c • Q := funext fun k => hAB _
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, hW]
    intro w hw
    obtain ⟨N₁, hN₁⟩ := exists_norm_prime_pow_smul_le_one x
    obtain ⟨N₂, hN₂⟩ := exists_norm_prime_pow_smul_le_one w
    set x' := (l : ℚ_[l]) ^ N₁ • x
    set w' := (l : ℚ_[l]) ^ N₂ • w
    have hw' : w' ∈ W := W.smul_mem _ hw
    let F : Matrix n n ℚ_[l] → ℚ_[l] := fun M => w' ⬝ᵥ Ψq Ψ *ᵥ (M *ᵥ x')
    have hFc : Continuous F := by
      refine continuous_const.dotProduct ?_
      refine (continuous_const.matrix_mulVec ?_)
      exact continuous_id.matrix_mulVec continuous_const
    have hT : Tendsto (fun k => F (A (φ k))) atTop (𝓝 (F α)) := (hFc.tendsto _).comp hα
    have hT0 : Tendsto (fun k => F (A (φ k))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hp : Tendsto (fun k => ‖(l : ℚ_[l])‖ ^ (φ k)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).comp
          hφ.tendsto_atTop
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hp
      rw [← norm_pow]
      exact hAW _ x' w' hN₁ hw' hN₂
    have hF0 : F α = 0 := tendsto_nhds_unique hT hT0
    have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    have : F α = ((l : ℚ_[l]) ^ N₂ * (l : ℚ_[l]) ^ N₁) * (w ⬝ᵥ Ψq Ψ *ᵥ (α *ᵥ x)) := by
      simp only [F, x', w', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [this] at hF0
    exact (mul_eq_zero.1 hF0).resolve_left (mul_ne_zero (pow_ne_zero _ hl0) (pow_ne_zero _ hl0))
  · rw [← hQ]
    rintro _ ⟨y, rfl⟩
    refine ⟨c⁻¹ • (β *ᵥ y), ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hαβ,
      Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul]

end PadicSections.G.ZarhinThetaJacobians
