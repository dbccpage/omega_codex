import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Existence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.TotallyComplexGaloisField

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open NumberField ProPGrothendieck.MeasureValuedCocycles Filter Topology
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]

private theorem norm_embedding_unit_eq_one (σ : F →+* ℂ_[p]) (e : (𝓞 F)ˣ) : ‖σ ((e : 𝓞 F) : F)‖ = 1 := by
  have h1 := ap_le σ (e : 𝓞 F)
  have h2 := ap_le σ ((e⁻¹ : (𝓞 F)ˣ) : 𝓞 F)
  have h3 : ‖σ ((e : 𝓞 F) : F)‖ * ‖σ (((e⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)‖ = 1 := by
    have : ((e : 𝓞 F) : F) * (((e⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by
      have := congrArg (algebraMap (𝓞 F) F) e.mul_inv
      rwa [map_mul, map_one] at this
    rw [← norm_mul, ← map_mul, this, map_one, norm_one]
  have h4 := norm_nonneg (σ ((e : 𝓞 F) : F))
  nlinarith

private theorem eq_zero_of_sum_mul_conjugates_eq_zero (ι : F →+* ℂ_[p]) (v : (F ≃ₐ[ℚ] F) → ℂ_[p]) (h : ∀ y, ∑ g, v g * ι (g y) = 0) : v = 0 := by
  have hi : Function.Injective fun g : F ≃ₐ[ℚ] F => (ι.comp (g : F →+* F) : F →* ℂ_[p]) := fun g g' e =>
    AlgEquiv.ext fun x => ι.injective (DFunLike.congr_fun e x)
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom F ℂ_[p]).comp _ hi) v (funext fun y => by
    rw [Finset.sum_apply]; exact h y)
  exact funext this

private theorem sum_log_mul_conjugates_mem_padic [IsGalois ℚ F] {lg : ℂ_[p] → ℂ_[p]} (H : IsPadicLogOnNormOne lg) (ι : F →+* ℂ_[p]) (x y : F) (hx : ∀ g : F ≃ₐ[ℚ] F, ‖ι (g x)‖ = 1) :
    ∃ a : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] a = ∑ g : F ≃ₐ[ℚ] F, lg (ι (g x)) * ι (g y) := by
  classical
  choose N hN hN' using fun g => exists_norm_pow_sub_one_le_zpow_neg_two (hx g)
  have h0 : ((∏ g, N g : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_pos fun g _ => hN g).ne'
  have hb : ∀ g : F ≃ₐ[ℚ] F, ‖ι (g x) ^ (∏ g, N g) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun g => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ g)
    rw [hc, pow_mul]
    exact norm_pow_sub_one_le_zpow_neg_two (hN' g) c
  generalize (∏ g, N g) = M at h0 hb
  have ht : Tendsto (fun k => ∑ g : F ≃ₐ[ℚ] F, padicLogQuotient (ι (g x) ^ M) k / M * ι (g y)) atTop
      (𝓝 (∑ g : F ≃ₐ[ℚ] F, lg (ι (g x)) * ι (g y))) := by
    refine tendsto_finset_sum _ fun g _ => Tendsto.mul_const _ ?_
    have := (tendsto_padicLogQuotient_padicLog H (hb g)).div_const (M : ℂ_[p])
    rwa [padicLog_pow_of_norm_eq_one₂ H (hx g), mul_div_cancel_left₀ _ h0] at this
  refine (algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding.isClosed_range.mem_of_tendsto ht (Eventually.of_forall fun k => ?_)
  refine ⟨(Algebra.trace ℚ F (((x ^ M) ^ p ^ k - 1) / p ^ k / M * y) : ℚ), ?_⟩
  have := congrArg ι (trace_eq_sum_automorphisms (K := ℚ) (((x ^ M) ^ p ^ k - 1) / p ^ k / M * y))
  rw [eq_ratCast, map_ratCast] at this
  rw [map_ratCast, this, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [padicLogQuotient]

theorem rayCharacter_LQ : DescentOfUnitRelations := by
  intro p _ F _ _ _ lg ι n ε L H hL h
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc i
  choose a ha using fun i y => sum_log_mul_conjugates_mem_padic H ι ((ε i : 𝓞 F) : F) y fun g => norm_embedding_unit_eq_one (ι.comp (g : F →+* F)) (ε i)
  have key : ∀ (d : Fin n → ℂ_[p]) y, ∑ g, (∑ i, d i • L i) g * ι (g y) = ∑ i, a i y • d i := fun d y => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Algebra.smul_def (a _ _), ha, hL]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
  refine (Module.forall_dual_apply_eq_zero_iff ℚ_[p] (c i)).1 fun φ => h (fun i => φ (c i)) (eq_zero_of_sum_mul_conjugates_eq_zero ι _ fun y => ?_) i
  have h1 := key c y
  rw [hc] at h1
  have h2 : ∑ i, a i y * φ (c i) = 0 := by
    have := congrArg φ h1
    simpa using this.symm
  have h3 := key (fun i => algebraMap ℚ_[p] ℂ_[p] (φ (c i))) y
  simp only [algebraMap_smul] at h3
  rw [h3]
  have := congrArg (algebraMap ℚ_[p] ℂ_[p]) h2
  simpa [Algebra.smul_def] using this
end ProPGrothendieck.KummerCharacters₂.E
