import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.WeightBound.LeadingTermBasis
noncomputable section
open Classical
namespace PadicSections.G.LtL_Bd_M
open PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LtL_Bd_F PadicSections.G.LtL_Bd_C PadicSections.G.LtL_Bd_L

variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
variable {M I : Type} [AddCommGroup M] [Module ℚ_[l] M] [Fintype I] (w : I → M →+ R)

theorem leads (hAx : AxLemma₄) (hT : Tate) (g : Au l → M →ₗ[ℚ_[l]] M) (hP : ∀ i, P.IsPeriod₂ g (w i)) (hli : P.PeriodsIndependent w) :
    ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → M →ₗ[ℚ_[l]] ℂ_[l]) (wt : ι → ℕ),
      (∀ c : ι → ℂ_[l], (∀ x, ∑ i, c i * ℓ i x = 0) → c = 0) ∧
      (∀ i σ x, IsIsometryFixingField k σ → ℓ i (g σ x) = chi σ ^ wt i * σ (ℓ i x)) ∧
      Fintype.card ι = Fintype.card I ∧
      (∀ i, wt i = 0 → (⇑(ℓ i) : M → ℂ_[l]) ∈ Submodule.span ℂ_[l] (Set.range fun i x => P.θ (w i x))) ∧
      Module.finrank k.1 (PowerFiltration₃ P w 1) ≤ ∑ i, wt i := by
  obtain ⟨N₀, hN₀⟩ := stab P w (fun i x => (hP i x).1) hli
  have hN : PowerFiltration₃ P w (N₀ + 1) = ⊥ := eq_bot_iff.2 ((Fs_anti P w (Nat.le_succ N₀)).trans (eq_bot_iff.1 hN₀))
  have hi : ∀ c : LeadingTermIndex P w (N₀ + 1) → ℂ_[l], (∀ x, ∑ i, c i * lf P w i x = 0) → c = 0 :=
    PadicSections.G.LtL_Bd_A.indep hAx hT (fun i : LeadingTermIndex P w (N₀ + 1) => lf P w i) (fun i => (i.1 : ℕ)) (fun σ => ⇑(g σ))
      (fun i σ x hσ => lL_galois_eq_chi_pow_mul P w g hP i σ x hσ) (fun s0 a ha hx => eq_zero_of_sum_mul_lf_eq_zero P w s0 a ha hx)
  refine ⟨LeadingTermIndex P w (N₀ + 1), inferInstance, fun i => lL P w g hP i, fun i => (i.1 : ℕ), hi,
    fun i σ x hσ => lL_galois_eq_chi_pow_mul P w g hP i σ x hσ, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun s => dd P w s) (N₀ + 1)]
    have h1 := tel P w (N₀ + 1) hN (N₀ + 1) 0 (by simp)
    simp only [zero_add] at h1
    rw [← h1, Fs_zero, finrank_top, Module.finrank_fintype_fun_eq_card]
  · intro i hi0
    obtain ⟨c, hc⟩ := exists_lam_eq_lf P w i
    show lf P w i ∈ _
    rw [← hc]
    exact lam_mem_span_of_eq_zero P w hi0 c
  · have h1 := tel P w (N₀ + 1) hN N₀ 1 (by omega)
    have h2 : ∑ i : LeadingTermIndex P w (N₀ + 1), (i.1 : ℕ) = ∑ s ∈ Finset.range (N₀ + 1), dd P w s * s := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Fin.sum_univ_eq_sum_range (fun s => dd P w s * s) (N₀ + 1)
    rw [h1, h2, Finset.sum_range_succ']
    simp only [mul_zero, add_zero]
    apply Finset.sum_le_sum
    intro j _
    rw [add_comm 1 j]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
