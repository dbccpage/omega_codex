import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.LipschitzExtension
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.PrimitiveRoot
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem T3_fixS (hG0 : G0) (σ : Au l) (hσ : Iso σ) (h1 : chi σ = 1) {u : ℂ_[l]} {M : ℕ}
    (hu : u ∈ PadicCyclotomicLayer l M) : σ u = u := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  refine (((hG0 l).2.2.2.1 M).2 σ hσ).2 ?_ u hu
  rw [h1, sub_self, norm_zero]; positivity

theorem T3_small (d : ℂ_[l]) (h : ∀ M : ℕ, ‖d‖ ≤ ((l : ℝ) ^ M)⁻¹) : d = 0 := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  by_contra hne
  have hd : 0 < ‖d‖ := norm_pos_iff.2 hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd (show (l : ℝ)⁻¹ < 1 from inv_lt_one_of_one_lt₀ hl1)
  have := h n
  rw [← inv_pow] at this
  linarith

theorem T3_dense (hG0 : G0) (hAx : AxLemma₄) (N : ℕ) {x : ℂ_[l]} (hx : IsFixedByCyclotomicKernel₂ x) :
    isAdherentPointOf {u | ∃ j, u ∈ PadicCyclotomicLayer l (N + j)} x := by
  obtain ⟨c, hc⟩ := hAx l
  set t : ℕ → IntermediateField ℚ_[l] ℂ_[l] := fun j => PadicCyclotomicLayer l (N + j) with ht
  have hdir : Directed (· ≤ ·) t := fun a b =>
    ⟨max a b, cyclotomicLayer_mono (by omega), cyclotomicLayer_mono (by omega)⟩
  have hfd : ∀ j, FiniteDimensional ℚ_[l] (t j) := fun j => ((hG0 l).2.2.2.1 (N + j)).1
  have halg : ∀ j, Algebra.IsAlgebraic ℚ_[l] (t j) := fun j => by
    have := hfd j; exact Algebra.IsAlgebraic.of_finite ℚ_[l] (t j)
  have hK : Algebra.IsAlgebraic ℚ_[l] (↥(⨆ j, t j)) := IntermediateField.isAlgebraic_iSup halg
  have hfix : ∀ σ : Au l, Iso σ → (∀ a ∈ ⨆ j, t j, σ a = a) → ‖σ x - x‖ ≤ 0 := by
    intro σ hσ hf
    have h1 : chi σ = 1 := by
      have := T3_small (chi σ - 1) (fun M => by
        refine (((hG0 l).2.2.2.1 M).2 σ hσ).1 (fun a ha => hf a ?_)
        exact (le_iSup t M) (cyclotomicLayer_mono (by omega) ha))
      exact sub_eq_zero.1 this
    rw [hx σ hσ h1, sub_self, norm_zero]
  intro δ hδ
  set Δ := δ / (2 * (|c| + 1)) with hΔ
  have hΔ0 : 0 < Δ := by positivity
  obtain ⟨y, hy, hxy⟩ := hc (⨆ j, t j) hK x Δ hΔ0 (fun σ hσ hf => le_trans (hfix σ hσ hf) hΔ0.le)
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at hy
  obtain ⟨j, hj⟩ := hy
  refine ⟨y, ⟨j, hj⟩, lt_of_le_of_lt hxy ?_⟩
  have h2 : c * Δ ≤ |c| * Δ := mul_le_mul_of_nonneg_right (le_abs_self c) hΔ0.le
  have h3 : |c| * Δ < δ := by
    rw [hΔ, show |c| * (δ / (2 * (|c| + 1))) = δ * (|c| / (2 * (|c| + 1))) by ring]
    have : |c| / (2 * (|c| + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; have := abs_nonneg c; linarith
    nlinarith
  linarith

end PadicSections.G.SectionDatumSenTheory
