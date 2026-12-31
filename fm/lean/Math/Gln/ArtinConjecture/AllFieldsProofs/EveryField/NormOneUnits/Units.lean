import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NormOneUnitCMType
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.LocalCharacterWeights Filter Topology
open P (padicLogarithm)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem cmType_nonempty [HasQuad K] (t : Bool) : (cmType K t).Nonempty := by
  classical
  rw [← Finset.card_pos, Multivectors.AnalyticCoordinates.card_cmType]
  have e := (cmType K t).card_add_card_compl
  rw [show (cmType K t)ᶜ = cmType K !t by ext; simp [cmType, Bool.eq_not], AlgHom.card,
    Multivectors.AnalyticCoordinates.card_cmType, Multivectors.AnalyticCoordinates.card_cmType] at e
  have : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
  omega

theorem exists_unit {m : Emb p K → ℤ} (np : ∃ σ τ, m σ ≠ m τ) :
    ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ Algebra.norm ℚ_[p] (u : K) = 1 ∧ ¬ IsOfFinOrder (Blk.mono m u) := by
  classical
  by_contra! bad
  obtain ⟨σ₀, τ₀, ne⟩ := np
  have key : ∀ x : Kˣ, ‖(x : K)‖ = 1 →
      ∑ σ : Emb p K, ((Module.finrank ℚ_[p] K : PadicAlgCl p) * m σ - ∑ τ, (m τ : PadicAlgCl p)) * σ (padicLogarithm (x : K)) = 0 := by
    intro x hx
    have := ultra p K
    set a : ℚ_[p] := Algebra.norm ℚ_[p] (x : K) with ha
    have na : ‖a‖ = 1 := by
      rw [← norm_algebraMap' (PadicAlgCl p), ha, Algebra.norm_eq_prod_embeddings, norm_prod]
      exact Finset.prod_eq_one fun σ _ => (norm_emb σ _).trans hx
    have na' : ‖algebraMap ℚ_[p] K a⁻¹‖ = 1 := (norm_algebraMap' ..).trans (by simp [na])
    have ne0 : (x : K) ^ Module.finrank ℚ_[p] K * algebraMap ℚ_[p] K a⁻¹ ≠ 0 := by
      apply norm_ne_zero_iff.1; rw [norm_mul, norm_pow, hx, na', one_pow, one_mul]; exact one_ne_zero
    have hu : ‖(Units.mk0 _ ne0 : K)‖ = 1 := by rw [Units.val_mk0, norm_mul, norm_pow, hx, na', one_pow, one_mul]
    have hn : Algebra.norm ℚ_[p] ((Units.mk0 _ ne0 : Kˣ) : K) = 1 := by
      rw [Units.val_mk0, map_mul, map_pow, Algebra.norm_algebraMap, ← ha, inv_pow, mul_inv_cancel₀]
      exact pow_ne_zero _ (norm_ne_zero_iff.1 (by simp [na]))
    have f := bad _ hu hn
    set u := Units.mk0 _ ne0
    have hl : ∀ σ : Emb p K, HasLog p (σ (u : K)) := fun σ => (hasLog_emb_and_emb_padicLog σ hu).1
    have z : ∑ σ : Emb p K, (m σ : PadicAlgCl p) * σ (padicLogarithm (u : K)) = 0 := by
      rw [← padicLog_eq_zero_of_isOfFinOrder (C := PadicAlgCl p) f, Blk.mono, HasLog.padicLog_prod₂ (p := p) fun σ _ => (hl σ).zpow (m σ)]
      exact Finset.sum_congr rfl fun σ _ => by rw [(hl σ).padicLog_zpow₂, (hasLog_emb_and_emb_padicLog σ hu).2]
    have lx := HasLog.of_norm p hx
    have la := HasLog.of_norm p (x := a⁻¹) (show ‖a⁻¹‖ = 1 by simp [na])
    have pa : padicLogarithm (algebraMap ℚ_[p] K a⁻¹) = algebraMap ℚ_[p] K (-padicLogarithm a) := by rw [la.padicLog_map _ (continuous_algebraMap _ _), (HasLog.of_norm p na).plog_inv]
    have e : ∀ σ : Emb p K, σ (padicLogarithm (u : K)) =
        (Module.finrank ℚ_[p] K : PadicAlgCl p) * σ (padicLogarithm (x : K)) - ∑ τ : Emb p K, τ (padicLogarithm (x : K)) := fun σ => by
      rw [Units.val_mk0, (lx.pow _).padicLog_mul (HasLog.of_norm p na'), lx.padicLog_pow, pa, map_add, map_mul, map_natCast,
        AlgHom.commutes, map_neg, ha, padicLog_algebraNorm_eq_sum hx, ← sub_eq_add_neg]
    rw [← z]
    simp only [e, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by ring
  have all : ∀ σ : Emb p K, (Module.finrank ℚ_[p] K : PadicAlgCl p) * m σ - ∑ τ, (m τ : PadicAlgCl p) = 0 := by
    intro σ
    obtain ⟨c, hc, e⟩ := exists_form (p := p) (K := K) (eventually_norm (p := p) (K := K))
      (fun τ => if τ = σ then 1 else 0)
    have h : ∑ τ : Emb p K, ((Module.finrank ℚ_[p] K : PadicAlgCl p) * m τ - ∑ τ', (m τ' : PadicAlgCl p)) *
        (c.sum fun u a => a * τ (padicLogarithm (u : K))) = 0 := by
      simp only [Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u hu => ?_
      simp only [mul_left_comm _ (c u), ← Finset.mul_sum]
      rw [key u (hc u hu), mul_zero]
    simpa [e] using h
  have n0 : (Module.finrank ℚ_[p] K : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have := mul_left_cancel₀ n0 ((sub_eq_zero.1 (all σ₀)).trans (sub_eq_zero.1 (all τ₀)).symm)
  exact ne (by exact_mod_cast this)

end ArtinAllFieldsProofs.NormOneUnitCMType
