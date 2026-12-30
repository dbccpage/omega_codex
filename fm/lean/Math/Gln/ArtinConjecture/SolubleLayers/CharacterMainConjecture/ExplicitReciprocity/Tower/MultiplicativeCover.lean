import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Lang
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.ArtinHasseCurve
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed pow_tendsto exists_lim_pow shift_mono q_ne)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {κ : Type} [Fintype κ]

theorem rigid_of_isMult {G : Cover p K κ} {w c} (h : G.IsMult w c) : Rigid G := ArtinHasse₂.rigid h

theorem exists_top (U : Unif p K) (h : Fintype.card κ = Module.finrank ℚ_[p] K) :
    ∃ (G : Cover p K κ) (w : _) (c : _), G.IsMult w c ∧ HasCurve G (lam U (U.π ^ Module.finrank ℚ_[p] K)) := by
  have p0 := LF.p_ne p ℂ_[p]
  obtain ⟨c, hc, H⟩ := exists_twist U (b := (p : K) ^ U.f) (b' := U.π ^ Module.finrank ℚ_[p] K) (pow_ne_zero _ (LF.p_ne p K))
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (LF.norm_p_lt p K) (LF.f_pos U).ne')
    (by rw [norm_pow, norm_pow, LF.norm_p, inv_pow]; exact eq_inv_of_mul_eq_one_left U.norm_pow)
  obtain ⟨G, w, hG⟩ := MultiplicativeGroup.exists_isMult (c := fun τ => τ (p ^ U.d τ)⁻¹ * c τ) h (fun τ => mul_mem (LF.emb_mem_Wf _ _) (hc τ).1)
    fun τ => by simp [hp.1.ne_zero, (hc τ).2]
  refine ⟨G, w, _, hG, Im.congr ((H G _).1 (ArtinHasse₂.project U (ArtinHasse₂.hasCurve hG))) fun τ x => ?_⟩
  have := (hc τ).2
  simp only [map_inv₀, map_pow, map_natCast]; field_simp
end ArtinSoluble.C.Rec.Tower₄
