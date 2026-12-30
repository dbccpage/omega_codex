import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.CharpolyRoots
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem nonempty_fin_n_of_M0 (h0 : M0) : Nonempty (Fin M.n) := by
  obtain ⟨M', hM't, hM'n⟩ := ((h0 l Ω F).2 κ b).2.2 M.t M.ff.1 M.ff.2.1
  have hG' : LiesOverGaussPoint₂ b M.t (M'.V ⟨0, hM'n⟩) := hM't ▸ (M'.ff.2.2.2 _).2 ⟨_, rfl⟩
  obtain ⟨i0, -⟩ := (M.ff.2.2.2 _).1 hG'
  exact ⟨i0⟩

theorem norm_val_lt_one_of_valuation_ev_lt_one (h0 : M0) (x : F) (P : Polynomial (Polynomial Ω)) (hX : IsIntegralGenerator M x P)
    (G : Polynomial (Polynomial Ω)) (hv : ∀ i, (M.V i).valuation (EvalAtGenerators M x G) < 1) :
    ∀ c ξ, IsIntegralPlanePoint b P c ξ → ‖b.j (EvalAtPoint G c ξ)‖ < 1 := by
  obtain ⟨i0⟩ := nonempty_fin_n_of_M0 M h0
  obtain ⟨W, hW⟩ := exists_valuationSubring_over_gaussRing M i0
  obtain ⟨c, ξ, hpt0, hmax, -, k, hk, μ, heq⟩ := supremumNorm_attained_one_holds l Ω κ F b M x P hX G
  set χ := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly
    with hχ
  have hm : χ.Monic := Matrix.charpoly_monic _
  have hroots : ∀ z, (χ.map (EvalTranscendentalInClosure M)).eval z = 0 → W.valuation z < 1 := by
    intro z hz
    obtain ⟨σ, hσ⟩ := exists_embedding_eq_of_charpoly_root M x P hX G z hz
    obtain ⟨j, hj⟩ := exists_comap_eq_gaussModel_valuationRing M i0 W hW σ
    rw [← hσ]
    by_cases hg0 : EvalAtGenerators M x G = 0
    · rw [hg0, map_zero, map_zero]; exact zero_lt_one
    have hσ0 : σ (EvalAtGenerators M x G) ≠ 0 := (_root_.map_ne_zero σ).2 hg0
    rw [valuation_lt_one_iff_inv_notMem₇ W hσ0, ← map_inv₀, hj]
    exact (valuation_lt_one_iff_inv_notMem₇ (M.V j) hg0).1 (hv j)
  have hcoef := vieta_valuation_coeff_lt_one_of_roots_lt_one W _ (hm.map _) hroots k (by rw [hm.natDegree_map]; exact hk)
  rw [coeff_map] at hcoef
  have hV : (M.V i0).valuation (aeval M.t (χ.coeff k)) < 1 := by
    rw [← coe_aeval_adjoinedTranscendental M]
    exact (valuation_algebraMap_lt_one_iff_gauss M i0 W hW _).1 hcoef
  have h1 := norm_coeff_lt_one_of_valuation_aeval_lt_one M i0 _ hV μ
  rw [heq] at h1
  have h2 : ‖b.j (EvalAtPoint G c ξ)‖ < 1 :=
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  intro c' ξ' hpt'
  exact lt_of_le_of_lt (hmax c' ξ' hpt') h2

end

theorem supNormIntegralityCriterion_holds (h0 : M0) : SupNormIntegralityCriterion := by
  intro l _ Ω κ F _ _ _ _ b M x P hX G
  exact ⟨fun h i => ev_mem_valuationRing_of_norm_val_le_one M x P hX G h i, norm_val_lt_one_of_valuation_ev_lt_one M h0 x P hX G⟩

end PadicSections.G.LocalCurveModels
