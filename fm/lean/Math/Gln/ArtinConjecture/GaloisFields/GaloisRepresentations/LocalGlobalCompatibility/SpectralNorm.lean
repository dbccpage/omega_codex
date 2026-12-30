import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.HeckeStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
noncomputable section
namespace ArtinGaloisProofs.SpectralNormExtension

variable {x y : LocalCorrespondence.LF}

theorem f_le (e : LocalCorrespondence.Ext x y) {a : x.K} (ha : ‖a‖ ≤ 1) : ‖e.f a‖ ≤ 1 := by
  by_contra h
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (e.cont.continuousAt (x := (0 : x.K))) 1 one_pos
  obtain ⟨c, hc0, hcδ⟩ := NormedField.exists_norm_lt x.K hδ
  have hcn : 0 < ‖e.f c‖ := norm_pos_iff.2 ((map_ne_zero e.f).2 (norm_pos_iff.1 hc0))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖e.f c‖) (not_le.1 h)
  have h2 := hd (x := a ^ k * c) (by
    rw [dist_zero_right, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans_lt hcδ)
  simp only [map_zero, dist_zero_right, map_mul, map_pow, norm_mul, norm_pow] at h2
  rw [div_lt_iff₀ hcn] at hk
  exact absurd h2 (not_lt.2 hk.le)

theorem f_lt (e : LocalCorrespondence.Ext x y) {a : x.K} (ha : ‖a‖ < 1) : ‖e.f a‖ < 1 := by
  have h : Filter.Tendsto (fun n : ℕ => e.f (a ^ n)) Filter.atTop (nhds 0) := by
    have := (e.cont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha)
    rwa [map_zero] at this
  simp only [map_pow] at h
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 h

theorem spectralNorm_le_one_of_ext (e : LocalCorrespondence.Ext x y) {w : x.Kb} (hw : spectralNorm x.K x.Kb w ≤ 1) :
    spectralNorm y.K y.Kb (e.b w) ≤ 1 := by
  have hm : (minpoly x.K w).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral w)
  have hc := (spectralValue_le_one_iff hm).1 hw
  have hQ : aeval (e.b w) ((minpoly x.K w).map e.f) = 0 := by
    have hh : (algebraMap y.K y.Kb).comp e.f = (e.b : x.Kb →+* y.Kb).comp (algebraMap x.K x.Kb) :=
      RingHom.ext fun a => (e.comm a).symm
    rw [aeval_def, eval₂_map, hh, show e.b w = (e.b : x.Kb →+* y.Kb) w from rfl, ← hom_eval₂, ← aeval_def,
      minpoly.aeval, map_zero]
  refine (norm_root_le_spectralValue (f := spectralAlgNorm y.K y.Kb) isPowMul_spectralNorm
    isNonarchimedean_spectralNorm (hm.map e.f) hQ).trans ((spectralValue_le_one_iff (hm.map e.f)).2 fun n => ?_)
  rw [coeff_map]
  exact f_le e (hc n)

theorem spectralNorm_lt_one_of_ext (e : LocalCorrespondence.Ext x y) {w : x.Kb} (hw : spectralNorm x.K x.Kb w < 1) :
    spectralNorm y.K y.Kb (e.b w) < 1 := by
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt x.K one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc0 hw
  let k := n + 1
  have hk : spectralNorm x.K x.Kb w ^ k ≤ ‖c‖ := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg (spectralNorm_nonneg _) _) hw.le).trans hn.le
  have h1 : spectralMulAlgNorm x.K x.Kb (algebraMap x.K x.Kb c⁻¹ * w ^ k) ≤ 1 := by
    rw [map_mul, map_pow, spectralMulAlgNorm_def, spectralMulAlgNorm_def, spectralNorm_extends, norm_inv]
    exact inv_mul_le_one_of_le₀ hk (norm_nonneg _)
  have h2 : spectralMulAlgNorm y.K y.Kb (e.b (algebraMap x.K x.Kb c⁻¹ * w ^ k)) ≤ 1 := spectralNorm_le_one_of_ext e h1
  rw [map_mul, map_pow, e.comm, map_mul, map_pow, spectralMulAlgNorm_def, spectralMulAlgNorm_def,
    spectralNorm_extends, map_inv₀, norm_inv] at h2
  have hfc : 0 < ‖e.f c‖ := norm_pos_iff.2 ((map_ne_zero e.f).2 (norm_pos_iff.1 hc0))
  rw [inv_mul_le_iff₀ hfc, mul_one] at h2
  exact (pow_lt_one_iff_of_nonneg (spectralNorm_nonneg _) n.succ_ne_zero).1 (h2.trans_lt (f_lt e hc1))

end ArtinGaloisProofs.SpectralNormExtension

open ArtinGaloisProofs.SpectralNormExtension in
theorem ArtinGalois.Fam.HeckeWeakInduction.spectralNormLtOneExtension_holds : ArtinGalois.Fam.HeckeWeakInduction.SpectralNormLtOneExtension := by
  unfold ArtinGalois.Fam.HeckeWeakInduction.SpectralNormLtOneExtension
  intro x y e z
  obtain ⟨w, rfl⟩ := e.b.surjective z
  rw [e.b.symm_apply_apply]
  refine ⟨spectralNorm_lt_one_of_ext e, fun h => ?_⟩
  by_contra hw
  have h1 : spectralMulAlgNorm x.K x.Kb w⁻¹ ≤ 1 := by
    rw [map_inv₀, spectralMulAlgNorm_def]
    exact inv_le_one_of_one_le₀ (not_lt.1 hw)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw (by rw [spectralNorm_zero]; exact one_pos)
  have h2 : spectralMulAlgNorm y.K y.Kb (e.b w⁻¹) ≤ 1 := spectralNorm_le_one_of_ext e h1
  rw [map_inv₀, map_inv₀, spectralMulAlgNorm_def,
    inv_le_one₀ (spectralNorm_zero_lt ((map_ne_zero e.b).2 hw0) (Algebra.IsAlgebraic.isAlgebraic _))] at h2
  exact absurd h (not_lt.2 h2)

end
