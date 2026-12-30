import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.EulerCharacteristicTateDuality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFieldsProofs.PointsAndUnitNorm
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Blk (weilToGalois recip)
open ArtinAllFields.EF.An (IsPt)
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {C : CompleteFieldOverPadicComplex p}

omit [PComplete p R] in
theorem isPoint_restrictToBase {ι : 𝕆 R →+* C} (pt : IsPoint ι) : IsPoint (restrictToBase ι) := by
  obtain ⟨M, ρ, r0, r1, le⟩ := pt
  refine ⟨M, ρ, r0, r1, fun k a ha => le k _ ?_⟩
  rw [BoundaryRing₂.max_eq, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ha

theorem bounded_ringHom_padicInt_eq (f : ℤ_[p] →+* C) (M : ℝ) (hM : ∀ a, ‖f a‖ ≤ M) : f = Blk.BlockBundleRank.EulerCharacteristicDuality.zp p C := by
  have hp : ‖(p : C)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (Blk.BlockBundleRank.EulerCharacteristicDuality.zp p C), Blk.BlockBundleRank.EulerCharacteristicDuality.norm_padicIntMap, PadicInt.norm_p]
  have hf : ∀ a, ‖f a‖ ≤ M * ‖a‖ := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    conv_lhs => rw [PadicInt.unitCoeff_spec ha, map_mul, map_pow, map_natCast, norm_mul, norm_pow, hp]
    rw [PadicInt.norm_eq_zpow_neg_valuation ha, zpow_neg, zpow_natCast, inv_pow]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  refine RingHom.coe_inj (PadicInt.denseRange_natCast.equalizer
    (AddMonoidHomClass.continuous_of_bound f M hf) Blk.BlockBundleRank.EulerCharacteristicDuality.continuous_padicIntMap (funext fun n => by simp))

omit [IsCNL R] in
theorem padicIntHom_eq {g : R →+* C} (M : ℝ) (hM : ∀ a, ‖g a‖ ≤ M) (a : ℤ_[p]) : g (padicIntHom p R a) = Blk.BlockBundleRank.EulerCharacteristicDuality.zp p C a :=
  DFunLike.congr_fun (bounded_ringHom_padicInt_eq (g.comp (padicIntHom p R)) M fun _ => hM _) a

theorem nrm_eq {K : PField p} [FiniteDimensional ℚ_[p] K] (w : Blk.weil K) (d : Blk.deg w.1 = 0) :
    LocalAtP.nrm C w = Blk.BlockBundleRank.EulerCharacteristicDuality.zp p C (fixingCyclotomicCharacter (weilToGalois w) : ℤ_[p]) := by
  refine congrArg (algebraMap (PadicAlgCl p) C) ?_
  simp only [Blk.mono, Pi.one_apply, zpow_one]
  rw [← Algebra.norm_eq_prod_embeddings, Blk.algNorm_recip, d, zpow_zero, mul_one]
  rfl

omit [PComplete p R] in
theorem cont_point {G : Type} [TopologicalSpace G] {e : R →+* C} (pt : IsPoint e) {z : G → R} (h : IsCont R z) :
    Continuous fun g => e (z g) := Metric.continuous_iff'.2 fun g ε e0 => by
  obtain ⟨M, ρ, r0, r1, le⟩ := pt
  obtain ⟨N, -, -, h⟩ := h
  obtain ⟨k, lt⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
  filter_upwards [h k g] with a m
  rw [dist_eq_norm, ← map_sub]
  rw [ringJacobson_eq_maximalIdeal] at m
  exact (le k _ (Submodule.smul_le.2 (fun b hb n _ => by simpa using Ideal.mul_mem_right n _ hb) m)).trans_lt lt

end ArtinAllFieldsProofs.PointsAndUnitNorm
