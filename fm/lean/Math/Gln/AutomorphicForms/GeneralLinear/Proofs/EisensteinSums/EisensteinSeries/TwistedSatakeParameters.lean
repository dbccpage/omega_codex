import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Decompositions
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.LogNormDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk (logNormDet_mul₄)

theorem esymm_scale (A : Multiset ℂ) (c : ℂ) (j : ℕ) : (A.map (· * c)).esymm j = c ^ j * A.esymm j := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun s hs => ?_)
  have hc : s.card = j := (Multiset.mem_powersetCard.1 hs).2
  simp only [Function.comp]
  rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, hc, mul_comm]

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.St_cos → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → DetTwistSatake := by
  intro hq hcos hb hc hl k _ _ n u F A z hs
  have q0 : (0 : ℝ) < q u := by have := (hq k).1 u; positivity
  refine ⟨by rw [Multiset.card_map]; exact hs.1, fun κ hκ g => ?_, fun ϖ hϖ j hj g => ?_⟩
  · simp only
    rw [logNormDet_mul₄ hl, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_jFin_eq_zero (hc k n) (hl k) u κ (GeneralLinearForms.GodementJacquet.TotallyRealIwasawaDecomposition.norm_det_eq_one_of_mem_KO₄ (hb k) u κ hκ), add_zero, hs.2.1 κ hκ]
  · obtain ⟨Uc, _, hbij⟩ := hcos k u n j ϖ hϖ hj
    have fin : (MulAction.orbit (KO u n) ((blockScalarDiagonal j ϖ : GL (Fin n) _) : _ ⧸ KO u n)).Finite := by
      rw [← hbij.image_eq]
      refine Set.Finite.image _ ?_
      refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_univ (α := Finset (Fin n))) fun I _ => ((Uc I).finite_toSet.image fun x => (I, x))) ?_
      rintro ⟨I, x⟩ hx
      exact Set.mem_biUnion (Set.mem_univ I) ⟨x, hx.2, rfl⟩
    have hn : ‖ϖ.val‖ = (q u : ℝ)⁻¹ := by
      have := ((( hb k).nrm u ϖ.val).2.1 1).1 hϖ
      rw [this, _root_.zpow_neg, zpow_one]
    have ld : ∀ h ∈ MulAction.orbit (KO u n) ((blockScalarDiagonal j ϖ : GL (Fin n) _) : _ ⧸ KO u n), lnd (finitePlaceEmbedding u h.out : G k n) = -(j * Real.log (q u)) := by
      rintro h ⟨κ, rfl⟩
      obtain ⟨κ', e⟩ := QuotientGroup.mk_out_eq_mul (KO u n) (κ.val * blockScalarDiagonal j ϖ)
      have e' : (κ • ((blockScalarDiagonal j ϖ : GL (Fin n) _) : _ ⧸ KO u n)).out = κ.val * blockScalarDiagonal j ϖ * κ'.val := e
      rw [e', GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_jFin_eq_log_norm_det (hc k n) (hl k), map_mul, map_mul, GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ hj, Units.val_mul, Units.val_mul, norm_mul, norm_mul, Units.val_pow_eq_pow_val, norm_pow,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply, GeneralLinearForms.GodementJacquet.TotallyRealIwasawaDecomposition.norm_det_eq_one_of_mem_KO₄ (hb k) u _ κ.2, GeneralLinearForms.GodementJacquet.TotallyRealIwasawaDecomposition.norm_det_eq_one_of_mem_KO₄ (hb k) u _ κ'.2, hn, one_mul, mul_one,
        Real.log_pow, Real.log_inv]; ring
    have hh0 := hs.2.2 ϖ hϖ j hj g
    unfold hecke at hh0 ⊢
    have e1 : ∑ᶠ h ∈ MulAction.orbit (KO u n) ((blockScalarDiagonal j ϖ : GL (Fin n) _) : _ ⧸ KO u n), (fun g => exp (-z * lnd g) * F g) (g * finitePlaceEmbedding u h.out) =
        ∑ᶠ h ∈ MulAction.orbit (KO u n) ((blockScalarDiagonal j ϖ : GL (Fin n) _) : _ ⧸ KO u n), (exp (-z * lnd g) * ((q u : ℂ) ^ z) ^ j) * F (g * finitePlaceEmbedding u h.out) := by
      refine finsum_mem_congr rfl fun h hh' => ?_
      simp only
      rw [logNormDet_mul₄ hl, ld h hh']
      congr 1
      rw [← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero (by exact_mod_cast q0.ne'), ← Complex.exp_add]
      congr 1
      have : Complex.log (q u : ℂ) = (Real.log (q u) : ℝ) := by
        rw [Complex.ofReal_log q0.le]
      rw [this]; push_cast; ring
    rw [finsum_mem_eq_finite_toFinset_sum _ fin] at hh0
    rw [e1, finsum_mem_eq_finite_toFinset_sum _ fin, ← Finset.mul_sum, hh0, esymm_scale]; ring

end GeneralLinearForms.Proofs₂.TwistedSatakeParameters
