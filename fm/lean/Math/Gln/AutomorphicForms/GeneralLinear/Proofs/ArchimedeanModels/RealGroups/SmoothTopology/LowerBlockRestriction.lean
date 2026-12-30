import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.LowerBlockVectorFields

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LowerBlockRestriction
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries

theorem dR_comp_blH {𝕜 : Type} [RCLike 𝕜] {l : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X))
    (p : Fin l × Fin l × Bool) (v : X) : vectorDerivative (R.comp blockOneEmbedding) p v = vectorDerivative R (lw p.1, lw p.2.1, p.2.2) v := by
  simp only [vectorDerivative, MonoidHom.comp_apply]
  congr 1
  funext t
  rw [lowerBlock_exp_single_unit]

theorem main : LowerBlockRestrictionSmooth := by
  intro 𝕜 _ l X _ _ R 𝒱 𝔑 hR
  refine ⟨?_, fun v _ p => dR_comp_blH R p v⟩
  refine ⟨fun v hv g => hR.tr v hv _, fun v hv p => ?_, fun v hv v' hv' a p => ?_, hR.nb, hR.nm, hR.nl, fun v hv N B p h => ?_, fun N => ?_,
    fun ℓ hℓ v hv => ?_⟩
  · rw [dR_comp_blH]; exact hR.fl v hv _
  · rw [dR_comp_blH, dR_comp_blH, dR_comp_blH]; exact hR.dl v hv v' hv' a _
  · rw [dR_comp_blH]; exact hR.nd v hv N B _ h
  · obtain ⟨K, M, h⟩ := hR.ng N
    exact ⟨K, M, fun v hv B g C hC hg hB => h v hv B _ C hC (size_lowerBlock hC hg) hB⟩
  · obtain ⟨h1, h2⟩ := hR.smoothAtAndDerivativeEq ℓ hℓ v hv
    refine ⟨smoothAt_comp_blockOneEmbedding h1, fun p g => ?_⟩
    rw [dR_comp_blH]
    exact (realField_comp_blockOneEmbedding (fun g => ℓ (R g v)) p g).trans (h2 _ _)

end GeneralLinearForms.Proofs₂.LowerBlockRestriction
