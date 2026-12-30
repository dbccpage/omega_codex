import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.ConjugateEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SimpleSupercuspidalElement
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : St_base → SimpleTypeNormalisingElement := by
  intro hb k _ _ m v δ ϖ hm hϖ
  have hB := hb.bas k
  have hm0 : 0 < m := by omega
  have hδ0 : δ.val ≠ 0 := δ.ne_zero
  have hϖ0 : ϖ.val ≠ 0 := ϖ.ne_zero
  have hn : ‖ϖ.val‖ = (q v)⁻¹ := by
    have := ((hB.nrm v ϖ.val).2.1 1).1 hϖ
    rw [this, _root_.zpow_neg, zpow_one]
  have hlt : ∀ z : v.adicCompletion k, ‖z‖ < 1 ↔ Valued.v z < 1 := by
    intro z
    have := ((hB.nrm v 1).2.2 z).1
    rw [norm_one, map_one] at this
    rw [← not_le, ← not_le, this]
  have h1 : ‖ϖ.val‖ < 1 := by
    rw [hlt, hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have h2 : ∀ z : v.adicCompletion k, ‖z‖ < 1 → ‖z‖ ≤ ‖ϖ.val‖ := fun z hz =>
    GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.le_unif hB v ϖ hϖ z ((hlt z).1 hz)
  have hdet := cyclicMatrix_det_pow hm0 (ϖ := ϖ.val) hδ0
  have hd0 : (MM m δ.val ϖ.val).det ≠ 0 := by
    intro h
    rw [h, zero_pow hm0.ne'] at hdet
    exact pow_ne_zero _ hϖ0 hdet.symm
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (MM m δ.val ϖ.val) hd0, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact cyclicMatrix_apply _ _ a b
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change MM m δ.val ϖ.val ^ m = _
    rw [cyclicMatrix_pow_eq_diagonal hm0 hδ0]
    unfold blockScalarDiagonal
    simp
  · change ‖(MM m δ.val ϖ.val).det‖ = _
    rw [← hn]
    have := congrArg norm hdet
    rw [norm_pow, norm_pow] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm0.ne').1 this
  · intro u x hx
    have hy := conj_entry hm0 hδ0 hϖ0 (GeneralLinearGroup.mkOfDetNeZero (MM m δ.val ϖ.val) hd0) x rfl
    refine ⟨⟨hx.1, inj_conj hm0 hδ0 hϖ0 h1 h2 u _ _ hy hx.2⟩, ?_⟩
    unfold chi GeneralLinearForms.SymmetricFunctions.sup
    rw [T_eq hm0 hδ0 hϖ0, T_eq hm0 hδ0 hϖ0, T_conj hm0 hδ0 hϖ0 _ _ hy]

end GeneralLinearForms.Proofs₂.SimpleSupercuspidalElement
