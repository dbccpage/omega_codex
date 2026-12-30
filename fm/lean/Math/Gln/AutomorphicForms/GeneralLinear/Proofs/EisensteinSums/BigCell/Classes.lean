import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.UnipotentInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.WellDefined

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellClasses
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (blockDiag_mul₄ blockDiag_one₃)
open GeneralLinearForms.Proofs₂.EisensteinSectionWellDefined (map_decomposition_element_eq)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem exists_eq_unipotent_mul_block_of_mem_PQ (q : GL (Fin (i + l)) k) (hq : q ∈ RationalParabolicSubgroup k i l) : ∃ (u : Blk (i + l) i → k) (a : GL (Fin i) k) (d : GL (Fin l) k), q = uni u * bl a d := by
  induction hq using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨0, 1, 1, by rw [unipotentBlock_zero, blockDiag_one₃, one_mul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, a, d, rfl⟩ := hx
    obtain ⟨u', a', d', rfl⟩ := hy
    obtain ⟨u'', e⟩ := par_mul u u' a a' d d'
    exact ⟨u'', _, _, e⟩
  | inv x _ hx =>
    obtain ⟨u, a, d, rfl⟩ := hx
    obtain ⟨u'', e⟩ := par_inv u a d
    exact ⟨u'', _, _, e⟩
theorem unipotent_mul_block_mem_parabolic (u : Blk (i + l) i → k) (a : GL (Fin i) k) (d : GL (Fin l) k) : uni u * bl a d ∈ RationalParabolicSubgroup k i l := Subgroup.subset_closure ⟨u, a, d, rfl⟩

def io (ξ : Blk (i + l) l → k) : RationalParabolicCosets k i l := Quotient.mk _ (wb i l * uni ξ)
theorem out_eq (γ₀ : GL (Fin (i + l)) k) : ∃ q ∈ RationalParabolicSubgroup k i l, (Quotient.mk (QuotientGroup.rightRel (RationalParabolicSubgroup k i l)) γ₀).out = q * γ₀ := by
  have h : QuotientGroup.rightRel (RationalParabolicSubgroup k i l) (Quotient.mk (QuotientGroup.rightRel (RationalParabolicSubgroup k i l)) γ₀).out γ₀ := Quotient.mk_out γ₀
  rw [QuotientGroup.rightRel_apply] at h
  exact ⟨_, inv_mem h, by group⟩
theorem bigCell_class_injective (hU : BigCellFactorsUnique) : Function.Injective (io : (Blk (i + l) l → k) → RationalParabolicCosets k i l) := by
  intro ξ ξ' h
  have h1 : QuotientGroup.rightRel (RationalParabolicSubgroup k i l) (wb i l * uni ξ) (wb i l * uni ξ') := Quotient.exact h
  rw [QuotientGroup.rightRel_apply] at h1
  obtain ⟨u, a, d, e⟩ := exists_eq_unipotent_mul_block_of_mem_PQ _ h1
  have e2 : uni (0 : Blk (i + l) i → k) * bl 1 1 * wb i l * uni ξ' = uni u * bl a d * wb i l * uni ξ := by
    rw [← e, unipotentBlock_zero, blockDiag_one₃]; group
  exact (hU k i l _ _ _ _ _ _ _ _ e2).2.2.2.symm

theorem localComponent_rational₂ (hb : St_bas) (v : Pl k) {n : ℕ} (γ : GL (Fin n) k) : gv v (rat γ : G k n) = GeneralLinearGroup.map (algebraMap k (v.adicCompletion k)) γ := by
  apply Units.ext; apply Matrix.ext; intro a b
  show pv v (algebraMap k (Ad k) (γ.val a b)) = algebraMap k (v.adicCompletion k) (γ.val a b)
  exact ((hb k).alg (γ.val a b)).2.1 v

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → BigCellFactorsUnique → BigCellSectionWellDefined → BigCellSectionInvariance → St_big := by
  intro hb _ hm hU _ hI k _ _ i l S M b Φ Φ' z hS hne iΦ iΦ' g hg
  have hw : WeylConjugateBlockSwap := GeneralLinearForms.Proofs₂.BlockWeylConjugation.main hm
  have hu : UnipotentColumnIdentities := GeneralLinearForms.Proofs₂.UnipotentColumn.main hm
  have hQ := (hI k i l S M b Φ Φ' z hS).2.1 iΦ iΦ'
  unfold eis
  rw [← (bigCell_class_injective hU).tsum_eq (f := fun γ : RationalParabolicCosets k i l => sec S M b Φ Φ' z (rat γ.out * g))]
  · refine tsum_congr fun ξ => ?_
    obtain ⟨q, hq, e⟩ := out_eq (wb i l * uni ξ)
    show sec S M b Φ Φ' z (rat (Quotient.mk (QuotientGroup.rightRel (RationalParabolicSubgroup k i l)) (wb i l * uni ξ)).out * g) = _
    rw [e, map_mul, mul_assoc, hQ q hq]
  · intro γ hγ
    have h0 : sec S M b Φ Φ' z (rat γ.out * g) ≠ 0 := hγ
    have hD : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = rat γ.out * g := by
      by_contra hc
      exact h0 (by unfold sec; rw [dif_neg hc])
    obtain ⟨D, hD, e⟩ := hD
    obtain ⟨v, hv⟩ := hne
    have e1 := congrArg (GeneralLinearGroup.map (pv v)) e
    rw [map_decomposition_element_eq, map_mul] at e1
    have q1 : GeneralLinearGroup.map (pv v) D.κ = 1 := hD.2.2.1 v hv
    have q2 : GeneralLinearGroup.map (pv v) (rat γ.out : G k (i + l)) = GeneralLinearGroup.map (algebraMap k (v.adicCompletion k)) γ.out := localComponent_rational₂ hb v _
    rw [q1, mul_one, q2] at e1
    have ug : Uni (GeneralLinearGroup.map (pv v) g)⁻¹ := by
      have M' := hm (v.adicCompletion k) (i + l)
      exact (M'.z0 _).1.2 ((M'.qs 0).2.2 _ ((M'.z0 _).1.1 (hg v hv)))
    obtain ⟨a', d', ξ', e2⟩ := ex_uni hm hw hu _ ug (pv v ∘ D.x)
    have e3 : GeneralLinearGroup.map (algebraMap k (v.adicCompletion k)) γ.out =
        uni (pv v ∘ D.u) * bl (GeneralLinearGroup.map (pv v) D.a * a') (GeneralLinearGroup.map (pv v) D.d * d') * wb i l * uni ξ' := by
      rw [blockDiag_mul₄]
      calc GeneralLinearGroup.map (algebraMap k (v.adicCompletion k)) γ.out = GeneralLinearGroup.map (algebraMap k (v.adicCompletion k)) γ.out * GeneralLinearGroup.map (pv v) g * (GeneralLinearGroup.map (pv v) g)⁻¹ := by group
        _ = uni (pv v ∘ D.u) * bl (GeneralLinearGroup.map (pv v) D.a) (GeneralLinearGroup.map (pv v) D.d) * (wb i l * uni (pv v ∘ D.x) * (GeneralLinearGroup.map (pv v) g)⁻¹) := by rw [← e1]; group
        _ = _ := by rw [e2]; group
    have e4 := congrArg Units.val e3
    rw [bigCell_val_eq_fromBlocks] at e4
    set B := reindex finSumFinEquiv.symm (eC i l).symm γ.out.val with hB
    have hN : γ.out.val = reindex finSumFinEquiv (eC i l) (fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂) := by
      rw [fromBlocks_toBlocks, hB]; ext r s; simp
    have e5 : (GeneralLinearGroup.map (algebraMap k (v.adicCompletion k)) γ.out).val = reindex finSumFinEquiv (eC i l)
        (fromBlocks (B.toBlocks₁₁.map (algebraMap k _)) (B.toBlocks₁₂.map (algebraMap k _)) (B.toBlocks₂₁.map (algebraMap k _)) (B.toBlocks₂₂.map (algebraMap k _))) := by
      show γ.out.val.map (algebraMap k (v.adicCompletion k)) = _
      rw [hN, ← fromBlocks_map]; rfl
    rw [e5] at e4
    obtain ⟨_, _, h3, _⟩ := fromBlocks_inj.1 ((reindex finSumFinEquiv (eC i l)).injective e4)
    have hdet : IsUnit B.toBlocks₂₁.det := by
      rw [isUnit_iff_ne_zero]
      intro h00
      have h5 : (B.toBlocks₂₁.map (algebraMap k (v.adicCompletion k))).det = 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h00, map_zero]
      rw [h3] at h5
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero h5
    obtain ⟨a₀, e6⟩ := cell_of γ.out B.toBlocks₁₁ B.toBlocks₁₂ (B.toBlocks₂₁.nonsingInvUnit hdet) B.toBlocks₂₂ hN
    refine ⟨mx ((B.toBlocks₂₁.nonsingInvUnit hdet).inv * B.toBlocks₂₂), ?_⟩
    rw [← Quotient.out_eq γ]
    refine Quotient.sound ?_
    show QuotientGroup.rightRel (RationalParabolicSubgroup k i l) _ _
    rw [QuotientGroup.rightRel_apply]
    have : γ.out * (wb i l * uni (mx ((B.toBlocks₂₁.nonsingInvUnit hdet).inv * B.toBlocks₂₂)))⁻¹ = uni (GeneralLinearForms.Proofs₂.SectionParabolicEquivariance.mu (B.toBlocks₁₁ * (B.toBlocks₂₁.nonsingInvUnit hdet).inv)) * bl a₀ (B.toBlocks₂₁.nonsingInvUnit hdet) := by
      nth_rewrite 1 [e6]; group
    rw [this]; exact unipotent_mul_block_mem_parabolic _ _ _

end GeneralLinearForms.Proofs₂.BigCellClasses
