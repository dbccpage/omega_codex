import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.ParabolicMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K]

theorem bn_sz_mul_sz_bl {i l : ℕ} (A : GL (Fin i) K) (D : GL (Fin l) K) : HasEntriesBoundedBy (sz A * sz D) (bl A D) := by
  have hA := one_le_sz' A
  have hD := one_le_sz' D
  have hA' : ∀ a b, ‖A.val a b‖ ≤ sz A * sz D ∧ ‖A.inv a b‖ ≤ sz A * sz D := fun a b =>
    ⟨(sz_ge A a b).1.trans (le_mul_of_one_le_right (by linarith) hD),
     (sz_ge A a b).2.trans (le_mul_of_one_le_right (by linarith) hD)⟩
  have hD' : ∀ a b, ‖D.val a b‖ ≤ sz A * sz D ∧ ‖D.inv a b‖ ≤ sz A * sz D := fun a b =>
    ⟨(sz_ge D a b).1.trans (le_mul_of_one_le_left (by linarith) hA),
     (sz_ge D a b).2.trans (le_mul_of_one_le_left (by linarith) hA)⟩
  have h0 : (0 : ℝ) ≤ sz A * sz D := by nlinarith
  intro k m
  show ‖reindex finSumFinEquiv finSumFinEquiv (fromBlocks A.val 0 0 D.val) k m‖ ≤ _ ∧
    ‖reindex finSumFinEquiv finSumFinEquiv (fromBlocks A.inv 0 0 D.inv) k m‖ ≤ _
  rw [reindex_apply, reindex_apply, submatrix_apply, submatrix_apply]
  rcases finSumFinEquiv.symm k with a | a <;> rcases finSumFinEquiv.symm m with b | b
  · simpa using hA' a b
  · simpa using h0
  · simpa using h0
  · simpa using hD' a b

def LeviZetaIntegrand {i l : ℕ} (Φ : GL (Fin (i + l)) K → ℂ) (s : ℂ) (a : Mx i K) (d : Mx l K) : ℂ :=
  ex0 Φ (of.symm (bm a 0 d)) * exp ((s - ((i + l : ℕ) + 1) / 2) * Real.log ‖(of (of.symm (bm a 0 d))).det‖)

theorem unit_ad {i l : ℕ} (hbl : BlockMatrixIdentities K i l) (a : Mx i K) (y : Fin i → Fin l → K) (d : Mx l K)
    (h : IsUnit (of (of.symm (bm a y d)))) : IsUnit (of a) ∧ IsUnit (of d) := by
  have := (isUnit_iff_isUnit_det _).1 h
  rw [Equiv.apply_symm_apply, hbl.det] at this
  exact ⟨(isUnit_iff_isUnit_det _).2 (IsUnit.mul_iff.1 this).1, (isUnit_iff_isUnit_det _).2 (IsUnit.mul_iff.1 this).2⟩

theorem pw {i l : ℕ} (hbl : BlockMatrixIdentities K i l) (Φ : GL (Fin (i + l)) K → ℂ) (hinv : ∀ (u : Blk (i + l) i → K) x, Φ (uni u * x) = Φ x)
    (Ψ0 : Mx (i + l) K → ℂ) (s : ℂ) (a : Mx i K) (y : Fin i → Fin l → K) (d : Mx l K) :
    zf Φ Ψ0 s (of.symm (bm a y d)) = LeviZetaIntegrand Φ s a d * Ψ0 (of.symm (bm a y d)) := by
  have hdet : (bm a y d).det = (bm a 0 d).det := by rw [hbl.det, hbl.det]
  have hiff : IsUnit (of (of.symm (bm a y d))) ↔ IsUnit (of (of.symm (bm a 0 d))) := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, hdet]
  have hex : ex0 Φ (of.symm (bm a y d)) = ex0 Φ (of.symm (bm a 0 d)) := by
    unfold ex0
    by_cases h : IsUnit (of (of.symm (bm a y d)))
    · have h0 := hiff.1 h
      rw [dif_pos h, dif_pos h0]
      obtain ⟨ha, hd⟩ := unit_ad hbl a y d h
      obtain ⟨hv, -, hu, -⟩ := hbl.val ha.unit hd.unit
      obtain ⟨u, hu⟩ := hu y
      have e0 : h0.unit = bl ha.unit hd.unit := Units.ext (by rw [IsUnit.unit_spec, hv]; simp only [IsUnit.unit_spec, Equiv.apply_symm_apply]; rfl)
      have e1 : h.unit = uni u * bl ha.unit hd.unit := Units.ext (by rw [IsUnit.unit_spec, hu]; simp only [IsUnit.unit_spec, Equiv.apply_symm_apply]; rfl)
      rw [e0, e1, hinv]
    · rw [dif_neg h, dif_neg (fun h0 => h (hiff.2 h0))]
  unfold zf LeviZetaIntegrand
  rw [hex, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hdet]
  ring

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
