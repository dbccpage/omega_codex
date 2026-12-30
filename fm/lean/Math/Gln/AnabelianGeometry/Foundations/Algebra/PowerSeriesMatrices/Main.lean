import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzero
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesMatrices.ExtendToInvertible
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesMatrices.Nakayama
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesMatrices.DeterminantIdentity

namespace PadicSections
namespace G

theorem hLin_holds : PowerSeriesMinorNeZero := by
  intro hW k _ g p hp P hind hart
  classical
  let z0 : Fin p := ⟨0, by omega⟩
  let f : (Fin g × Fin (p - 1)) ⊕ Fin g → Fin g × Fin p :=
    Sum.elim (fun js => (js.1, FinPredSucc js.2)) (fun j => (j, z0))
  have hfs : Function.Surjective f := by
    rintro ⟨j, s⟩
    have hs2 := s.2
    by_cases hs : (s : ℕ) = 0
    · refine ⟨Sum.inr j, ?_⟩
      simp only [f, Sum.elim_inr, Prod.mk.injEq, true_and]
      ext; simp [z0, hs]
    · refine ⟨Sum.inl (j, ⟨(s : ℕ) - 1, by omega⟩), ?_⟩
      simp only [f, Sum.elim_inl, Prod.mk.injEq, true_and]
      ext; simp only [FinPredSucc]; omega
  let v : (Fin g × Fin (p - 1)) → ((Fin g × Fin (p - 1)) ⊕ Fin g → k) :=
    fun r a => MvPowerSeries.constantCoeff (P r (f a))
  have hv : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ
    have hμ0 := hind μ (fun js => by
      obtain ⟨a, rfl⟩ := hfs js
      have := congrFun hμ a
      simpa [v, Finset.sum_apply] using this)
    intro i
    rw [hμ0]
    rfl
  obtain ⟨w, hw⟩ := exists_isUnit_matrix_extend_of_linearIndependent v hv
  let Mf : Matrix ((Fin g × Fin (p - 1)) ⊕ Fin g) ((Fin g × Fin (p - 1)) ⊕ Fin g)
      (MvPowerSeries (Fin g) k) :=
    Matrix.of fun a b => Sum.elim (fun r => P r (f a)) (fun i => MvPowerSeries.C (w i a)) b
  have hU : IsUnit Mf.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have hm : (MvPowerSeries.constantCoeff (σ := Fin g) (R := k)).mapMatrix Mf =
        Matrix.of fun a b => Sum.elim v w b a := by
      ext a b
      rcases b with b | b <;> simp [Mf, v, MvPowerSeries.constantCoeff_C]
    rw [hm]
    exact (Matrix.isUnit_iff_isUnit_det _).1 hw
  let h : (Fin g × Fin (p - 1)) ⊕ Fin g → MvPowerSeries (Fin g) k := fun a => CoordinateSeriesVector (f a)
  let zz := Mf⁻¹.mulVec h
  have hz : Mf.mulVec zz = h := by
    simp only [zz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hh_inl : ∀ js, h (Sum.inl js) = 0 := by
    intro js
    simp [h, f, CoordinateSeriesVector, FinPredSucc]
  have hh_inr : ∀ j, h (Sum.inr j) = MvPowerSeries.X j := by
    intro j
    simp [h, f, CoordinateSeriesVector, z0]
  let Φ : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) k) :=
    Matrix.of fun i j => Mf⁻¹ (Sum.inr i) (Sum.inr j)
  have hy : (fun i => zz (Sum.inr i)) = Φ.mulVec (fun j => MvPowerSeries.X j) := by
    funext i
    simp [zz, Φ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hh_inl, hh_inr]
  have hσ : ∀ r, MvPowerSeries.constantCoeff (zz (Sum.inl r)) = 0 := by
    intro r
    simp only [zz, Matrix.mulVec, dotProduct, map_sum, map_mul]
    apply Finset.sum_eq_zero
    intro b _
    rcases b with b | b <;> simp [hh_inl, hh_inr, MvPowerSeries.constantCoeff_X]
  have heq : ∀ js, CoordinateSeriesVector js - ∑ r, zz (Sum.inl r) * P r js ∈
      Ideal.span (Set.range fun i => zz (Sum.inr i)) := by
    intro js
    obtain ⟨a, rfl⟩ := hfs js
    have e1 := congrFun hz a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Mf, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr] at e1
    have hc : ∑ r, zz (Sum.inl r) * P r (f a) = ∑ r, P r (f a) * zz (Sum.inl r) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have : CoordinateSeriesVector (f a) - ∑ r, zz (Sum.inl r) * P r (f a) =
        ∑ i, MvPowerSeries.C (w i a) * zz (Sum.inr i) := by
      rw [show CoordinateSeriesVector (f a) = h a from rfl, ← e1, hc]
      ring
    rw [this]
    exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have hI := hart (Ideal.span (Set.range fun i => zz (Sum.inr i)) ⊔ VariablesIdeal₂ k g ^ (p ^ g + 1))
    le_sup_right ⟨fun r => zz (Sum.inl r), hσ, fun js => Ideal.mem_sup_left (heq js)⟩
  have hN := HMax_pow_le_span_of_le_sup_nakayama g (p ^ g) _ hI
  have hΦ : Φ.det ≠ 0 := hW k g (p ^ g) Φ (fun i => by
    rw [← hy]
    apply hN
    exact Ideal.pow_mem_pow (show MvPowerSeries.X i ∈ VariablesIdeal₂ k g from Ideal.subset_span ⟨i, rfl⟩) _)
  let G := Matrix.of fun (r js : Fin g × Fin (p - 1)) => P r (js.1, FinPredSucc js.2)
  let Y : Matrix ((Fin g × Fin (p - 1)) ⊕ Fin g) ((Fin g × Fin (p - 1)) ⊕ Fin g)
      (MvPowerSeries (Fin g) k) :=
    Matrix.fromBlocks G.transpose 0 (Matrix.of fun (j : Fin g) r => P r (j, z0)) 1
  have hY : Y.det = G.det := by
    simp [Y, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose]
  have hcol : ∀ b r, Y b (Sum.inl r) = Mf b (Sum.inl r) := by
    rintro (b | b) r <;> simp [Y, Mf, G, f]
  have hone : ∀ b j, Y b (Sum.inr j) =
      (1 : Matrix ((Fin g × Fin (p - 1)) ⊕ Fin g) ((Fin g × Fin (p - 1)) ⊕ Fin g)
        (MvPowerSeries (Fin g) k)) b (Sum.inr j) := by
    rintro (b | b) j <;> simp [Y, Matrix.one_apply]
  show G.det ≠ 0
  rw [← hY, det_eq_det_mul_det_inv_block Mf Y hU hcol hone]
  exact mul_ne_zero hU.ne_zero hΦ

end G
end PadicSections
