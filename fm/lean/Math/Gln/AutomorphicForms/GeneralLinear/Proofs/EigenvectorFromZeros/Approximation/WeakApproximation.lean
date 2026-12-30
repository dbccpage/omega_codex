import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.WeakApproximation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerTwoPlaces.Decomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicWeakApproximation₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.GeneralLinearWeakApproximation

theorem centreMirabolic_inv {K : Type} [Field K] {m : ℕ} (x : GL (Fin (m + 1)) K) (hx : HasLastRowZeroOffDiagonal x) : HasLastRowZeroOffDiagonal x⁻¹ := fun b hb => by
  have d0 := IwasawaMirabolicDecomposition.last_ne x hx
  have h1 : (x.val * x⁻¹.val) (Fin.last m) b = 0 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_ne (fun e => by rw [← e] at hb; simp at hb)]
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun c _ => by rw [hx c.castSucc (by simp), zero_mul]), zero_add] at h1
  exact (mul_eq_zero.1 h1).resolve_left d0

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → AdelicAnalysis.St_sa → MirabolicWeakApproximation := by
  intro kit _ hs k _ _ m T M g hg
  have hb := kit.bas k
  rcases T.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨1, fun b hb => by rw [Units.val_one, Matrix.one_apply_ne (fun e => by rw [← e] at hb; simp at hb)], fun v hv => absurd hv (Finset.notMem_empty v)⟩
  let S : Pl k → ℝ := fun v => 1 + ∑ a, ∑ b, ‖(gv v g).val a b‖
  have hS : ∀ v, 0 < S v := fun v => by positivity
  have hSe : ∀ v a b, ‖(gv v g).val a b‖ ≤ S v := fun v a b => by
    have h1 : ‖(gv v g).val a b‖ ≤ ∑ b, ‖(gv v g).val a b‖ :=
      Finset.single_le_sum (f := fun b => ‖(gv v g).val a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ b, ‖(gv v g).val a b‖ ≤ ∑ a, ∑ b, ‖(gv v g).val a b‖ :=
      Finset.single_le_sum (f := fun a => ∑ b, ‖(gv v g).val a b‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    show _ ≤ 1 + _
    linarith
  have hM : ∀ v, 0 < min ‖pv v M.val‖ (1 / 2) := fun v =>
    lt_min (norm_pos_iff.2 (M.isUnit.map (pv v)).ne_zero) (by norm_num)
  obtain ⟨δ, hδ, hδT⟩ := pos_lb T (fun v => min ‖pv v M.val‖ (1 / 2) / S v) fun v _ => div_pos (hM v) (hS v)
  choose ξ hξ using fun a b => AdelicWeakApproximation.weak_approximation_adele hb hs T ((g⁻¹).val a b) 1 δ one_pos hδ
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) k := fun a b => if a = Fin.last m ∧ b.val < m then 0 else ξ a b
  have key : ∀ v ∈ T, ∀ a b, ‖(A.map (algebraMap k (v.adicCompletion k)) * (gv v g).val - 1) a b‖ ≤
      min ‖pv v M.val‖ (1 / 2) := by
    intro v hv a b
    have e : A.map (algebraMap k (v.adicCompletion k)) * (gv v g).val - 1 =
        (A.map (algebraMap k (v.adicCompletion k)) - (gv v g⁻¹).val) * (gv v g).val := by
      rw [Matrix.sub_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    rw [e, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (hM v).le fun c _ => ?_
    rw [norm_mul]
    have h1 : ‖(A.map (algebraMap k (v.adicCompletion k)) - (gv v g⁻¹).val) a c‖ ≤ δ := by
      by_cases hac : a = Fin.last m ∧ c.val < m
      · have z : (gv v g⁻¹).val a c = 0 := by rw [map_inv, hac.1]; exact centreMirabolic_inv _ (hg.2 v hv) c hac.2
        rw [Matrix.sub_apply, z, Matrix.map_apply, show A a c = 0 from if_pos hac, map_zero, sub_zero, norm_zero]
        exact hδ.le
      · have := ((hξ a c).2 v hv).le
        rw [norm_sub_rev] at this
        rw [Matrix.sub_apply, Matrix.map_apply, show A a c = ξ a c from if_neg hac]
        exact this
    calc _ ≤ δ * S v := mul_le_mul h1 (hSe v c b) (norm_nonneg _) hδ.le
      _ ≤ min ‖pv v M.val‖ (1 / 2) / S v * S v := mul_le_mul_of_nonneg_right (hδT v hv) (hS v).le
      _ = _ := div_mul_cancel₀ _ (hS v).ne'
  have key1 : ∀ v ∈ T, ∀ a b, ‖(A.map (algebraMap k (v.adicCompletion k)) * (gv v g).val - 1) a b‖ < 1 :=
    fun v hv a b => ((key v hv a b).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hA : A.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy, -⟩ := exists_mem_maximalCompact_of_norm_sub_one_lt hb v₀ _ (key1 v₀ hv₀)
    have h1 : IsUnit (y.val).det := (Matrix.isUnit_iff_isUnit_det _).1 y.isUnit
    rw [hy, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, zero_mul] at h1
    exact not_isUnit_zero h1
  refine ⟨GeneralLinearGroup.mkOfDetNeZero A hA, fun b hb => (if_pos ⟨rfl, hb⟩ : A (Fin.last m) b = 0), fun v hv => ?_⟩
  obtain ⟨y, hy, hK⟩ := exists_mem_maximalCompact_of_norm_sub_one_lt hb v _ (key1 v hv)
  have e : gv v (rat (GeneralLinearGroup.mkOfDetNeZero A hA) * g) = y := by
    apply Units.ext
    rw [hy, map_mul, Units.val_mul]
    congr 1
  rw [e]
  exact ⟨hK, fun a b => by rw [hy]; exact (key v hv a b).trans (min_le_left _ _)⟩

end GeneralLinearForms.Proofs₂.MirabolicWeakApproximation₂
