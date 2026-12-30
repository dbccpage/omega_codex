import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.WeakApproximation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightDensity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.GeneralLinearWeakApproximation (exists_mem_maximalCompact_of_norm_sub_one_lt pos_lb)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem nrm_le {E : Type} [NormedRing E] {A : Matrix (Fin n) (Fin n) E} {C : ℝ} (C0 : 0 ≤ C) (h : ∀ a b, ‖A a b‖ ≤ C) : ‖A‖ ≤ n * C := by
  lift C to NNReal using C0
  rw [linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun a _ => (Finset.sum_le_card_nsmul _ _ C fun b _ => h a b).trans_eq (by simp)

theorem approx (hb : AdeleComponentProperties k) (hs : St_sa) (T : Finset (Pl k)) (v₀ : Pl k) (hv₀ : v₀ ∈ T) (M : (Ad k)ˣ) (ε : ℝ) (hε : 0 < ε) (g : G k n) :
    ∃ γ, ‖(glInfiniteComponent (rat γ * g)).val - 1‖ ≤ ε ∧ ∀ v ∈ T, gv v (rat γ * g) ∈ KO v n ∧ ∀ a b, ‖((gv v (rat γ * g)).val - 1) a b‖ ≤ ‖pv v M.val‖ := by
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
  have hε' : 0 < ε / ((n + 1) * (1 + ‖(glInfiniteComponent g).val‖)) := by positivity
  choose ξ hξ using fun a b => AdelicWeakApproximation.weak_approximation_adele hb hs T ((g⁻¹).val a b) _ δ hε' hδ
  let A : Matrix (Fin n) (Fin n) k := fun a b => ξ a b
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
      have := ((hξ a c).2 v hv).le
      rw [norm_sub_rev] at this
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
  refine ⟨GeneralLinearGroup.mkOfDetNeZero A hA, ?_, fun v hv => ?_⟩
  · have e0 : (glInfiniteComponent (rat (GeneralLinearGroup.mkOfDetNeZero A hA) : G k n)).val = A.map (mixedEmbedding k) := by
      refine Matrix.ext fun a b => ?_
      exact (hb.alg (A a b)).1
    have e : (glInfiniteComponent (rat (GeneralLinearGroup.mkOfDetNeZero A hA) * g)).val - 1 = (A.map (mixedEmbedding k) - (glInfiniteComponent g⁻¹).val) * (glInfiniteComponent g).val := by
      rw [Matrix.sub_mul, ← Units.val_mul (glInfiniteComponent g⁻¹), ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_mul, Units.val_mul, e0]
    rw [e]
    have h1 : ‖A.map (mixedEmbedding k) - (glInfiniteComponent g⁻¹).val‖ ≤ n * (ε / ((n + 1) * (1 + ‖(glInfiniteComponent g).val‖))) := by
      refine nrm_le hε'.le fun a b => ?_
      have := (hξ a b).1
      rw [norm_sub_rev] at this
      exact this
    have h2 : (0 : ℝ) ≤ ‖(glInfiniteComponent g).val‖ := norm_nonneg _
    calc _ ≤ ‖A.map (mixedEmbedding k) - (glInfiniteComponent g⁻¹).val‖ * ‖(glInfiniteComponent g).val‖ := norm_mul_le _ _
      _ ≤ (n + 1) * (ε / ((n + 1) * (1 + ‖(glInfiniteComponent g).val‖))) * (1 + ‖(glInfiniteComponent g).val‖) := by
        refine mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (by linarith) hε'.le)) (by linarith) h2 (by positivity)
      _ = ε := by field_simp
  · obtain ⟨y, hy, hK⟩ := exists_mem_maximalCompact_of_norm_sub_one_lt hb v _ (key1 v hv)
    have e : gv v (rat (GeneralLinearGroup.mkOfDetNeZero A hA) * g) = y := by
      apply Units.ext
      rw [hy, map_mul, Units.val_mul]
      congr 1
    rw [e]
    exact ⟨hK, fun a b => by rw [hy]; exact (key v hv a b).trans (min_le_left _ _)⟩

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_sa → St_dens := by
  intro hq hb _ hc hs k _ _ n S g₀
  rw [mem_closure_iff_nhds]
  intro U hU
  have := (hq k).2.1
  obtain ⟨v₀⟩ : Nonempty (Pl k) := inferInstance
  obtain ⟨T, hT⟩ : ∃ T, T = insert v₀ S := ⟨_, rfl⟩
  have hST : ∀ v ∈ S, v ∈ T := fun v hv => hT ▸ Finset.mem_insert_of_mem hv
  have hV : {y : G k n | g₀ * y⁻¹ ∈ U} ∈ 𝓝 (1 : G k n) :=
    (continuous_const.mul continuous_inv : Continuous fun y : G k n => g₀ * y⁻¹).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨ε, M, hε, -, hN⟩ := (hc k n).nhd _ hV T
  obtain ⟨γ, a1, a2⟩ := approx (hb k) hs T v₀ (hT ▸ Finset.mem_insert_self _ _) M ε hε g₀
  obtain ⟨y, y1, y2⟩ := (hc k n).ex (glInfiniteComponent (rat γ * g₀)) (fun v => if v ∈ T then gv v (rat γ * g₀) else 1) (by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with v hv
    rw [if_neg (by simpa using hv)]; exact one_mem _)
  have hy : Near (T : Set (Pl k)) ε M y := by
    refine ⟨by rw [y1]; exact a1, fun v hv => by rw [y2, if_neg (by simpa using hv)], fun v => ?_⟩
    rw [y2]
    by_cases hv : v ∈ T
    · rw [if_pos hv]; exact a2 v hv
    · rw [if_neg hv]; exact ⟨one_mem _, fun a b => by simp⟩
  refine ⟨g₀ * y⁻¹, hN y hy, γ⁻¹, rat γ * g₀ * y⁻¹, ⟨?_, fun v hv => ?_⟩, ?_⟩
  · rw [map_mul, map_inv, y1, mul_inv_cancel]
  · rw [map_mul, map_inv, y2, if_pos (hST v hv), mul_inv_cancel]
  · rw [map_inv]; group

end GeneralLinearForms.Proofs₂.HeightDensity
