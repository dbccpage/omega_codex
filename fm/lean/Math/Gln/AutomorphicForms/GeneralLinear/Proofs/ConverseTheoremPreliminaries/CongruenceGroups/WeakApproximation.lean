import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.WeakAdditive
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Moduli
import Gln.AutomorphicForms.GeneralLinear.Proofs.FinitePlaces.ResidueField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GeneralLinearWeakApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem one_le (v : Pl k) (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ 1 := by
  by_cases h : a = b
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem lt_one (hb : AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) (h : ‖x‖ < 1) : Valued.v x < 1 := by
  by_contra h'
  have := ((hb.nrm v 1).2.2 x).1.2 (by simpa using not_lt.1 h')
  rw [norm_one] at this; exact absurd h (not_lt.2 this)

theorem exists_mem_maximalCompact_of_norm_sub_one_lt (hb : AdeleComponentProperties k) (v : Pl k) (B : Matrix (Fin n) (Fin n) (v.adicCompletion k))
    (h : ∀ a b, ‖(B - 1) a b‖ < 1) : ∃ y : GL (Fin n) (v.adicCompletion k), y.val = B ∧ y ∈ KO v n := by
  have hB : ∀ a b, B a b ∈ v.adicCompletionIntegers k := fun a b => by
    rw [← (hb.nrm v _).1]
    have e : B a b = (B - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b).le (one_le v a b))
  let B' : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := fun a b => ⟨B a b, hB a b⟩
  have hm : B'.map (IsLocalRing.residue _) = 1 := by
    ext a b
    rw [Matrix.map_apply, ← sub_eq_zero]
    have e1 : (1 : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField (v.adicCompletionIntegers k))) a b =
        IsLocalRing.residue _ ((1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k)) a b) := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    rw [e1, ← map_sub, CompletedIntegersResidueField.res_zero]
    refine lt_one hb v _ ?_
    have e2 : ((B' a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k)) a b :
        v.adicCompletionIntegers k) : v.adicCompletion k) = (B - 1) a b := by
      by_cases hab : a = b
      · subst hab; simp [B']
      · simp [Matrix.one_apply_ne hab, B']
    rw [e2]; exact h a b
  have hu : IsUnit B'.det := by
    apply isUnit_of_map_unit (IsLocalRing.residue _)
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hm, det_one]; exact isUnit_one
  refine ⟨GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype (B'.nonsingInvUnit hu), ?_, ⟨_, rfl⟩⟩
  ext a b; rfl

theorem cong_one (T : Finset (Pl k)) (M : (Ad k)ˣ) : Cong T M (1 : G k n) := fun v _ => by
  rw [map_one]; exact ⟨one_mem _, fun a b => by simp⟩

theorem cong_inv (hb : AdeleComponentProperties k) (T : Finset (Pl k)) (M : (Ad k)ˣ) (g : G k n) (h : Cong T M g) :
    Cong T M g⁻¹ := fun v hv => by
  rw [map_inv]
  exact ⟨inv_mem (h v hv).1, AdelicGroupComponents.norm_inv_sub_one_le_of_integral hb v _ (h v hv).1 (norm_nonneg _) (h v hv).2⟩

theorem cong_mul (hc : AdelicGLComponentProperties k n) (T : Finset (Pl k)) (M : (Ad k)ˣ) (g h : G k n) (hg : Cong T M g)
    (hh : Cong T M h) : Cong T M (g * h) := fun v hv => by
  rw [map_mul]
  refine ⟨mul_mem (hg v hv).1 (hh v hv).1, fun a b => ?_⟩
  have e : ((gv v g * gv v h).val - 1) = ((gv v g).val - 1) * (gv v h).val + ((gv v h).val - 1) := by
    rw [Units.val_mul, Matrix.sub_mul, Matrix.one_mul]; abel
  rw [e, Matrix.add_apply, Matrix.mul_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hh v hv).2 a b))
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun c _ =>
    (norm_mul_le_of_le ((hg v hv).2 a c) (((hc.ko v _).1 (hh v hv).1 c b).1)).trans (by rw [mul_one])

theorem clo (v : Pl k) (f : GL (Fin n) (v.adicCompletion k) → v.adicCompletion k) (hf : Continuous f) (r : ℝ)
    (hr : 0 < r) : IsClopen {y | ‖f y‖ ≤ r} := by
  have : {y | ‖f y‖ ≤ r} = f ⁻¹' Metric.closedBall 0 r := by ext y; simp
  rw [this]; exact (IsUltrametricDist.isClopen_closedBall 0 hr.ne').preimage hf

theorem clopen (hc : AdelicGLComponentProperties k n) (T : Finset (Pl k)) (M : (Ad k)ˣ) : IsClopen {g : G k n | Cong T M g} := by
  have e : {g : G k n | Cong T M g} = ⋂ v ∈ T, gv v ⁻¹' ((⋂ a, ⋂ b, ({y | ‖y.val a b‖ ≤ 1} ∩ {y | ‖y.inv a b‖ ≤ 1})) ∩
      ⋂ a, ⋂ b, {y | ‖(y.val - 1) a b‖ ≤ ‖pv v M.val‖}) := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Cong, hc.ko]
  rw [e]
  refine isClopen_biInter_finset fun v _ => IsClopen.preimage ?_ (hc.cont.2.2 v)
  have hM : 0 < ‖pv v M.val‖ := norm_pos_iff.2 (M.isUnit.map (pv v)).ne_zero
  have c1 : ∀ a b, Continuous fun y : GL (Fin n) (v.adicCompletion k) => y.val a b := fun a b =>
    Units.continuous_val.matrix_elem a b
  have c2 : ∀ a b, Continuous fun y : GL (Fin n) (v.adicCompletion k) => y.inv a b := fun a b =>
    Continuous.matrix_elem (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) (v.adicCompletion k))) a b
  refine IsClopen.inter ?_ ?_
  · exact isClopen_iInter_of_finite fun a => isClopen_iInter_of_finite fun b =>
      (clo v _ (c1 a b) 1 one_pos).inter (clo v _ (c2 a b) 1 one_pos)
  · exact isClopen_iInter_of_finite fun a => isClopen_iInter_of_finite fun b =>
      clo v (fun y => (y.val - 1) a b) ((c1 a b).sub continuous_const) _ hM

theorem pos_lb {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ f i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, h0, h⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min δ (f a), lt_min h0 (hf a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

theorem approx (hb : AdeleComponentProperties k) (hs : St_sa) (T : Finset (Pl k)) (M : (Ad k)ˣ) (g : G k n) :
    ∃ γ, Cong T M (rat γ * g) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨1, fun v hv => absurd hv (Finset.notMem_empty v)⟩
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
  refine ⟨GeneralLinearGroup.mkOfDetNeZero A hA, fun v hv => ?_⟩
  obtain ⟨y, hy, hK⟩ := exists_mem_maximalCompact_of_norm_sub_one_lt hb v _ (key1 v hv)
  have e : gv v (rat (GeneralLinearGroup.mkOfDetNeZero A hA) * g) = y := by
    apply Units.ext
    rw [hy, map_mul, Units.val_mul]
    congr 1
  rw [e]
  exact ⟨hK, fun a b => by rw [hy]; exact (key v hv a b).trans (min_le_left _ _)⟩

theorem main : St_base → CongruenceSubgroupWeakApproximation := fun h k _ _ n T M =>
  ⟨clopen (h.cmp k n) T M, cong_one T M, fun g => ⟨approx (h.bas k) h.sa T M g, fun hg =>
    ⟨cong_inv (h.bas k) T M g hg, fun x hx => cong_mul (h.cmp k n) T M g x hg hx⟩⟩⟩

end GeneralLinearForms.Proofs₂.GeneralLinearWeakApproximation
