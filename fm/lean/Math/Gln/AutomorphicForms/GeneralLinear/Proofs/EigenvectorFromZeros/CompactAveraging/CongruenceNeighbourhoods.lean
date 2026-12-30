import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.CompactAveraging.UnipotentBlocks
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.ColumnAverageEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.ColumnCoordinates
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Cutoff.RowSplitting

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactAveragingTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_mono near_one)

section pure
variable {R : Type} [CommRing R] {m : ℕ}

theorem col_mul (x : Fin m → R) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin m) (j : Fin (m + 1)) :
    ((col m x : GL (Fin (m + 1)) R).val * B) i.castSucc j = B i.castSucc j + x i * B (Fin.last m) j := by
  rw [Matrix.mul_apply]
  simp_rw [GeneralLinearForms.Proofs₂.MatrixChangeOfRing.col_ap, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp
  · rw [Finset.sum_eq_single (Fin.last m)]
    · rw [dif_pos ⟨by simp, by simp⟩]; rfl
    · intro b _ hb
      rw [dif_neg (fun h => hb (Fin.ext (by simpa using h.2))), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_col (x : Fin m → R) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1)) (j : Fin m) :
    (B * (col m x : GL (Fin (m + 1)) R).val) i j.castSucc = B i j.castSucc := by
  rw [Matrix.mul_apply]
  simp_rw [GeneralLinearForms.Proofs₂.MatrixChangeOfRing.col_ap, mul_add]
  rw [Finset.sum_add_distrib]
  have : ∀ l : Fin (m + 1), (B i l * if h : l.val < m ∧ (j.castSucc : Fin (m + 1)).val = m then x ⟨l, h.1⟩ else 0) = 0 :=
    fun l => by rw [dif_neg (fun h => by have := j.2; simp at h; omega), mul_zero]
  rw [Finset.sum_eq_zero (fun l _ => this l), add_zero]
  simp

theorem up_cc (hM : St_mat) (a : GL (Fin m) R) (i j : Fin m) :
    (up m.le_succ a : GL (Fin (m + 1)) R).val i.castSucc j.castSucc = a.val i j := by
  rw [((hM R (m + 1)).up m m.le_succ a).2.2.2.2, dif_pos ⟨by simp, by simp⟩]; rfl

theorem up_lc (hM : St_mat) (a : GL (Fin m) R) (j : Fin m) :
    (up m.le_succ a : GL (Fin (m + 1)) R).val (Fin.last m) j.castSucc = 0 := by
  rw [((hM R (m + 1)).up m m.le_succ a).2.2.2.2, dif_neg (by simp), if_neg]
  exact (Fin.castSucc_lt_last j).ne'

theorem up_cl (hM : St_mat) (a : GL (Fin m) R) (i : Fin m) :
    (up m.le_succ a : GL (Fin (m + 1)) R).val i.castSucc (Fin.last m) = 0 := by
  rw [((hM R (m + 1)).up m m.le_succ a).2.2.2.2, dif_neg (by simp), if_neg]
  exact (Fin.castSucc_lt_last i).ne

theorem blockEmbed_last_last₃ (hM : St_mat) (a : GL (Fin m) R) :
    (up m.le_succ a : GL (Fin (m + 1)) R).val (Fin.last m) (Fin.last m) = 1 := by
  rw [((hM R (m + 1)).up m m.le_succ a).2.2.2.2, dif_neg (by simp), if_pos rfl]

theorem one_cc (i j : Fin m) : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.castSucc j.castSucc =
    (1 : Matrix (Fin m) (Fin m) R) i j := by simp [Matrix.one_apply]

theorem e_cc (hM : St_mat) (x : Fin m → R) (a : GL (Fin m) R) (i j : Fin m) :
    (col m x * up m.le_succ a : GL (Fin (m + 1)) R).val i.castSucc j.castSucc = a.val i j := by
  rw [Units.val_mul, col_mul, up_cc hM, up_lc hM, mul_zero, add_zero]

theorem e_cl (hM : St_mat) (x : Fin m → R) (a : GL (Fin m) R) (i : Fin m) :
    (col m x * up m.le_succ a : GL (Fin (m + 1)) R).val i.castSucc (Fin.last m) = x i := by
  rw [Units.val_mul, col_mul, up_cl hM, blockEmbed_last_last₃ hM, mul_one, zero_add]

theorem e_inv (hM : St_mat) (x : Fin m → R) (a : GL (Fin m) R) (i j : Fin m) :
    ((col m x * up m.le_succ a : GL (Fin (m + 1)) R)⁻¹).val i.castSucc j.castSucc = (a⁻¹).val i j := by
  rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (GeneralLinearForms.Proofs₂.UnipotentMeasureStepAverage.col_mul_neg (hM R (m + 1)) x), ← map_inv, Units.val_mul, mul_col, up_cc hM]

end pure

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem near_dn (hM : St_mat) (c : St_cmp) {S : Set (Pl k)} {M : (Ad k)ˣ} {x : Fin m → Ad k} {a : G k m}
    (h : Near S 0 M (col m x * uh a : G k (m + 1))) : Near S 0 M a ∧ ∀ v i, ‖pv v (x i)‖ ≤ ‖pv v M.val‖ := by
  have ev : ∀ v i j, (gv v a).val i j = (gv v (col m x * uh a : G k (m + 1))).val i.castSucc j.castSucc :=
    fun v i j => (congrArg (pv v) (e_cc hM x a i j)).symm
  have ev' : ∀ v i j, (gv v a).inv i j = (gv v (col m x * uh a : G k (m + 1))).inv i.castSucc j.castSucc :=
    fun v i j => by
      show ((gv v a)⁻¹).val i j = ((gv v (col m x * uh a : G k (m + 1)))⁻¹).val _ _
      rw [← map_inv, ← map_inv]
      exact (congrArg (pv v) (e_inv hM x a i j)).symm
  refine ⟨⟨?_, fun v hv => ?_, fun v => ⟨?_, fun i j => ?_⟩⟩, fun v i => ?_⟩
  · have : glInfiniteComponent a = 1 := Units.ext (Matrix.ext fun i j => by
      have e : (glInfiniteComponent a).val i j = (glInfiniteComponent (col m x * uh a : G k (m + 1))).val i.castSucc j.castSucc :=
        (congrArg pinf (e_cc hM x a i j)).symm
      rw [e, archComponent_eq_one_of_near_zero₃ h]; exact one_cc i j)
    rw [this]; simp
  · exact Units.ext (Matrix.ext fun i j => by rw [ev, h.2.1 v hv]; exact one_cc i j)
  · exact ((c k m).ko v _).2 fun i j => ⟨by rw [ev]; exact (((c k (m + 1)).ko v _).1 (h.2.2 v).1 _ _).1,
      by rw [ev']; exact (((c k (m + 1)).ko v _).1 (h.2.2 v).1 _ _).2⟩
  · have := (h.2.2 v).2 i.castSucc j.castSucc
    rwa [Matrix.sub_apply, ← ev, one_cc, ← Matrix.sub_apply] at this
  · have := (h.2.2 v).2 i.castSucc (Fin.last m)
    rw [Matrix.sub_apply, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne, sub_zero] at this
    have e : (gv v (col m x * uh a : G k (m + 1))).val i.castSucc (Fin.last m) = pv v (x i) :=
      congrArg (pv v) (e_cl hM x a i)
    rwa [e] at this

theorem near_adelicBlockEmbed (hM : St_mat) (c : St_cmp) {S : Set (Pl k)} {M : (Ad k)ˣ} {n : G k m} (h : Near S 0 M n) :
    Near S 0 M (uh n : G k (m + 1)) := by
  refine ⟨by rw [archComponent_adelicBlockEmbed, archComponent_eq_one_of_near_zero₃ h, map_one]; simp, fun v hv => by rw [localComponent_adelicBlockEmbed₂, h.2.1 v hv, map_one],
    fun v => ⟨?_, fun i j => ?_⟩⟩
  · rw [localComponent_adelicBlockEmbed₂]
    refine ((c k (m + 1)).ko v _).2 fun i j => ⟨?_, ?_⟩
    · rw [((hM _ (m + 1)).up m m.le_succ _).2.2.2.2]
      split_ifs
      · exact (((c k m).ko v _).1 (h.2.2 v).1 _ _).1
      · simp
      · simp
    · show ‖((up m.le_succ (gv v n))⁻¹).val i j‖ ≤ 1
      rw [← map_inv, ((hM _ (m + 1)).up m m.le_succ _).2.2.2.2]
      split_ifs
      · exact (((c k m).ko v _).1 (h.2.2 v).1 _ _).2
      · simp
      · simp
  · rw [localComponent_adelicBlockEmbed₂, Matrix.sub_apply, ((hM _ (m + 1)).up m m.le_succ _).2.2.2.2]
    by_cases e : i.val < m ∧ j.val < m
    · rw [dif_pos e]
      have := (h.2.2 v).2 ⟨i, e.1⟩ ⟨j, e.2⟩
      rw [Matrix.sub_apply] at this
      convert this using 3
      simp [Matrix.one_apply, Fin.ext_iff]
    · rw [dif_neg e, Matrix.one_apply, sub_self, norm_zero]; exact norm_nonneg _

end GeneralLinearForms.Proofs₂.CompactAveragingTheorem
