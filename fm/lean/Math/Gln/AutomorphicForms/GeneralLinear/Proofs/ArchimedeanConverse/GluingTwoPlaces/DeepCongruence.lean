import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Translation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.RowBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem cv0 (v : Pl k) : ArchimedeanConverse.cv v (0 : k) = 0 := by unfold ArchimedeanConverse.cv; rw [map_zero, map_zero]
theorem norm_cv_neg (v : Pl k) (x : k) : ‖ArchimedeanConverse.cv v (-x)‖ = ‖ArchimedeanConverse.cv v x‖ := by unfold ArchimedeanConverse.cv; rw [map_neg, map_neg, norm_neg]

theorem cong_of (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {T : Finset (Pl k)} {M : (Ad k)ˣ} (hM : IsIntegralAdele₂ M.val) (X : GL (Fin n) k)
    (h : ∀ v ∈ T, ∀ a b, ‖cv v ((X.val - 1) a b)‖ ≤ ‖pv v M.val‖) (h' : ∀ v ∈ T, ∀ a b, ‖cv v ((X⁻¹.val - 1) a b)‖ ≤ ‖pv v M.val‖) :
    Cong T M (rat X) := by
  intro v hv
  have e : ∀ (Y : GL (Fin n) k) a b, ((gv v (rat Y)).val - 1) a b = cv v ((Y.val - 1) a b) := by
    intro Y a b
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    show pv v (algebraMap k (Ad k) (Y.val a b)) - _ = pv v (algebraMap k (Ad k) _)
    split_ifs <;> simp
  have b1 : ∀ (Y : GL (Fin n) k), (∀ a b, ‖cv v ((Y.val - 1) a b)‖ ≤ ‖pv v M.val‖) → ∀ a b, ‖(gv v (rat Y)).val a b‖ ≤ 1 := by
    intro Y hY a b
    have : (gv v (rat Y)).val a b = ((gv v (rat Y)).val - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by
      rw [Matrix.sub_apply, sub_add_cancel]
    rw [this]
    refine (((hb.nrm v _).2.2 _).2).trans (max_le ?_ ?_)
    · rw [e]; exact (hY a b).trans (hM v)
    · rw [Matrix.one_apply]; split_ifs <;> simp
  refine ⟨(C.ko v _).2 fun a b => ⟨b1 X (h v hv) a b, ?_⟩, fun a b => by rw [e]; exact h v hv a b⟩
  have : (gv v (rat X)).inv = (gv v (rat X⁻¹)).val := by
    rw [map_inv, map_inv]; rfl
  rw [this]
  exact b1 X⁻¹ (h' v hv) a b

theorem cong_col (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k (m + 1)) {T : Finset (Pl k)} {M : (Ad k)ˣ} (hM : IsIntegralAdele₂ M.val) {r : Fin m → k} (hr : IsZeroModOn T M r) :
    Cong T M (rat (RankinSelbergDefinitions.col m r : GL (Fin (m + 1)) k)) := by
  have key : ∀ r : Fin m → k, IsZeroModOn T M r → ∀ v ∈ T, ∀ a b, ‖cv v (((RankinSelbergDefinitions.col m r : GL (Fin (m + 1)) k).val - 1) a b)‖ ≤ ‖pv v M.val‖ := by
    intro r hr v hv a b
    rw [Matrix.sub_apply, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, Matrix.one_apply, add_sub_cancel_left]
    split_ifs
    · exact hr v hv _
    · rw [cv0, norm_zero]; exact norm_nonneg _
  refine cong_of hb C hM _ (key r hr) ?_
  rw [GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.col_inv]
  exact key (-r) fun v hv a => by rw [Pi.neg_apply, norm_cv_neg]; exact hr v hv a

theorem cong_row (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k (m + 1)) (hblk : St_blk) {T : Finset (Pl k)} {M : (Ad k)ˣ} (hM : IsIntegralAdele₂ M.val) {r : Fin m → k} (hr : IsZeroModOn T M r) :
    Cong T M (rat (row r : GL (Fin (m + 1)) k)) := by
  have key : ∀ r : Fin m → k, IsZeroModOn T M r → ∀ v ∈ T, ∀ a b, ‖cv v (((row r : GL (Fin (m + 1)) k).val - 1) a b)‖ ≤ ‖pv v M.val‖ := by
    intro r hr v hv a b
    rw [Matrix.sub_apply, GeneralLinearForms.Proofs₂.GluingDensity.row_apply, Matrix.one_apply, add_sub_cancel_left]
    split_ifs
    · exact hr v hv _
    · rw [cv0, norm_zero]; exact norm_nonneg _
  refine cong_of hb C hM _ (key r hr) ?_
  rw [(hblk k m 1 r r).2.2.1]
  exact key (-r) fun v hv a => by rw [Pi.neg_apply, norm_cv_neg]; exact hr v hv a

theorem cong_mono {S T : Finset (Pl k)} {M M' : (Ad k)ˣ} (hs : S ⊆ T) (h : ∀ v ∈ S, ‖pv v M.val‖ ≤ ‖pv v M'.val‖) {y : G k n} (hy : Cong T M y) :
    Cong S M' y := fun v hv => ⟨(hy v (hs hv)).1, fun a b => ((hy v (hs hv)).2 a b).trans (h v hv)⟩

def Deep (T : Finset (Pl k)) (u u' : Pl k) (m₀ : G k m →₀ ℂ) (x₀ : G k m) (M : (Ad k)ˣ) : Prop :=
  ∀ P : G k (m + 1), Cong T M P → ∀ y ∈ m₀.support, ∀ v, v = u ∨ v = u' →
    (gv v (uh (x₀ * y)))⁻¹ * (gv v P)⁻¹ * gv v (uh (x₀ * y)) ∈ KO v (m + 1)

theorem deep_ex (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k (m + 1)) (hwap : CongruenceSubgroupWeakApproximation) (T : Finset (Pl k)) (u u' : Pl k) (hu : u ∈ T) (hu' : u' ∈ T)
    (m₀ : G k m →₀ ℂ) (x₀ : G k m) : ∃ ε : ℝ, 0 < ε ∧ ∀ M : (Ad k)ˣ, (∀ v ∈ T, ‖pv v M.val‖ ≤ ε) → Deep T u u' m₀ x₀ M := by
  choose e e0 he using fun (v : Pl k) (y : G k m) => exists_conj_mem_maximalCompact hb C v (gv v (uh (x₀ * y)))
  obtain ⟨ε, ε0, hε⟩ := fin_min m₀.support (fun y => min (e u y) (e u' y)) fun y _ => lt_min (e0 u y) (e0 u' y)
  refine ⟨ε, ε0, fun M hM P hP y hy v hv => ?_⟩
  have hvT : v ∈ T := by rcases hv with rfl | rfl <;> assumption
  have hle : ‖pv v M.val‖ ≤ e v y := by
    refine ((hM v hvT).trans (hε y hy)).trans ?_
    rcases hv with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hP' := ((hwap k (m + 1) T M).2.2 P).2 hP |>.1
  refine he v y _ (fun a b => ?_) fun a b => ?_
  · rw [← map_inv]; exact ((hP' v hvT).2 a b).trans hle
  · rw [inv_inv]; exact ((hP v hvT).2 a b).trans hle

end GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
