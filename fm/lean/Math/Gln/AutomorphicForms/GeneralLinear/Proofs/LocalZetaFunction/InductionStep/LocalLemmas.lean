import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.UnipotentMeansShear
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaInductionStep₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (cell_l0 bigCell_last_succ_entry eB)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (blockDiag_one₃)
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ}

theorem row_ne (x : GL (Fin (n + 1)) (v.adicCompletion k)) : ∃ l, lr x l ≠ 0 := by
  by_contra hc
  push Not at hc
  have : (x * x⁻¹).val (Fin.last n) (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (v.adicCompletion k)) (Fin.last n) (Fin.last n) := by rw [mul_inv_cancel]; rfl
  rw [Units.val_mul, mul_apply, Finset.sum_eq_zero fun l _ => by rw [show x.val (Fin.last n) l = 0 from hc l, zero_mul], one_apply_eq] at this
  exact zero_ne_one this

theorem lastRowSmall_of_eq_zero {ε : ℝ} (hε : 0 < ε) {x : GL (Fin (n + 1)) (v.adicCompletion k)} (h : lr x 0 = 0) : Nst 1 ε x := by
  obtain ⟨l, hl⟩ := row_ne x
  refine ⟨l, ?_, fun a ha => ?_⟩
  · rcases Nat.eq_zero_or_pos l.val with h0 | h0
    · exact absurd (by rw [show l = 0 from Fin.ext h0]; exact h) hl
    · exact h0
  · rw [show a = 0 from Fin.ext (by simpa using ha), h, norm_zero]; positivity

theorem wb_mul_uni_eq_block_decomposition (x : Blk (i + 1) 1 → v.adicCompletion k) : (wb i 1 * uni x : GL (Fin (i + 1)) (v.adicCompletion k)) = uni (0 : Blk (i + 1) i → v.adicCompletion k) * bl 1 1 * wb i 1 * uni x := by
  rw [unipotentBlock_zero, blockDiag_one₃, one_mul, one_mul]

theorem lastRowSmall_cell {ε : ℝ} (x : Blk (i + 1) 1 → v.adicCompletion k) (p : Blk (i + 1) 1) (h : 1 ≤ ε * ‖x p‖) : Nst 1 ε (wb i 1 * uni x : GL (Fin (i + 1)) (v.adicCompletion k)) := by
  obtain ⟨s, rfl⟩ := (eB i).surjective p
  refine ⟨s.succ, by simp, fun a ha => ?_⟩
  rw [show a = 0 from Fin.ext (by simpa using ha)]
  unfold lr
  rw [wb_mul_uni_eq_block_decomposition, cell_l0, bigCell_last_succ_entry]
  have h' : 1 ≤ ε * ‖xm x 0 s‖ := h
  simpa using h'

theorem chr_lc {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (h : Chr χ ρ) : IsLocallyConstant χ := by
  refine (IsLocallyConstant.iff_eventually_eq χ).2 fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x h.pos] with y hy
  have : y = x + (y - x) := by ring
  rw [this, h.add, h.one (y - x) (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy).le), mul_one]

theorem continuous_blockPermutation_mul_unipotent : Continuous fun x : Blk (i + 1) 1 → v.adicCompletion k => (wb i 1 * uni x : GL (Fin (i + 1)) (v.adicCompletion k)) :=
  continuous_const.mul GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.cont_uni

def th (T : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ) (χ : v.adicCompletion k → ℂ) (x : Blk (i + 1) 1 → v.adicCompletion k) : ℂ :=
  T (wb i 1 * uni x) * conj (χ (SymmetricFunctions.sup 0 (uni x : GL (Fin (i + 1)) (v.adicCompletion k))))

theorem th_lc (hC : LocallyConstantOfHasLevel) {T : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} {t : v.adicCompletion k} (ht : t ≠ 0) (hT : HasLevelAlong v (MonoidHom.id _) t T)
    {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (h : Chr χ ρ) : IsLocallyConstant (th T χ) := by
  have h1 : IsLocallyConstant fun x : Blk (i + 1) 1 → v.adicCompletion k => T (wb i 1 * uni x) := (hC k v _ t T ht hT).comp_continuous continuous_blockPermutation_mul_unipotent
  have h2 : IsLocallyConstant fun x : Blk (i + 1) 1 → v.adicCompletion k => χ (SymmetricFunctions.sup 0 (uni x : GL (Fin (i + 1)) (v.adicCompletion k))) :=
    (chr_lc h).comp_continuous (GeneralLinearForms.Proofs₂.BigCellSupportInduction.sup_cont.comp GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.cont_uni)
  exact h1.comp₂ h2 fun a b => a * conj b

theorem th_cs [ProperSpace (v.adicCompletion k)] {T : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} {ε : ℝ} (hε : 0 < ε) (hT : ∀ x, Nst 1 ε x → T x = 0)
    (χ : v.adicCompletion k → ℂ) : HasCompactSupport (th T χ) := by
  refine HasCompactSupport.intro (K := Set.pi Set.univ fun _ => Metric.closedBall 0 (1 / ε)) (isCompact_univ_pi fun _ => isCompact_closedBall _ _) fun x hx => ?_
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, mem_closedBall_zero_iff, not_forall, not_le] at hx
  obtain ⟨p, hp⟩ := hx
  unfold th
  rw [hT _ (lastRowSmall_cell x p (by rw [div_lt_iff₀ hε] at hp; linarith)), zero_mul]
end GeneralLinearForms.Proofs₂.LocalZetaInductionStep₂
