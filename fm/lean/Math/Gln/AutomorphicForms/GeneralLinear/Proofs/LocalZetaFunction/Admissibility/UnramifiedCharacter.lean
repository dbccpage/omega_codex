import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.RankOne
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.TwistedEulerProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.OneSide
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.ProductDichotomy
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

section pure
variable {R : Type} [CommRing R]
theorem scalar_GL1_val (t : Rˣ) (a b : Fin 1) : (blockScalarDiagonal 1 t : GL (Fin 1) R).val a b = t := by
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha; subst hb
  show (Matrix.diagonal fun c : Fin 1 => if c.val < 1 then (t : R) else 1) 0 0 = t
  rw [Matrix.diagonal_apply_eq, if_pos (by simp)]
theorem scalar_GL1_inv_apply (t : Rˣ) (a b : Fin 1) : (blockScalarDiagonal 1 t : GL (Fin 1) R).inv a b = (t⁻¹ : Rˣ) := by
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha; subst hb
  show (Matrix.diagonal fun c : Fin 1 => if c.val < 1 then ((t⁻¹ : Rˣ) : R) else 1) 0 0 = _
  rw [Matrix.diagonal_apply_eq, if_pos (by simp)]
theorem scalar_det_GL1 (y : GL (Fin 1) R) : blockScalarDiagonal 1 (GeneralLinearGroup.det y) = y := by
  refine Units.ext ?_
  ext i j
  rw [scalar_GL1_val]
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  show Matrix.det y.val = _
  rw [Matrix.det_fin_one]
theorem det_scalar_GL1 (z : Rˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 z : GL (Fin 1) R) = z := by
  refine Units.ext ?_
  show Matrix.det (blockScalarDiagonal 1 z : GL (Fin 1) R).val = z
  rw [Matrix.det_fin_one, scalar_GL1_val]
theorem scalar_GL1_pow (t : Rˣ) (m : ℕ) : (blockScalarDiagonal 1 (t ^ m) : GL (Fin 1) R) = blockScalarDiagonal 1 t ^ m := by
  rw [← scalar_det_GL1 (blockScalarDiagonal 1 t ^ m), map_pow, det_scalar_GL1]
end pure

theorem le_one_of_pow {a b C : ℝ} (b0 : 0 < b) (h : ∀ m : ℕ, a ^ m * b ≤ C) : a ≤ 1 := by
  by_contra h1
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / b) (not_le.1 h1)
  rw [div_lt_iff₀ b0] at hm
  exact absurd (h m) (not_le.2 hm)

theorem no_small {w : ℂ} (h : ∀ m : ℕ, ‖w ^ m - 1‖ ≤ 1 / 2) : w = 1 := by
  by_contra hw
  have ε0 : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  have key : ∀ j : ℕ, (3 / 2 : ℝ) ^ j * ‖w - 1‖ ≤ ‖w ^ (2 ^ j) - 1‖ := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : w ^ (2 ^ (j + 1)) - 1 = (w ^ (2 ^ j) + 1) * (w ^ (2 ^ j) - 1) := by rw [pow_succ, pow_mul]; ring
      have h2 : (2 : ℝ) ≤ ‖w ^ (2 ^ j) + 1‖ + ‖w ^ (2 ^ j) - 1‖ := by
        have := norm_sub_le (w ^ (2 ^ j) + 1) (w ^ (2 ^ j) - 1)
        rw [show w ^ (2 ^ j) + 1 - (w ^ (2 ^ j) - 1) = 2 by ring] at this
        simpa using this
      have h3 := h (2 ^ j)
      rw [e, norm_mul, pow_succ, mul_comm _ (3 / 2 : ℝ), mul_assoc]
      exact mul_le_mul (by linarith) ih (by positivity) (norm_nonneg _)
  have := le_one_of_pow ε0 (a := 3 / 2) (C := 1 / 2) fun m => (key m).trans (h _)
  norm_num at this

variable {k : Type} [Field k] [NumberField k]

theorem pow_near (Bs : AdeleComponentProperties k) {l : Pl k} {x : l.adicCompletion k} {r : ℝ} (nx : ‖x‖ = 1) (h : ‖x - 1‖ ≤ r) (m : ℕ) : ‖x ^ m - 1‖ ≤ r := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans h
  induction m with
  | zero => simpa using r0
  | succ m ih =>
    have := ((Bs.nrm l (x ^ m * (x - 1))).2.2 (x ^ m - 1)).2
    rw [show x ^ m * (x - 1) + (x ^ m - 1) = x ^ (m + 1) - 1 by ring, norm_mul, norm_pow, nx, one_pow, one_mul] at this
    exact this.trans (max_le h ih)

theorem inv_norm {l : Pl k} (y : (l.adicCompletion k)ˣ) (h1 : ‖y.val‖ = 1) : ‖(y⁻¹ : (l.adicCompletion k)ˣ).val‖ = 1 := by
  have : ‖y.val‖ * ‖(y⁻¹ : (l.adicCompletion k)ˣ).val‖ = 1 := by rw [← norm_mul, Units.mul_inv, norm_one]
  rwa [h1, one_mul] at this

theorem near_local_scalar_GL1 (C : AdelicGLComponentProperties k 1) (S : Set (Pl k)) (l : Pl k) (hl : l ∈ S) {ε : ℝ} (ε0 : 0 ≤ ε) (M : (Ad k)ˣ) {y : (l.adicCompletion k)ˣ} (h1 : ‖y.val‖ = 1) (h2 : ‖y.val - 1‖ ≤ ‖pv l M.val‖) :
    Near S ε M (finitePlaceEmbedding l (blockScalarDiagonal 1 y) : G k 1) := by
  refine ⟨by rw [(C.jF l _).1, Units.val_one, sub_self, norm_zero]; exact ε0, fun v hv => (C.jF l _).2.2 v (fun e => hv (e ▸ hl)), fun v => ?_⟩
  by_cases e : v = l
  · subst e
    rw [(C.jF v _).2.1]
    refine ⟨(C.ko v _).2 fun a b => ⟨by rw [scalar_GL1_val, h1], by rw [scalar_GL1_inv_apply, inv_norm y h1]⟩, fun a b => ?_⟩
    have ha : a = b := Subsingleton.elim _ _
    subst ha
    rw [Matrix.sub_apply, scalar_GL1_val, Matrix.one_apply_eq]
    exact h2
  · rw [(C.jF l _).2.2 v e]
    exact ⟨one_mem _, fun a b => by simp⟩

theorem norm_det_of_mem_integralGL1 (C : AdelicGLComponentProperties k 1) {v : Pl k} {κ : GL (Fin 1) (v.adicCompletion k)} (h : κ ∈ KO v 1) : ‖(GeneralLinearGroup.det κ).val‖ = 1 := by
  have h0 := (C.ko v κ).1 h 0 0
  rw [← scalar_det_GL1 κ, scalar_GL1_val, scalar_GL1_inv_apply] at h0
  have : ‖(GeneralLinearGroup.det κ).val‖ * ‖((GeneralLinearGroup.det κ)⁻¹ : (v.adicCompletion k)ˣ).val‖ = 1 := by rw [← norm_mul, Units.mul_inv, norm_one]
  nlinarith [h0.1, h0.2, norm_nonneg (GeneralLinearGroup.det κ).val, norm_nonneg ((GeneralLinearGroup.det κ)⁻¹ : (v.adicCompletion k)ˣ).val]

theorem dec (C : AdelicGLComponentProperties k 1) (v : Pl k) (M : (Ad k)ˣ) (y : G k 1) (h : Near {v} 0 M y) : ∃ t : (v.adicCompletion k)ˣ, y = finitePlaceEmbedding v (blockScalarDiagonal 1 t) ∧ ‖t.val‖ = 1 ∧ ‖t.val - 1‖ ≤ ‖pv v M.val‖ := by
  refine ⟨GeneralLinearGroup.det (gv v y), ?_, norm_det_of_mem_integralGL1 C (h.2.2 v).1, ?_⟩
  · rw [scalar_det_GL1]
    refine C.ext _ _ ?_ fun u => ?_
    · rw [(C.jF v _).1]; exact GeneralLinearForms.Proofs₂.TestFunctionConstruction.archComponent_eq_one_of_near h
    · by_cases e : u = v
      · subst e; rw [(C.jF u _).2.1]
      · rw [(C.jF v _).2.2 u e]; exact h.2.1 u e
  · have := (h.2.2 v).2 0 0
    rw [Matrix.sub_apply, Matrix.one_apply_eq, ← scalar_det_GL1 (gv v y), scalar_GL1_val] at this
    exact this

theorem unr (Bs : AdeleComponentProperties k) {θ : (Ad k)ˣ →* ℂ} {u : Pl k} {e : ℂ} (h : IsUnramifiedWithValueAt θ u e) (t : (u.adicCompletion k)ˣ) (ht : ‖t.val‖ = 1) :
    θ (GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 t) : G k 1)) = 1 := by
  have := h t 0 (((Bs.nrm u t.val).2.1 0).2 (by rw [ht]; simp))
  rwa [zpow_zero] at this

end GeneralLinearForms.Proofs₂.TwistAdmissibility
