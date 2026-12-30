import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.CuspFormsOnGL1
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.SchwartzBruhatInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.CuspFormsOnGL1
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co (blockScalar_mul)

variable {k : Type} [Field k] [NumberField k]
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance

noncomputable def cuH (χ : (Ad k)ˣ →* ℂ) (u : Pl k) : (u.adicCompletion k)ˣ →* ℂ where
  toFun := cu χ u
  map_one' := by unfold cu; rw [dia_one_one_eq_one, map_one, map_one, map_one]
  map_mul' := fun a b => by unfold cu; rw [blockScalar_mul, map_mul, map_mul, map_mul]

theorem localCharacter_pow (χ : (Ad k)ˣ →* ℂ) (u : Pl k) (a : (u.adicCompletion k)ˣ) (m : ℕ) : cu χ u (a ^ m) = cu χ u a ^ m := map_pow (cuH χ u) a m
theorem localCharacter_mul₅ (χ : (Ad k)ˣ →* ℂ) (u : Pl k) (a b : (u.adicCompletion k)ˣ) : cu χ u (a * b) = cu χ u a * cu χ u b := map_mul (cuH χ u) a b
theorem cu_zpow_eq_zpow (χ : (Ad k)ˣ →* ℂ) (u : Pl k) (a : (u.adicCompletion k)ˣ) (m : ℤ) : cu χ u (a ^ m) = cu χ u a ^ m :=
  map_zpow' (cuH χ u) (fun x => eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])) a m

theorem val_one (Bs : AdeleComponentProperties k) {u : Pl k} (x : u.adicCompletion k) : Valued.v x = 1 ↔ ‖x‖ = 1 := by
  have := (Bs.nrm u x).2.1 0
  simpa using this

theorem character_at_of_satake (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k 1) {φ : G k 1 → ℂ} {χ : (Ad k)ˣ →* ℂ} (hχ : ∀ y g, φ (g * y) = χ (GeneralLinearGroup.det y) * φ g) {g₀ : G k 1} (hg₀ : φ g₀ ≠ 0)
    {u : Pl k} {κ : ℂ} (hS : Sat u φ {κ}) : IsUnramifiedWithValueAt χ u κ := by
  have un : ∀ t : (u.adicCompletion k)ˣ, Valued.v t.val = 1 → cu χ u t = 1 := fun t ht => by
    have := hS.2.1 (blockScalarDiagonal 1 t) (blockScalar_mem_integralGL Bs C ht) g₀
    rw [hχ] at this
    exact mul_right_cancel₀ hg₀ (this.trans (one_mul _).symm)
  obtain ⟨ϖ, hϖ⟩ := unif_ex u
  have pi : cu χ u ϖ = κ := by
    have h := hS.2.2 ϖ hϖ 1 le_rfl g₀
    have orb : MulAction.orbit (KO u 1) ((blockScalarDiagonal 1 ϖ : GL (Fin 1) (u.adicCompletion k)) : GL (Fin 1) (u.adicCompletion k) ⧸ KO u 1) = {((blockScalarDiagonal 1 ϖ : GL (Fin 1) (u.adicCompletion k)) : GL (Fin 1) (u.adicCompletion k) ⧸ KO u 1)} := by
      ext x
      constructor
      · rintro ⟨κ', rfl⟩
        show (((κ'.1 * blockScalarDiagonal 1 ϖ : GL (Fin 1) (u.adicCompletion k))) : GL (Fin 1) (u.adicCompletion k) ⧸ KO u 1) = _
        rw [comm1]; exact QuotientGroup.mk_mul_of_mem _ κ'.2
      · rintro rfl; exact MulAction.mem_orbit_self _
    obtain ⟨κ', hκ'⟩ := QuotientGroup.mk_out_eq_mul (KO u 1) (blockScalarDiagonal 1 ϖ : GL (Fin 1) (u.adicCompletion k))
    unfold hecke at h
    rw [orb, finsum_mem_singleton, hκ', map_mul, ← mul_assoc, hS.2.1 _ κ'.2, hχ] at h
    have e : Multiset.esymm ({κ} : Multiset ℂ) 1 = κ := by simp [Multiset.esymm, Multiset.powersetCard_one]
    rw [e] at h
    simp only [Nat.sub_self, mul_zero, pow_zero, one_mul] at h
    exact mul_right_cancel₀ hg₀ h
  intro t j ht
  have hw : Valued.v ((ϖ ^ j)⁻¹ * t).val = 1 := by
    rw [Units.val_mul, map_mul, ht, Units.val_inv_eq_inv_val, map_inv₀, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
    simp
  show cu χ u t = κ ^ j
  rw [show t = ϖ ^ j * ((ϖ ^ j)⁻¹ * t) by rw [mul_inv_cancel_left], localCharacter_mul₅, un _ hw, mul_one, cu_zpow_eq_zpow, pi]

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

theorem norm_one_of (Bs : AdeleComponentProperties k) {l : Pl k} {x : l.adicCompletion k} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have := ((Bs.nrm l (x - 1)).2.2 1).2
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  · have := ((Bs.nrm l x).2.2 (-(x - 1))).2
    rw [show x + -(x - 1) = 1 by ring, norm_one, norm_neg] at this
    by_contra hx
    exact absurd this (not_le.2 (max_lt (not_le.1 hx) h))

theorem pow_near (Bs : AdeleComponentProperties k) {l : Pl k} {x : l.adicCompletion k} {r : ℝ} (r1 : r < 1) (h : ‖x - 1‖ ≤ r) (m : ℕ) : ‖x ^ m - 1‖ ≤ r := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans h
  have nx := norm_one_of Bs (h.trans_lt r1)
  induction m with
  | zero => simpa using r0
  | succ m ih =>
    have := ((Bs.nrm l (x ^ m * (x - 1))).2.2 (x ^ m - 1)).2
    rw [show x ^ m * (x - 1) + (x ^ m - 1) = x ^ (m + 1) - 1 by ring, norm_mul, norm_pow, nx, one_pow, one_mul] at this
    exact this.trans (max_le h ih)

theorem near_singleton_local_scalar_GL1 (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k 1) (l : Pl k) {ε : ℝ} (ε0 : 0 < ε) (M : (Ad k)ˣ) {y : (l.adicCompletion k)ˣ} (h1 : ‖y.val‖ = 1) (h2 : ‖y.val - 1‖ ≤ ‖pv l M.val‖) :
    Near (({l} : Finset (Pl k)) : Set (Pl k)) ε M (finitePlaceEmbedding l (blockScalarDiagonal 1 y) : G k 1) := by
  refine ⟨by rw [(C.jF l _).1, Units.val_one, sub_self, norm_zero]; exact ε0.le, fun v hv => (C.jF l _).2.2 v (by simpa using hv), fun v => ?_⟩
  by_cases e : v = l
  · subst e
    rw [(C.jF v _).2.1]
    refine ⟨blockScalar_mem_integralGL Bs C ((val_one Bs _).2 h1), fun a b => ?_⟩
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha; subst hb
    exact h2
  · rw [(C.jF l _).2.2 v e]
    exact ⟨one_mem _, fun a b => by simp⟩

end GeneralLinearForms.Proofs₂.CuspFormsOnGL1
