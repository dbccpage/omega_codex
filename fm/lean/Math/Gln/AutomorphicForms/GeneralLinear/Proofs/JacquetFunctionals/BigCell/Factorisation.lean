import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.OpenCell
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellUnipotentCoordinates
open GeneralLinearForms.Proofs₂.OpenCellRestriction GeneralLinearForms.Proofs₂.ElementaryMatrixCommutation GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma uc_val_apply (c : Fin n → 𝕜) (i k : Fin (n + 1)) : (uc c).val i k = (if i = k then 1 else 0) + if k = Fin.last n then Fin.lastCases (motive := fun _ => 𝕜) 0 c i else 0 := by
  rw [GeneralLinearForms.Proofs₂.CellParametrisation.columnUnipotent_val_eq_one_add_lastColumnMatrix, Matrix.add_apply, Matrix.one_apply]
  rfl

lemma uni_uc (c : Fin n → 𝕜) : Uni (uc c) := by
  intro i j hji
  rw [uc_val_apply]
  by_cases hj : j = Fin.last n
  · subst hj
    have : i = Fin.last n := le_antisymm (Fin.le_last i) hji
    subst this; simp
  · rw [if_neg hj, add_zero]

theorem dec (g : GL (Fin (n + 1)) 𝕜) (hv : g.val (Fin.last n) 0 ≠ 0) :
    g = uc (fun a => g.val a.castSucc 0 / g.val (Fin.last n) 0) * dg (Fin.snoc (α := fun _ => 𝕜ˣ) (fun _ => 1) (Units.mk0 _ hv)) * (up (Nat.le_succ n) (chh g) * sg (n + 1) * ur (cx g)) := by
  obtain ⟨hur, hmul, hinv, hs1, hs2, -, -⟩ := firstRowUnipotentEntries_holds 𝕜 n
  obtain ⟨c1, -, -, -⟩ := GeneralLinearForms.Proofs₂.CellCoordinates.main firstRowUnipotentEntries_holds 𝕜 n g hv
  set c' : Fin n → 𝕜 := fun a => g.val a.castSucc 0 / g.val (Fin.last n) 0 with hc'
  set t : Fin (n + 1) → 𝕜ˣ := Fin.snoc (α := fun _ => 𝕜ˣ) (fun _ => 1) (Units.mk0 _ hv) with ht
  have mul_ur : ∀ (x : Fin n → 𝕜) (a b : Fin (n + 1)), (g * ur x).val a b = g.val a b + g.val a 0 * Fin.cases (motive := fun _ => 𝕜) 0 x b := by
    intro x a b
    rw [Units.val_mul, Matrix.mul_apply]
    simp only [hur, mul_add, Finset.sum_add_distrib]
    simp
  have hq : g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹ = uc c' * dg t * up (Nat.le_succ n) (chh g) := by
    apply Units.ext
    ext i j
    have hP : ∀ k, (uc c' * dg t).val i k = (uc c').val i k * (t k).val := fun k => by
      rw [Units.val_mul]
      show ((uc c').val * diagonal fun i => (t i).val) i k = _
      rw [Matrix.mul_diagonal]
    rw [Units.val_mul (uc c' * dg t), Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [hP, uc_val_apply]
    refine Fin.lastCases ?_ (fun b => ?_) j
    · rw [hs2, hinv, mul_ur]
      simp only [up_cl, mul_zero, Finset.sum_const_zero, zero_add, upperBlock_apply_last_last, mul_one, Fin.cases_zero, add_zero, if_true, ht, Fin.snoc_last, Units.val_mk0]
      refine Fin.lastCases ?_ (fun a => ?_) i
      · simp
      · have : a.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last a).ne
        simp only [this, if_false, zero_add, Fin.lastCases_castSucc, hc']
        field_simp
    · rw [hs1, hinv, mul_ur]
      simp only [up_cc, up_lc, mul_zero, add_zero, Fin.cases_succ, Pi.neg_apply]
      have hne : ∀ k : Fin n, k.castSucc ≠ Fin.last n := fun k => (Fin.castSucc_lt_last k).ne
      simp only [hne, if_false, add_zero, ht, Fin.snoc_castSucc, Units.val_one, mul_one]
      refine Fin.lastCases ?_ (fun a => ?_) i
      · have : ∀ k : Fin n, ¬ Fin.last n = k.castSucc := fun k => (hne k).symm
        simp only [this, if_false, zero_mul, Finset.sum_const_zero]
        unfold cx
        field_simp
        ring
      · simp only [Fin.castSucc_inj]
        rw [Finset.sum_eq_single a]
        · rw [if_pos rfl, one_mul, c1]; ring
        · intro k _ hk; rw [if_neg (Ne.symm hk), zero_mul]
        · simp
  calc g = g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹ * sg (n + 1) * ur (cx g) := by group
    _ = _ := by rw [hq]; simp only [mul_assoc]

lemma cc_zero_iff (v : 𝕜) : cc v = 0 ↔ v = 0 := by
  constructor
  · intro h1
    unfold cc at h1
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp at hre him
    exact RCLike.ext (by simpa using hre) (by simpa using him)
  · rintro rfl; simp [cc]

theorem main : CellSectionExtensionality := by
  intro 𝕜 _ n L F hF F' hF' h0 hres
  funext g
  by_cases hv : g.val (Fin.last n) 0 = 0
  · obtain ⟨a, b⟩ := h0 g ((cc_zero_iff _).mpr hv)
    rw [a, b]
  · have hd := dec g hv
    have e : F (up (Nat.le_succ n) (chh g) * sg (n + 1) * ur (cx g)) = F' (up (Nat.le_succ n) (chh g) * sg (n + 1) * ur (cx g)) := by
      have := congrFun (hres (cx g)) (chh g)
      unfold JacquetFunctionals.res at this
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) this
    rw [hd, hF.2 _ _ _ (uni_uc _), hF'.2 _ _ _ (uni_uc _), e]

end GeneralLinearForms.Proofs₂.CellUnipotentCoordinates
