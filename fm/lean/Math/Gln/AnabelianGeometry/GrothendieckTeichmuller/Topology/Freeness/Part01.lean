import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part04

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory.T

theorem ofFn_rank_symm_zero_one {m : ℕ} (e : Fin 2 ≃ Fin m) : List.ofFn (rk e a01).symm = [0, 1] := by
  have hm : m = 2 := by simpa using (Fintype.card_congr e).symm
  subst hm
  have hr : IsRk a01 (rk e a01) := by
    unfold rk
    refine Classical.epsilon_spec (p := IsRk a01) ⟨Equiv.refl _, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [a01, lx, Prod.Lex.toLex_lt_toLex]
  have h01 : rk e a01 0 < rk e a01 1 := by
    rw [hr]; simp [a01, lx, Prod.Lex.toLex_lt_toLex]
  have h0 : rk e a01 0 = 0 := by
    have := (rk e a01 1).isLt; ext; simp only [Fin.lt_def] at h01; simp; omega
  have h1 : rk e a01 1 = 1 := by
    have := (rk e a01 1).isLt; ext; simp only [Fin.lt_def] at h01; simp; omega
  have s0 : (rk e a01).symm 0 = 0 := by rw [Equiv.symm_apply_eq, h0]
  have s1 : (rk e a01).symm 1 = 1 := by rw [Equiv.symm_apply_eq, h1]
  simp [List.ofFn_succ, s0, s1]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory.T

theorem xp_a01_eq_prod_filter (z : ℂ) : xp a01 z =
    ((([0, 1] : List (Fin 2)).filter fun i => decide (lx (a01.1 i) < lx z)).map FreeGroup.of).prod := by
  unfold xp; rw [ofFn_rank_symm_zero_one]

theorem crossingWord_of_re_neg (z : ℂ) (h0 : z.im = 0) (h : z.re < 0) : xp a01 z = 1 := by
  rw [xp_a01_eq_prod_filter z]
  have a : ¬ lx (a01.1 0) < lx z := by simp [a01, lx, Prod.Lex.toLex_lt_toLex, h0]; linarith
  have b : ¬ lx (a01.1 1) < lx z := by simp [a01, lx, Prod.Lex.toLex_lt_toLex, h0]; linarith
  simp [List.filter, a, b]

theorem crossingWord_of_re_mem_unit_interval (z : ℂ) (h0 : z.im = 0) (h : 0 < z.re) (h' : z.re < 1) :
    xp a01 z = FreeGroup.of 0 := by
  rw [xp_a01_eq_prod_filter z]
  have a : lx (a01.1 0) < lx z := by simp [a01, lx, Prod.Lex.toLex_lt_toLex, h0, h]
  have b : ¬ lx (a01.1 1) < lx z := by simp [a01, lx, Prod.Lex.toLex_lt_toLex, h0]; linarith
  simp [List.filter, a, b]

theorem crossingWord_of_one_lt_re (z : ℂ) (h0 : z.im = 0) (h : 1 < z.re) :
    xp a01 z = FreeGroup.of 0 * FreeGroup.of 1 := by
  rw [xp_a01_eq_prod_filter z]
  have a : lx (a01.1 0) < lx z := by simp [a01, lx, Prod.Lex.toLex_lt_toLex, h0]; linarith
  have b : lx (a01.1 1) < lx z := by simp [a01, lx, Prod.Lex.toLex_lt_toLex, h0, h]
  simp [List.filter, a, b]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
