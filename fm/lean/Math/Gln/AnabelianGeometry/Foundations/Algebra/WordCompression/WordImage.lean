import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.MiddleDigitWords
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.Part01
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.LevelReductionKernel

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def WordImageLattice (X : Src K) (om : TeichmullerMapData X.k p) (j : ℕ) (u : List (SiV X)) :
    Submodule (BaseWittLevelRing X om (j + 1)) (BaseWittLevelRing X om (j + 1))[X] :=
  ((TargetPolynomialModel X om).L (j + 1)).map (PolyWordOperator X om (j + 1) u)

variable (X : Src K) (om : TeichmullerMapData X.k p) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel) (j : ℕ) (u : List (SiV X)) (hu : u ≠ [])
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) u (PolyWordOperator X om (j + 1) u x) = PolyWordOperator X om (j + 1) u x)
  (hS1 : TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 u) ((TargetPolynomialModel X om).L 1) = SpanXXSq (BaseWittLevelRing X om 1))

include hE in
theorem polyWordOperator_eq_self_of_mem_wordImageLattice : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ WordImageLattice X om j u → PolyWordOperator X om (j + 1) u x = x := by
  rintro _ ⟨y, hy, rfl⟩
  exact hE y hy

include hA in
theorem mem_lattice_of_mem_wordImageLattice : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ WordImageLattice X om j u → x ∈ (TargetPolynomialModel X om).L (j + 1) := by
  rintro _ ⟨y, hy, rfl⟩
  exact polyWordOperator_L X om hA _ _ y hy

include hA hE in
theorem iInf_map_pow_eq_wordImageLattice :
    ⨅ m : ℕ, (Polynomial.degreeLT (BaseWittLevelRing X om (j + 1)) (3 * qq X ^ (j + 1 - 1) + 1)).map (PolyWordOperator X om (j + 1) u ^ m) =
      WordImageLattice X om j u := by
  set E := PolyWordOperator X om (j + 1) u
  have hpow : ∀ k, ∀ y : (BaseWittLevelRing X om (j + 1))[X], y ∈ (TargetPolynomialModel X om).L (j + 1) → (E ^ (k + 1)) y = E y := by
    intro k
    induction k with
    | zero => intro y _; rw [zero_add, pow_one]
    | succ k ih =>
      intro y hy
      rw [pow_succ E (k + 1), Module.End.mul_apply, ih (E y) (polyWordOperator_L X om hA _ _ y hy)]
      exact hE y hy
  apply le_antisymm
  · refine iInf_le_of_le 1 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, by rw [pow_one]⟩
  · apply le_iInf
    intro m
    rintro _ ⟨y, hy, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨E y, polyWordOperator_L X om hA _ _ y hy, by rw [pow_zero]; rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact ⟨y, hy, hpow k y hy⟩

include hA hE in
theorem stabOn_eq_wordImageLattice :
    TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator (j + 1) u) ((TargetPolynomialModel X om).L (j + 1)) = WordImageLattice X om j u :=
  iInf_map_pow_eq_wordImageLattice X om hA j u hE

include hA hu hE hS1 in
theorem psiIterate_mem_spanXXSq : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ WordImageLattice X om j u →
    PsiIterate X om j x ∈ SpanXXSq (BaseWittLevelRing X om 1) := by
  intro x hx
  rw [← stabOn_eq_wordImageLattice X om hA j u hE] at hx
  have := iteratePsiToLevelOne_mem_stabOn (TargetPolynomialModel X om) hA _ hu j x hx
  rw [hS1, psiIterate_eq] at this
  exact this

include hA hu hE hS1 in
theorem exists_mem_wordImageLattice_psiIterate_eq : ∀ y ∈ SpanXXSq (BaseWittLevelRing X om 1),
    ∃ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ WordImageLattice X om j u ∧ PsiIterate X om j x = y := by
  intro y hy
  rw [← hS1] at hy
  obtain ⟨x, hx, hxy⟩ := iteratePsiToLevelOne_surjOn_stabOn (TargetPolynomialModel X om) hA _ hu j y hy
  rw [stabOn_eq_wordImageLattice X om hA j u hE] at hx
  exact ⟨(show (BaseWittLevelRing X om (j + 1))[X] from x), hx, by rw [← psiIterate_eq]; exact hxy⟩

include hA hu hE in
theorem down_ker : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ WordImageLattice X om j u →
    (PsiIterate X om j x = 0 ↔ ∃ y : (BaseWittLevelRing X om (j + 1))[X], y ∈ WordImageLattice X om j u ∧
      x = ((p : ℕ) : BaseWittLevelRing X om (j + 1)) • y) := by
  intro x hx
  have hst := stabOn_eq_wordImageLattice X om hA j u hE
  have hx' : x ∈ TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator (j + 1) u) ((TargetPolynomialModel X om).L (j + 1)) := by rw [hst]; exact hx
  have hk := iteratePsiToLevelOne_ker_prime_smul (TargetPolynomialModel X om) hA _ hu j x hx'
  rw [← psiIterate_eq]
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := hk.1 h
    rw [hst] at hy
    exact ⟨(show (BaseWittLevelRing X om (j + 1))[X] from y), hy, by rw [hxy, map_natCast]; rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator (j + 1) u) ((TargetPolynomialModel X om).L (j + 1)) := by rw [hst]; exact hy
    exact hk.2 ⟨y, hy', by rw [map_natCast]; rfl⟩

end Hzk
end G
end PadicSections
