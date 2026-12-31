import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.GradedLieRing.LieRing
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.TorsionFreeStatement
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.StandardRightFactor

noncomputable section

open scoped commutatorElement

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

section
variable {E : Type} [Group E] {X : Type} [LinearOrder X] (x : X → E)

def lcsLetter (i : X) : lcsGradedLieRing E := DFinsupp.single 0 (lcsClass E 0 (x i))

theorem lie_eq_lcsGradedBracket (u v : lcsGradedLieRing E) : ⁅u, v⁆ = lcsGradedBracket E u v := rfl

theorem std_bracket_eq_single_lcsClass : ∀ (n : ℕ) (w : List X), w ≠ [] → w.length ≤ n →
    standardCommutatorAux x n w ∈ lcsTerm E (w.length - 1) ∧
      LyndonWordBrackets.standardBracketAux (lcsLetter x) n w =
        (DFinsupp.single (w.length - 1) (lcsClass E (w.length - 1) (standardCommutatorAux x n w)) :
          lcsGradedLieRing E) := by
  intro n
  induction n with
  | zero => intro w hw hl; exact absurd (List.length_eq_zero_iff.mp (by omega)) hw
  | succ n ih =>
    intro w hw hl
    match w, hw, hl with
    | [a], _, _ =>
      simp only [standardCommutatorAux, LyndonWordBrackets.standardBracketAux, List.length_singleton, Nat.sub_self]
      exact ⟨Subgroup.mem_top _, rfl⟩
    | a :: b :: t, _, hl =>
      have h2 : 2 ≤ (a :: b :: t).length := by simp
      obtain ⟨hs1, hs2⟩ := LyndonMinimalSplit.split_bounds (a :: b :: t) h2
      set w := a :: b :: t with hwdef
      have hA : w.take (LyndonWordBrackets.split w) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hB : w.drop (LyndonWordBrackets.split w) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hlA : (w.take (LyndonWordBrackets.split w)).length = LyndonWordBrackets.split w := by simp; omega
      have hlB : (w.drop (LyndonWordBrackets.split w)).length = w.length - LyndonWordBrackets.split w := by simp
      obtain ⟨mA, eA⟩ := ih _ hA (by omega)
      obtain ⟨mB, eB⟩ := ih _ hB (by omega)
      rw [hlA] at mA eA; rw [hlB] at mB eB
      have e1 : standardCommutatorAux x (n + 1) w = ⁅standardCommutatorAux x n (w.take (LyndonWordBrackets.split w)),
          standardCommutatorAux x n (w.drop (LyndonWordBrackets.split w))⁆ := by
        rw [hwdef]; simp only [standardCommutatorAux]; rw [← hwdef, commutatorElement_def]
      have e2 : LyndonWordBrackets.standardBracketAux (lcsLetter x) (n + 1) w = ⁅LyndonWordBrackets.standardBracketAux (lcsLetter x) n (w.take (LyndonWordBrackets.split w)),
          LyndonWordBrackets.standardBracketAux (lcsLetter x) n (w.drop (LyndonWordBrackets.split w))⁆ := by
        rw [hwdef]; simp only [LyndonWordBrackets.standardBracketAux]
      have hK : LyndonWordBrackets.split w - 1 + (w.length - LyndonWordBrackets.split w - 1) + 1 = w.length - 1 := by omega
      have hm := commutator_mem_lcsTerm_add_succ E mA mB
      rw [hK] at hm
      refine ⟨by rw [e1]; exact hm, ?_⟩
      rw [e2, eA, eB]
      show lcsGradedBracket E (DFinsupp.single _ _) (DFinsupp.single _ _) = _
      rw [lcsGradedBracket_cls E _ _ _ _ mA mB, e1, hK]

theorem standardBracket_eq_single_lcsClass_standardCommutator (w : List X) (hw : w ≠ []) :
    standardCommutator x w ∈ lcsTerm E (w.length - 1) ∧
      LyndonWordBrackets.std (lcsLetter x) w =
        (DFinsupp.single (w.length - 1) (lcsClass E (w.length - 1) (standardCommutator x w)) :
          lcsGradedLieRing E) :=
  std_bracket_eq_single_lcsClass x w.length w hw le_rfl

end

section
variable {E : Type} [Group E] {X : Type} [LinearOrder X] (x : X → E)

def lcsGradedClass (k : ℕ) (g : E) : lcsGradedLieRing E := DFinsupp.single k (lcsClass E k g)

def lcsClassSpanSubgroup (k : ℕ) : Subgroup E where
  carrier := {g | ∃ _ : g ∈ lcsTerm E (k + 1),
    (DFinsupp.single (k + 1) (lcsClass E (k + 1) g) : lcsGradedLieRing E) ∈
      LyndonWordBrackets.D ℤ (lcsLetter x) (k + 2)}
  one_mem' := ⟨one_mem _, by
    show (DFinsupp.single (k + 1) (lcsClass E (k + 1) 1) : lcsGradedLieRing E) ∈ _
    rw [lcsClass_one, DFinsupp.single_zero]; exact zero_mem _⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    show (DFinsupp.single (k + 1) (lcsClass E (k + 1) (a * b)) : lcsGradedLieRing E) ∈ _
    rw [lcsClass_mul E _ ha hb, DFinsupp.single_add]; exact add_mem ha' hb'
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, ?_⟩
    show (DFinsupp.single (k + 1) (lcsClass E (k + 1) a⁻¹) : lcsGradedLieRing E) ∈ _
    rw [lcsClass_inv E _ ha, DFinsupp.single_neg]; exact neg_mem ha'

omit [LinearOrder X] in
theorem lcsClassSpanSubgroup_conj (k : ℕ) {z : E} (hz : z ∈ lcsClassSpanSubgroup x k) (c : E) :
    c * z * c⁻¹ ∈ lcsClassSpanSubgroup x k := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨(lcsTerm_normal E _).conj_mem z h1 c, ?_⟩
  show (DFinsupp.single (k + 1) (lcsClass E (k + 1) (c * z * c⁻¹)) : lcsGradedLieRing E) ∈ _
  rw [lcsClass_conj E (k + 1) 0 (Subgroup.mem_top c) h1]; exact h2

omit [LinearOrder X] in
theorem commutator_mem_lcsClassSpanSubgroup (hx : Subgroup.closure (Set.range x) = ⊤) (k : ℕ)
    (ih : ∀ g ∈ lcsTerm E k,
      (DFinsupp.single k (lcsClass E k g) : lcsGradedLieRing E) ∈ LyndonWordBrackets.D ℤ (lcsLetter x) (k + 1))
    (a : E) (ha : a ∈ lcsTerm E k) (e : E) : ⁅a, e⁆ ∈ lcsClassSpanSubgroup x k := by
  have he : e ∈ Subgroup.closure (Set.range x) := by rw [hx]; trivial
  induction he using Subgroup.closure_induction with
  | mem h hh =>
    obtain ⟨i, rfl⟩ := hh
    have hm0 : x i ∈ lcsTerm E 0 := Subgroup.mem_top _
    have hm : ⁅a, x i⁆ ∈ lcsTerm E (k + 0 + 1) := commutator_mem_lcsTerm_add_succ E (p := k) (q := 0) ha hm0
    refine ⟨hm, ?_⟩
    have hc := lcsGradedBracket_cls E k 0 a (x i) ha hm0
    show (DFinsupp.single (k + 0 + 1) (lcsClass E (k + 0 + 1) ⁅a, x i⁆) : lcsGradedLieRing E) ∈ _
    rw [← hc]
    have hb : lcsGradedClass k a ∈ LyndonWordBrackets.D ℤ (lcsLetter x) (k + 1) :=
      ih a ha
    have h1 : ⁅lcsLetter x i, lcsGradedClass k a⁆ ∈
        LyndonWordBrackets.D ℤ (lcsLetter x) (k + 2) :=
      Submodule.subset_span ⟨i, _, hb, rfl⟩
    have h2 := neg_mem h1
    rw [lie_skew] at h2
    exact h2
  | one => simpa only [commutatorElement_one_right] using one_mem (lcsClassSpanSubgroup x k)
  | mul g h _ _ ihg ihh =>
    have e : ⁅a, g * h⁆ = ⁅a, g⁆ * (g * ⁅a, h⁆ * g⁻¹) := by
      simp [commutatorElement_def, mul_assoc]
    rw [e]; exact mul_mem ihg (lcsClassSpanSubgroup_conj x k ihh g)
  | inv g _ ihg =>
    have e : ⁅a, g⁻¹⁆ = g⁻¹ * ⁅a, g⁆⁻¹ * g⁻¹⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    rw [e]; exact lcsClassSpanSubgroup_conj x k (inv_mem ihg) g⁻¹

theorem single_lcsClass_mem_degree_span_of_generates (hx : Subgroup.closure (Set.range x) = ⊤) :
    ∀ k, ∀ g ∈ lcsTerm E k,
      (DFinsupp.single k (lcsClass E k g) : lcsGradedLieRing E) ∈ LyndonWordBrackets.D ℤ (lcsLetter x) (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro g hg0
    clear hg0
    have hg : g ∈ Subgroup.closure (Set.range x) := by rw [hx]; trivial
    show _ ∈ Submodule.span ℤ (Set.range (lcsLetter x))
    induction hg using Subgroup.closure_induction with
    | mem h hh =>
      obtain ⟨i, rfl⟩ := hh
      exact Submodule.subset_span ⟨i, rfl⟩
    | one =>
      rw [lcsClass_one, DFinsupp.single_zero]; exact zero_mem _
    | mul a b _ _ iha ihb =>
      rw [lcsClass_mul E 0 (Subgroup.mem_top a) (Subgroup.mem_top b), DFinsupp.single_add]
      exact add_mem iha ihb
    | inv a _ ih =>
      rw [lcsClass_inv E 0 (Subgroup.mem_top a), DFinsupp.single_neg]; exact neg_mem ih
  | succ k ih =>
    intro g hg
    suffices hle : lcsTerm E (k + 1) ≤ lcsClassSpanSubgroup x k from (hle hg).2
    show (⊤ : Subgroup E).lowerCentralSeries (k + 1) ≤ _
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro a ha e he0
    clear he0
    exact commutator_mem_lcsClassSpanSubgroup x hx k ih a ha e

end

end GenusZeroPrimeToP
end G
end PadicSections
